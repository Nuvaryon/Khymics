using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public sealed record StackSlotForwardingResult(SemanticMethod Method, int Folded);

/// <summary>
/// 把「先把值类型打到栈槽、再按地址读回来」收成直接使用原值。
///
/// il2cpp 比较 <c>ObscuredFloat</c>、把结构体交给隐式转换时，常写成
/// <c>store.unknown(value, sp-N)</c> 再 <c>FromPointer&lt;T&gt;(sp-N)</c>。
/// 源码里就是 <c>CurrentEnergyValue &lt; 5f</c>，没有那次栈往返。
/// 只在同一个基本块里、地址是局部、且随后不是按位移取字段时才折。
/// </summary>
public sealed partial class StackSlotForwarding
{
    private StackSlotForwarding()
    {
    }

    /// <param name="ownReadFloors">
    /// 本方法自己在每个帧基址上读过的最低位移（<see cref="OwnFrameReadFloors"/>，要在任何一趟把帧读换成值之前量）。
    /// 读被前面的趟前递走之后 IR 里就没有它了，出参区的上界不能再按「现在还剩的读」量。
    /// </param>
    public static StackSlotForwardingResult Apply(
        SemanticMethod method,
        IInstanceFieldLookup? lookup = null,
        bool boundHandedOutReads = false,
        IReadOnlyDictionary<int, long>? ownReadFloors = null) =>
        new StackSlotForwarding().ApplyCore(method, lookup, boundHandedOutReads, ownReadFloors);

    /// <summary>
    /// 每个基址局部上本方法自己读过的最低位移（按 <see cref="TryLoadLocation"/> 的口径，顺着单定义解到帧根）。
    /// 调用时 <c>sp</c> 起的出参区是给被调方读的，本方法自己从不读它（AAPCS64：栈传实参由被调方读、被调方可以改写）；
    /// clang 把出参区放在帧的最底下，局部和溢出格都在它上面。所以本方法读过的最低那一格以上都不是出参区。
    /// 这是机器码的事实，要在降层出来、还没有哪一趟把帧读换成写进去的值时量：之后读一条条被前递走，
    /// 「现在还剩的读」越来越高，出参区被估得越来越大，溢出格上早已没人读的写就一直被「可能读栈传实参的调用」留着
    /// （Newtonsoft PopulateList 的落地点：<c>stp w9, w8, [sp, #0x14]</c> 两格跨过几次 class_init 调用再读回，读被前递之后写成了残留）。
    /// </summary>
    public static IReadOnlyDictionary<int, long> OwnFrameReadFloors(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        var definitions = SemanticDefinitions.Collect(method);
        var floors = new Dictionary<int, long>();
        foreach (var node in method.Blocks.SelectMany(block => block.Statements).SelectMany(SemanticExpressionWalk.All))
        {
            if (node is SemanticExpression.RuntimeIntrinsic { Name: "load.compound" or "load.unknown" }
                && TryLoadLocation(node, definitions, out var local, out var offset)
                && (!floors.TryGetValue(local, out var floor) || offset < floor))
            {
                floors[local] = offset;
            }
        }

        return floors;
    }

    private StackSlotForwardingResult ApplyCore(
        SemanticMethod method,
        IInstanceFieldLookup? lookup,
        bool boundHandedOutReads,
        IReadOnlyDictionary<int, long>? ownReadFloors)
    {
        ArgumentNullException.ThrowIfNull(method);
        t_tokenLanes = null;
        t_lookup = lookup;
        t_frameReads = FrameReads(method);
        t_piecewiseValueLocals = PiecewiseValueLocals(method, lookup);
        t_valueLocalStoreWidths = ValueLocalStoreWidths(method);
        t_wholeStoredLocals = WholeStoredLocals(method, lookup);
        t_writtenOffsets = WrittenOffsets(method);
        var partOnlyTokens = PartOnlyTokens(method);
        var escaped = CollectByRefEscapedLocals(method, lookup);
        var assignments = CollectAssignments(method);
        var unique = CollectUniqueSpills(method, escaped, assignments, out var fieldBacked);
        if (!DisabledSpillValueStability)
        {
            // 重算就是再做一次的值（调用、分配）不能拿来顶替读，不进 unique 表（见 SpillStability）：这一格留给帧变量恢复。
            foreach (var slot in unique.Where(entry => !SpillStability.IsReevaluable(entry.Value)).Select(entry => entry.Key).ToArray())
            {
                unique.Remove(slot);
            }
        }

        var fieldForward = ForwardFieldBackedLoads(method, fieldBacked);
        var working = fieldForward.Folded == 0 ? method : fieldForward.Method;
        var definitions = SemanticDefinitions.Collect(working);
        var context = working.Method.DeclaringType;
        t_rewrittenSlots = RewrittenSlots(working, unique, lookup, context);
        var rewritten = new Dictionary<int, SemanticBlock>();
        var consumedUnique = new HashSet<(int Local, long Offset)>();
        var usedSameBlock = new HashSet<(int Local, long Offset)>();
        var uniqueFolded = 0;
        var normalPredecessors = NormalPredecessors(working);
        var uniquePredecessor = UniqueNormalPredecessors(normalPredecessors, working);
        var outgoingSlots = new Dictionary<int, Dictionary<(int Local, long Offset), SemanticExpression>>();
        var forwardedAcrossBlocks = new HashSet<(int Local, long Offset)>();
        // 同块/整方法消费掉的写：整方法改写完再决定删不删（读仍在又定得出类型才留）。
        var pendingDrops = new List<(int BlockId, SemanticStatement Statement)>();
        var frameLocals = SeedStackPointerLocals(working);
        // 在不同路径上指着不同帧格、又只经自己访问的地址局部也是帧（尾合并之后按隐藏引用传值类型的临时格，见 ExclusiveFramePhis）。
        foreach (var phi in ExclusiveFramePhis(working, frameLocals))
        {
            frameLocals[phi] = true;
        }

        var stability = DisabledSpillValueStability ? null : new SpillStability(working, definitions, frameLocals);

        // unique 表只说"整方法就这一次真正的写"，不说这次写到没到读的位置。写之前先读到
        // 占位 / 清零（比如 `str d1` 存的还没绑定的寄存器）时换成后面那个值会把定义链接成环。
        // 按块做一遍来路分析，某条来路上最后一次写是别的东西的读不换。
        var multiDefFrameLocals = CollectMultiDefFrameLocals(working, definitions, frameLocals);
        var uniqueAvailability = AnalyzeUniqueAvailability(
            working,
            unique,
            definitions,
            assignments,
            lookup,
            context,
            stability,
            frameLocals,
            multiDefFrameLocals);
        var blockedUnique = new HashSet<(int Local, long Offset)>();
        foreach (var block in ReversePostOrder(working))
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>();
            var slots = new Dictionary<(int Local, long Offset), SemanticExpression>();
            var slotWidths = new Dictionary<(int Local, long Offset), int>();
            var consumed = new HashSet<(int Local, long Offset)>();
            var changed = false;
            var available = uniqueAvailability.TryGetValue(block.Id, out var reachingUnique)
                ? new Dictionary<(int Local, long Offset), UniqueReach>(reachingUnique)
                : [];
            var visibleUnique = new AvailableUniqueSpills(unique, available, blockedUnique);

            // 只有一个（正常边）前驱的块：前驱出口时槽里的值原样到达这里。空检查 / 越界检查被
            // 消掉之后，结构体拷贝链常常被切成 store 在上一块、load 在下一块，同一槽在整个方法里
            // 又被反复复用（每个元素都经它中转），unique 表帮不上忙。只带单赋值的局部 / 常数，
            // 同名多次赋值的局部到这里可能已经换了值。继承来的槽不参与本块的 store 删除。
            var inherited = new HashSet<(int Local, long Offset)>();
            if (uniquePredecessor.TryGetValue(block.Id, out var predecessor)
                && outgoingSlots.TryGetValue(predecessor, out var reaching))
            {
                InheritFrameSlots(reaching, slots, inherited, definitions, frameLocals);
            }
            else if (normalPredecessors.TryGetValue(block.Id, out var predecessors))
            {
                InheritAgreedFrameSlots(
                    predecessors,
                    outgoingSlots,
                    slots,
                    inherited,
                    definitions,
                    frameLocals,
                    working,
                    stability);
            }

            // 本块里到这一句为止每个局部最后一次赋的值：溅写之前同一块里就赋过的，到达那次写的只有这一处（多处赋值的局部也一样）。
            var assignedInBlock = new Dictionary<int, SemanticExpression>();
            var statementIndex = -1;
            foreach (var statement in block.Statements)
            {
                statementIndex++;
                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local blockTarget, Value: var blockValue })
                {
                    assignedInBlock[blockTarget.Id] = blockValue;
                }

                // 这一句改掉的东西：语句改写完（读先于写求值）再拿它过一遍两张槽表，式子已经不是原值的项作废（SpillStability）。
                // 语句里有调用排在读槽前面时，那次读看到的得是调用之后的表：改写之前就过。
                var writes = stability?.WritesAt(block.Id, statementIndex) ?? StatementWrites.Nothing;
                if (stability is not null
                    && writes.Memory == StorageRegion.Any
                    && stability.WritesBeforeSlotRead(statement, slots))
                {
                    stability.DropChanged(writes, slots, unchangedLocal: null);
                    stability.MarkChanged(writes, unique, available, unchangedLocal: null);
                }

                if (statement is SemanticStatement.MemoryFence)
                {
                    slots.Clear();
                    slotWidths.Clear();
                    foreach (var key in unique.Keys)
                    {
                        available[key] = UniqueReach.Other;
                    }

                    statements.Add(statement);
                    continue;
                }

                // 实参在调用前求值。值类型实例方法的 this 就是刚溅出去的那颗值
                // （`(sp+12).ToString()`），要先换成原值，再把地址标成被调方可能改写。
                // 先杀再读会把这次 ToString 的接收者清掉。
                var spills = CollectSpills(statement);
                if (spills.Count > 0)
                {
                    usedSameBlock.Clear();
                    KillOverwrittenSlots(statement, spills, slots, slotWidths);
                    foreach (var (slot, _) in spills)
                    {
                        DropSlotsReading(slots, slot.Local, slot.Offset, 16, definitions);
                    }

                    // 写进去的值在这次写之前求值：语句自己按同一张表改写（在记下本次写的槽之前）。只记进槽表、语句原样留着的话，
                    // 值里那次读帧（`store.compound(x9, load(sp, -176), sp, -80)` 的第二路）还在，它读的那格却已按 unique 的规矩记成消费掉、写被删掉。
                    // 整路就是一个局部的不换：它的定义那句自己会被改写，换成定义的来源只丢了读宽（`ldr w9` 转手的 4 字节成了来源那颗 8 字节值）。
                    var stored = statement is SemanticStatement.StoreIntrinsic spilled
                        ? spilled with
                        {
                            Arguments = RewriteSpilledReads(
                                spilled.Arguments,
                                slots,
                                visibleUnique,
                                consumedUnique,
                                usedSameBlock,
                                definitions,
                                assignments,
                                ref uniqueFolded)
                        }
                        : statement;
                    var perLaneWidth = statement is SemanticStatement.StoreIntrinsic { AccessWidth: > 0 and var totalWidth }
                        ? Math.Max(1, totalWidth / Math.Max(1, spills.Count))
                        : 8;
                    foreach (var (slot, value) in spills)
                    {
                        slotWidths[slot] = perLaneWidth;
                        slots[slot] = Rewrite(
                            value,
                            slots,
                            visibleUnique,
                            consumedUnique,
                            usedSameBlock,
                            definitions,
                            assignments,
                            address: false,
                            ref uniqueFolded);
                        // 重算就是再做一次的值不记（这一格上旧的那项已经被这次写盖掉）。
                        if (stability is not null && !SpillStability.IsReevaluable(slots[slot]))
                        {
                            slots.Remove(slot);
                        }
                    }

                    foreach (var key in usedSameBlock)
                    {
                        consumed.Add(key);
                    }

                    // 先记下槽，store 先留着：load 若在别的块，删掉这次写会丢掉源码里的赋值。
                    statements.Add(stored);
                    changed |= !ReferenceEquals(stored, statement);
                    KillHandedOutSlots(statement, slots, definitions, lookup, context, frameLocals);
                    ApplyUniqueSpillTransfer(statement, spills, available, unique, definitions, assignments, lookup, context, assignedInBlock);
                    stability?.DropChanged(writes, slots, unchangedLocal: null);
                    stability?.MarkChanged(writes, unique, available, unchangedLocal: null);
                    continue;
                }

                if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_FRAME") == "1"
                    && statement is SemanticStatement.StoreIntrinsic shapeStore
                    && shapeStore.Name.StartsWith("store.", StringComparison.Ordinal))
                {
                    usedSameBlock.Clear();
                    var traced = Rewrite(
                        statement,
                        slots,
                        visibleUnique,
                        consumedUnique,
                        usedSameBlock,
                        definitions,
                        assignments,
                        ref uniqueFolded);
                    Console.Error.WriteLine(
                        $"[slot-store-rewrite] B{block.Id} "
                        + $"前={string.Join(",", shapeStore.Arguments.Select(SemanticDump.Expression))}"
                        + $" 后={(traced is SemanticStatement.StoreIntrinsic after ? string.Join(",", after.Arguments.Select(SemanticDump.Expression)) : traced.GetType().Name)}");
                    statements.Add(traced);
                    foreach (var key in usedSameBlock)
                    {
                        consumed.Add(key);
                    }

                    KillHandedOutSlots(statement, slots, definitions, lookup, context, frameLocals);
                    if (traced is SemanticStatement.Assign { Target: SemanticExpression.Local assignedTrace })
                    {
                        DropSlotsHolding(slots, inherited, assignedTrace.Id);
                    }

                    stability?.DropChanged(writes, slots, unchangedLocal: null);
                    stability?.MarkChanged(writes, unique, available, unchangedLocal: null);
                    changed |= !ReferenceEquals(traced, statement);
                    continue;
                }

                usedSameBlock.Clear();
                var next = Rewrite(
                    statement,
                    slots,
                    visibleUnique,
                    consumedUnique,
                    usedSameBlock,
                    definitions,
                    assignments,
                    ref uniqueFolded);
                if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_FRAME") == "1"
                    && statement is SemanticStatement.StoreIntrinsic before
                    && next is not SemanticStatement.StoreIntrinsic)
                {
                    Console.Error.WriteLine(
                        $"[slot-rewrite-shape] B{block.Id} StoreIntrinsic→{next.GetType().Name}"
                        + $" 原={string.Join(",", before.Arguments.Select(SemanticDump.Expression))}");
                }

                foreach (var key in usedSameBlock)
                {
                    consumed.Add(key);
                }

                KillHandedOutSlots(statement, slots, definitions, lookup, context, frameLocals);
                if (MayWriteFrame(statement, definitions, frameLocals, multiDefFrameLocals))
                {
                    KillAllFrameSlots(slots, available, unique, definitions, frameLocals);
                    slotWidths.Clear();
                }

                statements.Add(next);
                // 汇合带进来的是「这个局部就是槽里的值」。本块再赋一次这个局部，
                // 内存里仍是旧值，后面的读不能跟着新值走。
                if (next is SemanticStatement.Assign { Target: SemanticExpression.Local assigned })
                {
                    DropSlotsHolding(slots, inherited, assigned.Id);
                    // 基址本身换了值：以它为键的槽说的是旧地址那块内存（多赋值的基址才碰得到）。
                    DropSlotsKeyedBy(slots, inherited, assigned.Id);
                }

                if (stability is not null)
                {
                    // 把存着某个局部的那一格读回它自己（改写之后成了 L = L）：它的值没变，读它的式子也没变。
                    int? reloaded = next is SemanticStatement.Assign { Target: SemanticExpression.Local kept, Value: SemanticExpression.Local same }
                        && kept.Id == same.Id
                            ? kept.Id
                            : null;
                    stability.DropChanged(writes, slots, reloaded);
                    stability.MarkChanged(writes, unique, available, reloaded);
                }

                changed |= !ReferenceEquals(next, statement);
            }

            // 宽读跨了几次写、各段已在读点上记给令牌（RememberSpannedLanes）：令牌只被本块的 compound_part 读、
            // 这些读都已换成各段的值时，令牌这次读帧就没人要了。留着它，帧上那次写就一直「有人读」删不掉。
            if (t_tokenLanes is { Count: > 0 } spannedTokens)
            {
                for (var index = statements.Count - 1; index >= 0; index--)
                {
                    if (statements[index] is SemanticStatement.Assign { Target: SemanticExpression.Local token, Value: SemanticExpression.RuntimeIntrinsic { Name: "load.compound" } }
                        && spannedTokens.ContainsKey(token.Id)
                        && partOnlyTokens.TryGetValue(token.Id, out var useBlock)
                        && useBlock == block.Id
                        && !statements.Where((_, at) => at != index).SelectMany(SemanticExpressionWalk.All)
                            .Any(item => item is SemanticExpression.Local { Id: var read } && read == token.Id))
                    {
                        statements.RemoveAt(index);
                        changed = true;
                    }
                }
            }

            outgoingSlots[block.Id] = slots;
            // 用到继承来的槽值时改写已经发生（Rewrite 里计数），但本块没有那次 store 可删；
            // 那次 store 若是整方法唯一的一次写，仍按 unique 的规矩在最后统一删掉，其余
            // 留给收尾的死槽清理：等所有 load 都改写完，再删没人读的那次写。
            var consumedHere = new HashSet<(int Local, long Offset)>();
            foreach (var slot in consumed)
            {
                // 堆对象上的写（闭包 / 刚分配对象的字段）转发了读也不能删：对象会逃出去，别人还要读它。
                // 只有本方法帧上的槽才是"栈往返"，那次写才是多余的。
                if (!IsFrameSlot(slot, definitions, frameLocals))
                {
                    continue;
                }

                if (!inherited.Contains(slot))
                {
                    consumedHere.Add(slot);
                }
                else if (unique.ContainsKey(slot))
                {
                    consumedUnique.Add(slot);
                }
                else
                {
                    forwardedAcrossBlocks.Add(slot);
                }
            }

            if (consumedHere.Count > 0)
            {
                // 先记账，不在这里删：同块里有人读到过这次写的值，只说明**那一次**读被换成了值。
                // `&槽` 交给被调方之后 KillHandedOutSlots 会把这一格作废，同一段槽在别的块 /
                // 别的路上还有落在原始地址上的读；这次写一删，那些读就变成"读没人写过的栈"，
                // 帧恢复也再没有写入证据能建出这一格。整方法改写完再按"读仍在且这次写能定型"决定。
                foreach (var statement in statements)
                {
                    if (SpillConsumed(statement, consumedHere))
                    {
                        pendingDrops.Add((block.Id, statement));
                    }
                }
            }

            if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_FRAME") == "1"
                && statements.Any(item => item is SemanticStatement.StoreIntrinsic traceStore
                    && traceStore.Arguments.Any(argument =>
                        SemanticDump.Expression(argument).Contains("sp#207", StringComparison.Ordinal))))
            {
                Console.Error.WriteLine(
                    $"[slot-blockend] B{block.Id} changed={changed} 收尾语句数={statements.Count}");
                foreach (var item in statements)
                {
                    if (item is SemanticStatement.StoreIntrinsic traceStore2)
                    {
                        Console.Error.WriteLine(
                            $"    store {string.Join(",", traceStore2.Arguments.Select(SemanticDump.Expression))}");
                    }
                }
            }

            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(
                    block.Id,
                    statements.ToImmutable(),
                    block.ExceptionSuccessors);
            }
        }

        // 有读没换成值（那条路上这次写不必达，比如循环顶上读上一轮的旧值）的槽，写还有人读，
        // 不能按 unique 的规矩整方法删掉；留给收尾的活跃分析判断。
        consumedUnique.ExceptWith(blockedUnique);
        if (consumedUnique.Count > 0)
        {
            if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_FRAME") == "1")
            {
                Console.Error.WriteLine(
                    $"[slot-unique] 待删槽={string.Join(",", consumedUnique.Select(slot => $"{slot.Local}@{slot.Offset}"))}");
            }
        }

        if (consumedUnique.Count > 0)
        {
            foreach (var block in working.Blocks)
            {
                var source = rewritten.TryGetValue(block.Id, out var updated)
                    ? updated
                    : block;
                foreach (var statement in source.Statements)
                {
                    if (SpillConsumed(statement, consumedUnique))
                    {
                        // 整方法唯一的那次写也走同一条收尾。
                        pendingDrops.Add((block.Id, statement));
                    }
                }
            }
        }

        if (pendingDrops.Count > 0)
        {
            // **读仍在且这次写定得出类型**才留（与 DropFieldBackedStores 的"读仍在就不删"同一条纪律，
            // 那条只管字段转发）：同块里读到过这次写的值只说明那一次读被替换掉了；被调方拿走过 `&槽`、
            // 或者读比槽宽（`ldrsw`）时，同一段槽上还有落在原始地址上的读，删掉这次写那些读就变成
            // "读没人写过的栈"（产物里基址是一个 `default(long)` 的局部加位移），帧恢复也没有写入证据
            // 建出这一格。反过来，值**带不出类型**的写（`i64:Unknown` 的无类型暂存、寄存器存档）
            // 留也建不出槽，只是把一条本该消失的原始访存留在产物里（实测 g2 净 +24）⇒ 只有
            // "这一格还有原始地址读" **且** "写进去的值能给出帧变量类型"时才留。
            // 两条判据都只看偏移和值自己的类型，与脚本、类型名、Unity 版本无关。
            var provisioned = SemanticReachability.KeepReachable(working, rewritten);
            // 要被删掉的那些语句不算"还有人读"：一条自己就要消失的读（`store.compound(load(槽), 槽)` 里
            // 那次重读）不能拿来给这次写当理由，否则两次搬运互相作保、谁都删不掉。
            var doomedStatements = new HashSet<SemanticStatement>(
                pendingDrops.Select(item => item.Statement),
                ReferenceEqualityComparer.Instance);
            var stillRead = new List<(int Local, long Offset)>();
            var stillReadWhole = new List<(int Local, long Start, long End)>();
            foreach (var block in provisioned.Blocks)
            {
                foreach (var statement in block.Statements)
                {
                    if (!doomedStatements.Contains(statement))
                    {
                        stillRead.AddRange(ReadsOf(statement, definitions));
                        stillReadWhole.AddRange(BlockReadsOf(statement, definitions));
                    }
                }
            }

            // 交出去的地址上，被调方经地址读：写进去的值定不定得出类型都得留，删了它读的就是没人写过的栈。
            // 被调方读多宽不知道，只认恰好落在这个地址上的那次写（`Int32.ToString(&V_3)` 的 V_3）；按窗口往后罩会把
            // 旁边无关的格（栈保护的金丝雀）也留下。
            var handedOut = HandedOutAddresses(provisioned, doomedStatements, definitions).ToHashSet();
            var unknownCallBases = boundHandedOutReads
                ? []
                : HandedOutUnknownCallBases(provisioned, doomedStatements, definitions).ToList();
            var touched = new Dictionary<int, List<SemanticStatement>>();
            var dropped = 0;
            foreach (var (blockId, statement) in pendingDrops)
            {
                // 还留着的整块读（q 寄存器，16 字节以上）盖住这次写的字节：值带不带得出类型都得留——那次读搬的是整段内存，
                // 删了这次写，它读到的那几个字节就没人写过（g2 SurfaceEvents.Dispatch：`stp s15, s8` 写 Normal 的 x、y，值是入口栈实参
                // `ldp s15, s8` 的两路、这时还没定型，删掉之后 `ldp q1, q0` 整块拷 SurfaceContactEvent 时 Normal 成了 Intensity 的 lane）。
                // 交出的地址、整块读和 ReadsOf 一样按解开后的基址记：格两种记法都比。
                // 在未限制交出宽度的早期转发阶段（!boundHandedOutReads，NativeCalleeInlining 之前），传给未解析 call.unknown(&helper)
                // 的帧对象（如捕获 2+ 局部指针的 FinallyHelper，字段分布在 +0/+8/+16/+24...）其整段对象窗口 [base, base + 256)
                // 内的写入均可能被随后内联进来的被调方读取，必须保留到内联之后再由晚期死槽清理按真实读集合裁剪。
                var keep = IsWorthKeeping(statement, stillRead, definitions, stability)
                    || CollectSpills(statement).Any(spill => handedOut.Contains(spill.Slot) || handedOut.Contains(ResolvedSlot(spill.Slot, definitions)))
                    || (unknownCallBases.Count > 0 && CollectSpills(statement).Any(spill =>
                        IsCoveredByUnknownCallBase(spill.Slot, unknownCallBases)
                        || IsCoveredByUnknownCallBase(ResolvedSlot(spill.Slot, definitions), unknownCallBases)))
                    || CollectSpills(statement).Any(spill => !IsZeroOrPlaceholder(spill.Value)
                        && (ResolvedSlot(spill.Slot, definitions) is var resolved)
                        && stillReadWhole.Any(read => read.Local == spill.Slot.Local && read.Start <= spill.Slot.Offset && spill.Slot.Offset < read.End
                            || read.Local == resolved.Local && read.Start <= resolved.Offset && resolved.Offset < read.End));
                if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_FRAME") == "1")
                {
                    var text = statement is SemanticStatement.StoreIntrinsic traceStore
                        ? string.Join(",", traceStore.Arguments.Select(SemanticDump.Expression))
                        : statement.GetType().Name;
                    Console.Error.WriteLine(
                        $"[slot-consume] B{blockId} {(keep ? "留" : "删")}={text}");
                }

                if (keep)
                {
                    continue;
                }

                if (!touched.TryGetValue(blockId, out var list))
                {
                    touched[blockId] = list = [];
                }

                list.Add(statement);
                dropped++;
            }

            foreach (var block in working.Blocks)
            {
                if (!touched.TryGetValue(block.Id, out var list))
                {
                    continue;
                }

                var source = rewritten.TryGetValue(block.Id, out var updated) ? updated : block;
                var doomed = new HashSet<SemanticStatement>(list, ReferenceEqualityComparer.Instance);
                rewritten[block.Id] = new SemanticBlock(
                    source.Id,
                    source.Statements.Where(statement => !doomed.Contains(statement)).ToImmutableArray(),
                    source.ExceptionSuccessors);
            }

            uniqueFolded += dropped;
        }

        if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_FRAME") == "1")
        {
            foreach (var traceBlock in working.Blocks)
            {
                var traceSource = rewritten.TryGetValue(traceBlock.Id, out var traceUpdated)
                    ? traceUpdated
                    : traceBlock;
                foreach (var traceStatement in traceSource.Statements)
                {
                    if (traceStatement is SemanticStatement.StoreIntrinsic traceStore
                        && traceStore.Arguments.Any(argument =>
                            SemanticDump.Expression(argument).Contains("sp#207", StringComparison.Ordinal)))
                    {
                        Console.Error.WriteLine(
                            $"[slot-predrop] B{traceBlock.Id} "
                            + string.Join(",", traceStore.Arguments.Select(SemanticDump.Expression)));
                    }
                }
            }
        }

        if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_FRAME") == "1"
            && rewritten.TryGetValue(4, out var probeA))
        {
            Console.Error.WriteLine($"[slot-probe] 步骤1(consumedUnique)后 B4={probeA.Statements.Length} 条");
        }

        uniqueFolded += RemoveDeadFrameStores(
            working,
            rewritten,
            forwardedAcrossBlocks,
            frameLocals,
            definitions,
            lookup,
            context,
            boundHandedOutReads,
            escaped,
            ownReadFloors);

        if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_FRAME") == "1"
            && rewritten.TryGetValue(4, out var probeB))
        {
            Console.Error.WriteLine($"[slot-probe] 步骤2(RemoveDeadFrameStores)后 B4={probeB.Statements.Length} 条");
        }

        var folded = fieldForward.Folded + uniqueFolded;
        var result = folded == 0
            ? new StackSlotForwardingResult(method, 0)
            : new StackSlotForwardingResult(
                uniqueFolded == 0
                    ? working
                    : SemanticReachability.KeepReachable(working, rewritten),
                folded);
        if (result.Folded == 0)
        {
            return result;
        }

        if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_FRAME") == "1")
        {
            var probeC = result.Method.Blocks.FirstOrDefault(block => block.Id == 4);
            Console.Error.WriteLine($"[slot-probe] 步骤3(result) B4={(probeC?.Statements.Length.ToString() ?? "缺")} 条");
        }

        if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_FRAME") == "1")
        {
            foreach (var traceBlock in result.Method.Blocks)
            {
                foreach (var traceStatement in traceBlock.Statements)
                {
                    if (traceStatement is SemanticStatement.StoreIntrinsic traceStore
                        && traceStore.Arguments.Any(argument =>
                            SemanticDump.Expression(argument).Contains("sp#207", StringComparison.Ordinal)))
                    {
                        Console.Error.WriteLine(
                            $"[slot-postdrop] B{traceBlock.Id} "
                            + string.Join(",", traceStore.Arguments.Select(SemanticDump.Expression)));
                    }
                }
            }
        }

        var projected = ProjectVectorSelectLanes(result.Method);
        return ReferenceEquals(projected, result.Method)
            ? result
            : result with { Method = projected };
    }

    /// <summary>
    /// 还没量出形参体积时，一次栈实参按这段算。Matrix4x4 是 64 字节，再留一倍给对齐。
    /// 更大的值类型等调用具名、带上 metadata 体积之后再按那个体积算。
    /// </summary>
    private const long UnsizedStackArgumentBytes = 128;

    /// <summary>
    /// 这句帧上的写写进去的字节还可能被一条经指针的读读到（帧模型 <see cref="Analysis.Origins.FrameContents.IndirectReadersOf"/>：指针按数据流可能指着这一格、
    /// 那一点上这次写还到得了），而那条读在语义方法里还按经指针的写法留着（<paramref name="remaining"/>）。对不回写指令、没有帧模型时为 false。
    /// </summary>
    private static bool StillReadThroughAPointer(SemanticStatement statement, SemanticMethod method, HashSet<Ir.SsaOperation> remaining) =>
        remaining.Count > 0
        && Analysis.Origins.OriginScope.Current is { } facts
        && Analysis.Origins.OriginScope.CurrentTypes is { } types
        && OriginFrameNodes.StoreOperation(facts, statement) is { } store
        && OriginSemanticFrame.For(facts, types, method).IndirectReadersOf(store).Any(remaining.Contains);

    /// <summary>
    /// 帧上的死写：若从那次写往后的任何一条路上都没有读会碰到 <c>[槽, 槽 + 写宽)</c>，也没有
    /// 把这段地址交出去，那次写就是死的。按 8 字节的帧格做一遍反向活跃分析：读 / 交出地址
    /// 让格活，盖住整格的写让格死。交出去的地址按形参体积算，量不出就按
    /// <see cref="UnsizedStackArgumentBytes"/>；可能读栈传实参的调用让出参区活——AAPCS64 的栈传实参放在调用时 <c>sp</c> 起的最低处，本方法自己从不读它们、被调方读：从帧基址起到本方法在这个基址上
    /// 读过的最低那格为止（局部都在出参区上面），一格都没读过就到候选末端。以前只让最低 64 字节活，实参多的调用上面那几格的写被当死写删了。
    /// 转发过的读留下的 store、以及被后面几趟（sret 绑定之后）才消掉的读留下的 store 都在这里收尾。
    /// </summary>
    private static int RemoveDeadFrameStores(
        SemanticMethod working,
        Dictionary<int, SemanticBlock> rewritten,
        HashSet<(int Local, long Offset)> forwarded,
        Dictionary<int, bool> frameLocals,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup? lookup,
        TypeKey context,
        bool boundHandedOutReads,
        EscapedFrameSlots escaped,
        IReadOnlyDictionary<int, long>? ownReadFloors)
    {
        var blocks = working.Blocks
            .Select(block => rewritten.TryGetValue(block.Id, out var updated) ? updated : block)
            .ToDictionary(block => block.Id);
        // 候选：帧局部上的写。活跃格只跟到候选槽的末端（再高的格没有候选写可删）。
        // 读与调用实参在 TransferBackward 里会顺着单定义解到外层帧根（ResolvedSlot，与 1011 行同一口径），
        // 若只登记原样基址局部、漏掉解开后的帧根（如 `x10 = sp + 16; store(v, x10)` 而读是 `load(sp, 16)` 或 `Start(x25)`），
        // 外层帧根进不了 candidates，读 / 调用不会标活它，写会被误当成死写删掉。
        var candidates = new Dictionary<int, long>();
        void AddCandidateRange((int Local, long Offset) slot, long span) =>
            candidates[slot.Local] = candidates.TryGetValue(slot.Local, out var existing)
                ? Math.Max(existing, slot.Offset + span)
                : slot.Offset + span;
        void AddCandidate((int Local, long Offset) slot) => AddCandidateRange(slot, 64);
        foreach (var statement in blocks.Values.SelectMany(block => block.Statements))
        {
            foreach (var (slot, _) in CollectSpills(statement))
            {
                if (IsFrameSlot(slot, definitions, frameLocals))
                {
                    AddCandidate(slot);
                    var resolved = ResolvedSlot(slot, definitions);
                    if (resolved != slot)
                    {
                        AddCandidate(resolved);
                    }
                }
            }

            if (TryDeadBlockWrite(statement, definitions, out var blockSlot, out var blockSize)
                && IsFrameSlot(blockSlot, definitions, frameLocals))
            {
                AddCandidateRange(blockSlot, Math.Max(64, blockSize));
                var resolved = ResolvedSlot(blockSlot, definitions);
                if (resolved != blockSlot)
                {
                    AddCandidateRange(resolved, Math.Max(64, blockSize));
                }
            }
        }

        if (candidates.Count == 0)
        {
            return 0;
        }

        // 每个帧基址上本方法自己的局部从哪里起：读过的最低那格，和交出去的最低帧地址（调用的实参 / 接收者 / sret 缓冲，交出去的是局部对象）。
        // 出参区在帧底、局部之下，可能读栈传实参的调用只让这以下的格活。
        var lowestRead = new Dictionary<int, long>();
        void NoteLocal(int local, long offset)
        {
            if (candidates.ContainsKey(local))
            {
                lowestRead[local] = Math.Min(lowestRead.GetValueOrDefault(local, long.MaxValue), offset);
            }
        }

        foreach (var node in blocks.Values.SelectMany(block => block.Statements).SelectMany(SemanticExpressionWalk.All))
        {
            switch (node)
            {
                case SemanticExpression.RuntimeIntrinsic { Name: "load.compound" or "load.unknown" }
                    when TryLoadLocation(node, definitions, out var readLocal, out var readOffset):
                    NoteLocal(readLocal, readOffset);
                    break;
                case SemanticExpression.RuntimeIntrinsic { Name: var name, Arguments: var handed } when name.StartsWith("call.", StringComparison.Ordinal):
                    foreach (var argument in handed)
                    {
                        if (TryAddressSlot(argument, definitions, out var handedLocal, out var handedOffset))
                        {
                            NoteLocal(handedLocal, handedOffset);
                        }
                    }

                    break;
                case SemanticExpression.Call call:
                    foreach (var argument in (call.Receiver is { } receiver ? call.Arguments.Prepend(receiver) : call.Arguments)
                        .Concat(call.StructureReturn is { } buffer ? [buffer] : []))
                    {
                        if (TryAddressSlot(argument, definitions, out var handedLocal, out var handedOffset))
                        {
                            NoteLocal(handedLocal, handedOffset);
                        }
                    }

                    break;
            }
        }

        // 前面的趟已经换成值的读照样是「本方法读过这一格」（见 OwnFrameReadFloors）。
        if (ownReadFloors is not null)
        {
            foreach (var (local, floor) in ownReadFloors)
            {
                NoteLocal(local, floor);
            }
        }

        // 同一个地址寄存器在几条路上各装一个帧地址（φ 合并成多次赋值的局部），单一定义表里没有它：按每一次赋值认。
        var addressWebs = blocks.Values
            .SelectMany(block => block.Statements)
            .OfType<SemanticStatement.Assign>()
            .Where(assign => assign.Target is SemanticExpression.Local)
            .GroupBy(assign => ((SemanticExpression.Local)assign.Target).Id)
            .Where(group => group.Count() > 1 && !definitions.ContainsKey(group.Key))
            .ToDictionary(group => group.Key, group => group.Select(assign => assign.Value).ToImmutableArray());
        var successors = SemanticReachability.LivenessSuccessors(blocks.Values);

        // 方法里还按「经指针」的写法留着的读（语义层的读结点按证据对回读指令）：要用时才算。
        var pointerReads = new Lazy<HashSet<Ir.SsaOperation>>(() =>
            Analysis.Origins.OriginScope.Current is { } facts
                ? OriginFrameNodes.PointerFormReads(facts, working)
                : new HashSet<Ir.SsaOperation>());
        var liveIn = blocks.Keys.ToDictionary(id => id, _ => new HashSet<(int Local, long Cell)>());
        var order = ReversePostOrder(working);
        order.Reverse();
        var changed = true;
        var guard = 0;
        while (changed && guard++ < blocks.Count * 4 + 4)
        {
            changed = false;
            foreach (var ordered in order)
            {
                if (!blocks.TryGetValue(ordered.Id, out var block))
                {
                    continue;
                }

                var live = new HashSet<(int Local, long Cell)>();
                foreach (var successor in successors[block.Id])
                {
                    if (liveIn.TryGetValue(successor, out var incoming))
                    {
                        live.UnionWith(incoming);
                    }
                }

                for (var index = block.Statements.Length - 1; index >= 0; index--)
                {
                    TransferBackward(block.Statements[index], live, candidates, definitions, lookup, context, boundHandedOutReads, deadStore: null, addressWebs, lowestRead);
                }

                if (!live.SetEquals(liveIn[block.Id]))
                {
                    liveIn[block.Id] = live;
                    changed = true;
                }
            }
        }

        var removed = 0;
        foreach (var block in blocks.Values)
        {
            var live = new HashSet<(int Local, long Cell)>();
            foreach (var successor in successors[block.Id])
            {
                if (liveIn.TryGetValue(successor, out var incoming))
                {
                    live.UnionWith(incoming);
                }
            }

            var dead = new HashSet<int>();
            for (var index = block.Statements.Length - 1; index >= 0; index--)
            {
                var statement = block.Statements[index];
                var spills = CollectSpills(statement);
                // 早趟地址还没收成 sp+N，读认不出来。这时删掉清零 / 远处的写，
                // 后一趟就没有值可转发。只在帧地址已经稳定的那趟把死写收掉。
                var spillCandidate = spills.Count > 0
                    && spills.All(spill => candidates.ContainsKey(spill.Slot.Local))
                    && !spills.Any(spill => escaped.StoredAway(spill.Slot) || escaped.StoredAway(ResolvedSlot(spill.Slot, definitions)))
                    && (boundHandedOutReads || !spills.Any(spill => IsZeroOrPlaceholder(spill.Value)))
                    // 帧模型（机器 SSA）说这次写还可能被一条经指针的读读到（指针是几路帧地址的汇合、从存过帧地址的格子里读回来的），
                    // 而那条读在语义层还按经指针的写法留着：它读的是不是这一格，本趟按 sp+N 认格子看不出来，「后面没有读」证不出来——不删。
                    // 以前只靠本趟自己的逃逸收集：using 的资源变量 `[sp+24] = reader`，地址 `sp+24` 存进 FinallyHelper 的捕获格，
                    // 早趟没认出那次存，写被当死写删掉，finally 里读到的成了前面清零的 null，`reader?.Dispose()` 在正常路上整句消失（静默错码）。
                    && !StillReadThroughAPointer(statement, working, pointerReads.Value);
                // 常数宽度的帧上整块清零/拷贝（call.memset / call.memcpy 写往帧槽）：当帧地址稳定且整段目的区间既不活跃也未逃逸时同属死写。
                var blockWriteCandidate = spills.Count == 0
                    && boundHandedOutReads
                    && TryDeadBlockWrite(statement, definitions, out var blockWriteSlot, out _)
                    && candidates.ContainsKey(blockWriteSlot.Local)
                    && !escaped.StoredAway(blockWriteSlot)
                    && !escaped.StoredAway(ResolvedSlot(blockWriteSlot, definitions))
                    && !StillReadThroughAPointer(statement, working, pointerReads.Value);
                var candidate = spillCandidate || blockWriteCandidate;
                var isDead = false;
                TransferBackward(statement, live, candidates, definitions, lookup, context, boundHandedOutReads, candidate ? (value => isDead = value) : null, addressWebs, lowestRead);
                if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_FRAME") == "1"
                    && spills.Count > 0)
                {
                    Console.Error.WriteLine(
                        $"[slot-dead] B{block.Id} idx={index} candidate={candidate} dead={isDead}"
                        + $" frame={spills.All(spill => candidates.ContainsKey(spill.Slot.Local))} storedAway={spills.Any(spill => escaped.StoredAway(spill.Slot))}"
                        + $" spills=[{string.Join(",", spills.Select(spill => $"{spill.Slot.Local}@{spill.Slot.Offset}"))}]"
                        + $" stmt={statement.GetType().Name}");
                }

                if (candidate && isDead)
                {
                    dead.Add(index);
                }
            }

            if (dead.Count == 0)
            {
                continue;
            }

            var kept = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length - dead.Count);
            for (var index = 0; index < block.Statements.Length; index++)
            {
                if (!dead.Contains(index))
                {
                    kept.Add(block.Statements[index]);
                }
            }

            removed += dead.Count;
            rewritten[block.Id] = new SemanticBlock(block.Id, kept.ToImmutable(), block.ExceptionSuccessors);
        }

        return removed;
    }

    /// <summary>
    /// 没记下读宽、直接读一颗值类型局部本身（不带位移）的读：读的是整颗值，宽度是它的未装箱体积；其余为 0。
    /// </summary>
    private static int WholeValueReadBytes(
        SemanticExpression.RuntimeIntrinsic load,
        IInstanceFieldLookup? lookup,
        TypeKey context) =>
        load.AccessWidth == 0
        && load.Arguments is [SemanticExpression.Local { Type: TypeConstraint.ManagedValue { Type: { } type } }]
        && lookup?.UnboxedInstanceSize(type, context) is int size
            ? size
            : 0;

    /// <summary>一条语句里出现的帧读（与 <see cref="RemainingFrameReads"/> 同一口径）。</summary>
    /// <summary>
    /// 槽地址交出去也是读：<c>x0 = sp + 28</c> 经 φ 进了汇合块，当 <c>Int32.ToString</c> 的 this（两次 ToString 沉成一次），
    /// 被调方经这个地址读这一格。φ 局部有不止一个定义，读点上顺不回槽（<see cref="TryAddressSlot"/> 只顺单定义局部），
    /// 从赋值这头认：承接槽地址的局部在别处被用到，这一格就算仍被读。
    /// </summary>
    private static IEnumerable<(int Local, long Offset)> HandedOutAddresses(
        SemanticMethod method,
        HashSet<SemanticStatement> doomed,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var used = new HashSet<int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (doomed.Contains(statement))
            {
                continue;
            }

            var roots = statement is SemanticStatement.Assign { Target: SemanticExpression.Local } assign
                ? [assign.Value]
                : SemanticExpressionWalk.Roots(statement);
            foreach (var item in roots.SelectMany(SemanticExpressionWalk.All))
            {
                if (item is SemanticExpression.Local local)
                {
                    used.Add(local.Id);
                }
            }
        }

        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value }
                && used.Contains(target.Id)
                && !doomed.Contains(statement)
                && TryAddressSlot(value, definitions, out var local, out var offset))
            {
                yield return (local, offset);
            }

            // 前向代入已经把单用的 `x = sp + off` 直接代进了调用接收者 / 实参（`(12 + sp).ToString()`、`Foo(sp + off)`、`new T(sp + off)`、
            // `box(T, sp)`）：这类调用位置直接出现的帧地址同样是交出去给被调方读的格，不能只认还单独成句的 `Assign`。
            if (!doomed.Contains(statement))
            {
                foreach (var expression in SemanticExpressionWalk.All(statement))
                {
                    IEnumerable<SemanticExpression> operands = expression switch
                    {
                        SemanticExpression.Call call => call.Receiver is { } receiver ? call.Arguments.Prepend(receiver) : call.Arguments,
                        SemanticExpression.NewObject created when created.Members.IsDefaultOrEmpty => created.Arguments,
                        SemanticExpression.RuntimeIntrinsic intrinsic
                            when intrinsic.Name.StartsWith("call.", StringComparison.Ordinal)
                                || intrinsic.Operation == RuntimeOperation.Box => intrinsic.Arguments,
                        _ => []
                    };
                    foreach (var operand in operands)
                    {
                        if (TryAddressSlot(operand, definitions, out var handedLocal, out var handedOffset))
                        {
                            yield return (handedLocal, handedOffset);
                        }
                        else if (operand is SemanticExpression.Local { PreferredName: "sp" } root)
                        {
                            yield return (root.Id, 0);
                        }
                    }
                }
            }
        }
    }

    private static bool IsCoveredByUnknownCallBase((int Local, long Offset) slot, List<(int Local, long Offset)> bases) =>
        bases.Any(callBase => callBase.Local == slot.Local && callBase.Offset <= slot.Offset && slot.Offset < callBase.Offset + 256);

    private static IEnumerable<(int Local, long Offset)> HandedOutUnknownCallBases(
        SemanticMethod method,
        HashSet<SemanticStatement> doomed,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (doomed.Contains(statement))
            {
                continue;
            }

            foreach (var expression in SemanticExpressionWalk.All(statement))
            {
                if (expression is not SemanticExpression.RuntimeIntrinsic intrinsic
                    || !intrinsic.Name.StartsWith("call.", StringComparison.Ordinal))
                {
                    continue;
                }

                foreach (var operand in intrinsic.Arguments)
                {
                    if (TryAddressSlot(operand, definitions, out var handedLocal, out var handedOffset))
                    {
                        yield return (handedLocal, handedOffset);
                    }
                    else if (operand is SemanticExpression.Local { PreferredName: "sp" } root)
                    {
                        yield return (root.Id, 0);
                    }
                }
            }
        }
    }

    /// <summary>这条语句里按 16 字节以上整块读帧的那几次（q 寄存器；读宽取自指令，没记下时 <c>load.compound</c> 按 16）：<c>[起, 止)</c>。</summary>
    private static IEnumerable<(int Local, long Start, long End)> BlockReadsOf(
        SemanticStatement statement,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        foreach (var expression in SemanticExpressionWalk.All(statement))
        {
            if (expression is SemanticExpression.RuntimeIntrinsic { Arguments.Length: >= 1 } load
                && IsLoad(load.Name)
                && (load.AccessWidth > 0 ? load.AccessWidth : load.Name == "load.compound" ? 16 : 0) is >= 16 and var width
                && TryLoadBase(load.Arguments[0], definitions, out var local, out var offset))
            {
                if (load.Arguments.Length >= 2 && TryConstant(load.Arguments[1], out var displacement))
                {
                    offset += displacement;
                }

                yield return (local, offset, offset + width);
            }
        }
    }

    private static IEnumerable<(int Local, long Offset)> ReadsOf(
        SemanticStatement statement,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        foreach (var expression in SemanticExpressionWalk.All(statement))
        {
            if (expression is not SemanticExpression.RuntimeIntrinsic
                {
                    Arguments.Length: >= 1
                } load
                || (!IsLoad(load.Name) && load.Name != "load.compound_part")
                || !TryLoadBase(load.Arguments[0], definitions, out var local, out var offset))
            {
                continue;
            }

            if (load.Arguments.Length >= 2 && TryConstant(load.Arguments[1], out var displacement))
            {
                offset += displacement;
            }

            yield return (local, offset);
        }
    }

    /// <summary>
    /// 反向一步：先按这条语句的写把盖住的整格杀掉（并报告写之前那些格是否全死），再把这条
    /// 语句读到 / 交出去的格标活。读在写之前求值，所以反着走时写先处理。
    /// </summary>
    private static void TransferBackward(
        SemanticStatement statement,
        HashSet<(int Local, long Cell)> live,
        IReadOnlyDictionary<int, long> candidates,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup? lookup,
        TypeKey context,
        bool boundHandedOutReads,
        Action<bool>? deadStore,
        IReadOnlyDictionary<int, ImmutableArray<SemanticExpression>>? addressWebs = null,
        IReadOnlyDictionary<int, long>? lowestRead = null)
    {
        var spills = CollectSpills(statement);
        if (spills.Count > 0)
        {
            var allDead = true;
            foreach (var (written, value) in spills)
            {
                var width = KillWidth(statement, value, written.Offset, lookup, context);
                // 写按语句里原样的基址局部记格，读（TryLoadBase）顺着单定义把基址解到上一层：同一段内存两种记法都查、都杀
                // （iTween.LookUpdate 的 UnBoxNullable 缓冲 `x22 = x23 - 16`：读 Value 记在 x23 上，写记在 x22 上，写被当死写删了，
                // `(Vector3?)args["up"] ?? Defaults.up` 的 Value.x / .y / .z 成了 0）。
                var resolved = ResolvedSlot(written, definitions);
                foreach (var slot in resolved == written ? [written] : new[] { written, resolved })
                {
                    if (!candidates.ContainsKey(slot.Local))
                    {
                        continue;
                    }

                    var start = slot.Offset;
                    var end = slot.Offset + width;
                    // 格按 8 对齐记账；位移不对齐的写（`str w10, [sp, #12]`）落在它所在的那一格里，
                    // 查活跃时要先对齐到格首，否则 (sp, 12) 永远查不到 (sp, 8) 上的活跃标记，
                    // 把地址已经交给被调方（装箱 helper 读 `&local`）的写当成死的删掉。
                    for (var cell = AlignDown(start); cell < end; cell += 8)
                    {
                        if (live.Contains((slot.Local, cell)))
                        {
                            allDead = false;
                        }
                    }

                    // 整格被盖住才算杀死；位移不对齐 8 的写只杀完全落在写宽之内的格。
                    for (var cell = AlignUp(start); cell + 8 <= end; cell += 8)
                    {
                        live.Remove((slot.Local, cell));
                    }
                }
            }

            deadStore?.Invoke(allDead);
        }

        var bases = FrameBasePositions(statement, spills);
        foreach (var expression in SemanticExpressionWalk.All(statement))
        {
            switch (expression)
            {
                // 值类型局部本身出现在读的位置（`return t`、`t.f`、按值实参）：这些都读它的内容，上面还没折的裸写不是死的。
                // 只有当访存基址（`store.unknown(v, t, 20)`）或赋值目标时不算读。
                case SemanticExpression.Local { Type: TypeConstraint.ManagedValue } whole
                    when candidates.ContainsKey(whole.Id) && !bases.Contains(whole):
                    MarkLive(whole.Id, 0, long.MaxValue);
                    break;
                // 装箱的第二实参一定是值的地址：按被装箱值类型的真实未装箱体积标活（>16B 的 Error<E>/Result<T,E>/ColorBlock 等
                // 绝不能只标前 16 字节，否则偏移 >= 16 的字段写如 Error.Exception 会被当死写删掉）；体积未知时不截断在 128B。
                case SemanticExpression.RuntimeIntrinsic { Operation: RuntimeOperation.Box, Arguments: [var boxKlass, var boxAddress, ..] }:
                {
                    long? boxSize = boxKlass.Type is TypeConstraint.ManagedReference { Type: { } boxedType }
                        && lookup?.UnboxedInstanceSize(boxedType, context) is { } measured and > 0
                            ? measured
                            : null;
                    if (TryAddressSlot(boxAddress, definitions, out var boxLocal, out var boxOffset)
                        && candidates.ContainsKey(boxLocal))
                    {
                        MarkLive(boxLocal, boxOffset, boxSize is { } known ? boxOffset + known : long.MaxValue);
                    }
                    else if (boxAddress is SemanticExpression.Local boxRoot && candidates.ContainsKey(boxRoot.Id))
                    {
                        MarkLive(boxRoot.Id, 0, boxSize ?? long.MaxValue);
                    }
                    else
                    {
                        foreach (var (webLocal, webOffset) in WebSlots(boxAddress))
                        {
                            MarkLive(webLocal, webOffset, boxSize is { } known ? webOffset + known : long.MaxValue);
                        }
                    }

                    break;
                }
                case SemanticExpression.RuntimeIntrinsic { Arguments.Length: >= 1 } load
                    when IsLoad(load.Name) || load.Name == "load.compound_part":
                    if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_FRAME") == "1"
                        && !TryLoadBase(load.Arguments[0], definitions, out _, out _))
                    {
                        Console.Error.WriteLine(
                            $"[slot-read-miss] {load.Name} base={load.Arguments[0].GetType().Name}"
                            + $"({SemanticDump.Expression(load.Arguments[0])}) args={load.Arguments.Length}");
                    }

                    var loadSpan = Math.Max(FrameByteIntervals.ConservativeLoadWidth(load, lookup, context), WholeValueReadBytes(load, lookup, context));
                    if (TryLoadBase(load.Arguments[0], definitions, out var loadLocal, out var loadOffset)
                        && candidates.ContainsKey(loadLocal))
                    {
                        if (load.Arguments.Length >= 2 && TryConstant(load.Arguments[1], out var displacement))
                        {
                            loadOffset += displacement;
                        }

                        // 读宽按实际指令/类型最宽算（load.compound 保守 32B 覆盖 ldp q,q；整值读按体积），宁多保留。
                        MarkLive(loadLocal, loadOffset, loadOffset + loadSpan);
                    }

                    // 写按语句里原样的基址局部记格（CollectSpills），读这里顺着定义解到了上一层：原样的基址也标活，两种记法才对得上
                    // （解开后的那个基址上可能已经没有候选写，只标它就等于没标）。
                    if (load.Arguments[0] is SemanticExpression.Local rawBase
                        && candidates.ContainsKey(rawBase.Id)
                        && (!TryLoadBase(load.Arguments[0], definitions, out var resolvedBase, out _) || resolvedBase != rawBase.Id))
                    {
                        var rawOffset = load.Arguments.Length >= 2 && TryConstant(load.Arguments[1], out var rawDisplacement) ? rawDisplacement : 0;
                        MarkLive(rawBase.Id, rawOffset, rawOffset + loadSpan);
                    }

                    break;
                case SemanticExpression.Call call:
                    // sret 结果槽只写不读：被调方不会读槽里原来的东西，不算活。
                    for (var index = 0; index < call.Arguments.Length; index++)
                    {
                        var address = call.Arguments[index];
                        if (TryAddressSlot(address, definitions, out var local, out var offset)
                            && candidates.ContainsKey(local))
                        {
                            // 按值 / by-ref 只覆盖这个实参；体积未知时不截断在 128B。
                            if (!boundHandedOutReads)
                            {
                                MarkLive(local, offset, long.MaxValue);
                            }
                            else if (!IsOutArgument(call, index))
                            {
                                var end = TryCalleeReadBytes(call, index, lookup, context, out var measured)
                                    ? offset + measured
                                    : long.MaxValue;
                                MarkLive(local, offset, end);
                            }
                        }
                        else if (address is SemanticExpression.Local frame
                            && candidates.ContainsKey(frame.Id)
                            && TryCalleeReadBytes(call, index, lookup, context, out var bytes))
                        {
                            // 帧指针在这里常常还是 i64。整段标活会把 callee-saved 溅写留下，
                            // 所以地址形态的实参以前直接跳过。形参是值类型 / in / ref 时，
                            // 被调方会读刚写进槽里的那一段（Quaternion.Euler 的 Vector3 就是这样）。
                            MarkLive(frame.Id, 0, bytes);
                        }
                        else
                        {
                            // 两条路各拷一份按引用传的值类型实参到不同的帧格，汇合处交出 φ(帧格₁, 帧格₂)：每一格都是被调方要读的。
                            foreach (var (webLocal, webOffset) in WebSlots(address))
                            {
                                MarkLive(
                                    webLocal,
                                    webOffset,
                                    !boundHandedOutReads ? long.MaxValue
                                    : IsOutArgument(call, index) ? webOffset
                                    : TryCalleeReadBytes(call, index, lookup, context, out var webBytes) ? webOffset + webBytes : long.MaxValue);
                            }
                        }
                    }

                    if (call.Receiver is { } receiver)
                    {
                        if (TryAddressSlot(receiver, definitions, out var receiverLocal, out var receiverOffset)
                            && candidates.ContainsKey(receiverLocal))
                        {
                            MarkLive(receiverLocal, receiverOffset, long.MaxValue);
                        }
                        else if (BareValueReceiverSlot(call, definitions, lookup, context) is { } bareReceiver
                            && candidates.ContainsKey(bareReceiver.Local))
                        {
                            MarkLive(bareReceiver.Local, 0, bareReceiver.Extent);
                        }
                        else
                        {
                            // 两条路径各自把值类型接收者写入不同帧槽、汇合后经 φ 传入调用接收者：每一路的槽都是被调方要读的。
                            foreach (var (webLocal, webOffset) in WebSlots(receiver))
                            {
                                MarkLive(webLocal, webOffset, long.MaxValue);
                            }
                        }
                    }

                    // 形参多到要走栈的托管调用会读 [sp, sp+N)。栈上那几个实参已经按 NSAA 偏移绑进调用
                    // （实参和形参一样多）时，出参区里的写只是传参的手段，值已经在实参表里了。
                    if (HasUnboundOutgoingArguments(call, lookup))
                    {
                        MarkOutgoingArguments();
                    }

                    break;
                // 构造合成之后（`new T(…)`）实参照样交给构造函数读：大于 16 字节的值类型实参是帧上那份副本的地址。
                case SemanticExpression.NewObject created when created.Members.IsDefaultOrEmpty:
                    for (var index = 0; index < created.Arguments.Length; index++)
                    {
                        var parameter = !created.ParameterTypes.IsDefaultOrEmpty && index < created.ParameterTypes.Length
                            ? created.ParameterTypes[index]
                            : null;
                        var measuredRead = parameter is not null && TryParameterReadBytes(parameter, lookup, context, out var readBytes)
                            ? readBytes
                            : (long?)null;
                        if (TryAddressSlot(created.Arguments[index], definitions, out var local, out var offset)
                            && candidates.ContainsKey(local))
                        {
                            MarkLive(local, offset, boundHandedOutReads ? offset + (measuredRead ?? UnsizedStackArgumentBytes) : long.MaxValue);
                        }
                        else if (created.Arguments[index] is SemanticExpression.Local frame
                            && candidates.ContainsKey(frame.Id)
                            && measuredRead is { } bytes)
                        {
                            MarkLive(frame.Id, 0, bytes);
                        }
                    }

                    break;
                // memcpy / memmove 读源的整整 size 字节、目的只写不读；memset 只写。体积是常数时按它标活，不按「交出去不知道读多少」
                // 的 128 字节：sa Mirror 生成的 _Read_Mirror.SpawnMessage 在帧上逐字段读好 88 字节的消息、末尾 memcpy 给返回值，
                // 源是帧分配本身（sp），以前没被认成 [sp+0]、只靠传参区保留的 64 字节撑着，68 处的 scale.z 成了死写被删。
                // 这三个位置是 memcpy 的操作数，不是被误当成实参的寄存器，所以帧分配本身就是 [sp+0]。它们也不读传参区。
                case SemanticExpression.RuntimeIntrinsic block when BlockAccess(block) is var (source, size):
                {
                    var blockWriteDead = false;
                    if (TryDeadBlockWrite(statement, definitions, out var writtenBlockSlot, out var writtenBlockSize))
                    {
                        var isFrameTarget = false;
                        blockWriteDead = true;
                        var resolvedBlockSlot = ResolvedSlot(writtenBlockSlot, definitions);
                        foreach (var slot in resolvedBlockSlot == writtenBlockSlot ? [writtenBlockSlot] : new[] { writtenBlockSlot, resolvedBlockSlot })
                        {
                            if (!candidates.ContainsKey(slot.Local))
                            {
                                continue;
                            }

                            isFrameTarget = true;
                            var start = slot.Offset;
                            var end = slot.Offset + writtenBlockSize;
                            for (var cell = AlignDown(start); cell < end; cell += 8)
                            {
                                if (live.Contains((slot.Local, cell)))
                                {
                                    blockWriteDead = false;
                                }
                            }

                            for (var cell = AlignUp(start); cell + 8 <= end; cell += 8)
                            {
                                live.Remove((slot.Local, cell));
                            }
                        }

                        // 写往堆数组 / 参数指针等非帧槽目标的 memcpy / memmove 绝不是死帧写：
                        // 必须保持 blockWriteDead = false，确保源帧区间按正常读取标活（避免误删源结构体字段写）。
                        if (!isFrameTarget)
                        {
                            blockWriteDead = false;
                        }

                        deadStore?.Invoke(blockWriteDead);
                    }

                    if (!blockWriteDead
                        && source is not null
                        && BlockSourceSlot(source, definitions, out var sourceLocal, out var sourceOffset)
                        && candidates.ContainsKey(sourceLocal))
                    {
                        MarkLive(sourceLocal, sourceOffset, sourceOffset + size);
                    }

                    break;
                }
                case SemanticExpression.RuntimeIntrinsic other
                    when !other.Name.StartsWith("load.", StringComparison.Ordinal)
                        && !other.Name.StartsWith("store.", StringComparison.Ordinal)
                        && !other.Name.StartsWith("ptr.", StringComparison.Ordinal)
                        && !other.Name.StartsWith("arm64.", StringComparison.Ordinal)
                        && !other.Name.StartsWith("metadata.", StringComparison.Ordinal):
                    foreach (var argument in other.Arguments)
                    {
                        if (TryAddressSlot(argument, definitions, out var local, out var offset)
                            && candidates.ContainsKey(local))
                        {
                            MarkLive(
                                local,
                                offset,
                                boundHandedOutReads ? offset + UnsizedStackArgumentBytes : long.MaxValue);
                        }
                        else if (other.Name.StartsWith("call.", StringComparison.Ordinal)
                            && argument is SemanticExpression.Local { PreferredName: "sp" } frameRoot
                            && candidates.ContainsKey(frameRoot.Id))
                        {
                            // 未解析调用直接传入帧基址（如 FinallyHelper 位于 [sp+0]，`mov x0, sp; bl helper`）：
                            // 与 HandedOutAddresses / HandedOutUnknownCallBases 保持同一口径，标活从帧底起的对象区间。
                            MarkLive(
                                frameRoot.Id,
                                0,
                                boundHandedOutReads ? UnsizedStackArgumentBytes : long.MaxValue);
                        }
                        else
                        {
                            // 和托管调用一样：几条臂各把值写进自己的帧格、汇合后交出 φ(帧格₁, 帧格₂…)，每一格都是 helper 要读的。
                            // Newtonsoft JValueDynamicProxy.TryBinaryOperation 的六个 case 各把 `Compare(…) op 0` 写进一格，
                            // clang 把六次装箱沉成一次 `box(typeof(bool), φ)`；以前这六次写全当死写删了，装箱读的是没写过的格。
                            foreach (var (webLocal, webOffset) in WebSlots(argument))
                            {
                                MarkLive(webLocal, webOffset, boundHandedOutReads ? webOffset + UnsizedStackArgumentBytes : long.MaxValue);
                            }
                        }
                    }

                    // 目标未知的调用不知道有几个形参，栈传实参区一律算活；认出来的运行时 helper（类初始化…）实参全在寄存器里，
                    // 不然循环里的下一次 class_init 会把这一圈传过的 Color 一直留成活的。
                    if (FrameCopyPropagation.MayReadStackArguments(other))
                    {
                        MarkOutgoingArguments();
                    }

                    break;
            }
        }

        // 多次赋值的地址局部每一次装的帧格（认不出的那几次不算）。
        IEnumerable<(int Local, long Offset)> WebSlots(SemanticExpression address)
        {
            if (address is not SemanticExpression.Local web
                || addressWebs is null
                || WebSources(web.Id, addressWebs, definitions) is not { Count: > 0 } values)
            {
                yield break;
            }

            var slots = new List<(int Local, long Offset)>();
            foreach (var value in values)
            {
                if (TryAddressSlot(value, definitions, out var local, out var offset) && candidates.ContainsKey(local))
                {
                    slots.Add((local, offset));
                }
            }

            // 帧根自己单独出现时不当成 [sp+0] 的地址（可能只是被误当成实参的帧指针）；同一个地址局部的另一条路装的是
            // 这个帧上的 `sp + k` 时，这一路的 sp 就是 [sp+0] 那一格的地址。
            foreach (var value in values)
            {
                if (value is SemanticExpression.Local root
                    && candidates.ContainsKey(root.Id)
                    && slots.Any(slot => slot.Local == root.Id))
                {
                    slots.Add((root.Id, 0));
                }
            }

            foreach (var slot in slots)
            {
                yield return slot;
            }
        }

        void MarkLive(int local, long start, long end)
        {
            // 无界（交出去不知道写多少）只标到候选槽的末端：再高的格没有候选写可删。
            var limit = Math.Min(end, candidates[local]);
            for (var cell = AlignDown(start); cell < limit; cell += 8)
            {
                live.Add((local, cell));
            }
        }

        void MarkOutgoingArguments()
        {
            foreach (var local in candidates.Keys)
            {
                // 栈传实参每个占 8 字节对齐的格（AAPCS64 C.14–C.16，clang 按 8 字节一格分配）：出参区在本方法读过的最低位移所在那一格之前结束。
                var bound = lowestRead?.GetValueOrDefault(local, long.MaxValue) ?? long.MaxValue;
                MarkLive(local, 0, bound == long.MaxValue ? bound : AlignDown(bound));
            }
        }
    }

    /// <summary>
    /// 多次赋值的局部（φ 消解在各条边上放的拷贝）每一路装进来的值，沿网一层层往上找到不是网的来源：
    /// φ 消解在每个汇合处给一个局部，前一个汇合处的局部就是后一个汇合处某条边上的值，共享尾巴里交给调用的地址
    /// 常要经过几层（StartAnimation：`x2 = sp + 592` → 汇合 → 汇合 → 调用），只看一层就认不出这一路交出的帧格。
    /// 单一定义的纯拷贝（<c>y = x</c>）照样往上走；环与重复的局部只看一次；网太大（超过 256 个局部）时为空，不认。
    /// </summary>
    private static IReadOnlyList<SemanticExpression> WebSources(
        int web,
        IReadOnlyDictionary<int, ImmutableArray<SemanticExpression>> webs,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var start = web;
        for (var depth = 0; depth < 8 && !webs.ContainsKey(start); depth++)
        {
            if (definitions.TryGetValue(start, out var definition) && definition is SemanticExpression.Local copied)
            {
                start = copied.Id;
                continue;
            }

            break;
        }

        if (!webs.ContainsKey(start))
        {
            return [];
        }

        var sources = new List<SemanticExpression>();
        var visited = new HashSet<int>();
        var pending = new Stack<int>();
        pending.Push(start);
        while (pending.Count > 0)
        {
            var id = pending.Pop();
            if (!visited.Add(id))
            {
                continue;
            }

            if (visited.Count > 256)
            {
                return [];
            }

            foreach (var value in webs[id])
            {
                var current = value;
                for (var depth = 0; depth < 8 && current is SemanticExpression.Local local && !webs.ContainsKey(local.Id); depth++)
                {
                    if (definitions.TryGetValue(local.Id, out var definition) && definition is SemanticExpression.Local copied)
                    {
                        current = copied;
                        continue;
                    }

                    break;
                }

                if (current is SemanticExpression.Local nested && webs.ContainsKey(nested.Id))
                {
                    pending.Push(nested.Id);
                }
                else
                {
                    sources.Add(value);
                }
            }
        }

        return sources;
    }

    /// <summary>语句里只当地址用、不读内容的那些局部节点：写的基址、读的基址、赋值目标的根。</summary>
    private static HashSet<SemanticExpression> FrameBasePositions(
        SemanticStatement statement,
        IReadOnlyCollection<((int Local, long Offset) Slot, SemanticExpression Value)> spills)
    {
        var bases = new HashSet<SemanticExpression>(ReferenceEqualityComparer.Instance);
        switch (statement)
        {
            case SemanticStatement.StoreIntrinsic store:
                foreach (var argument in store.Arguments)
                {
                    if (argument is SemanticExpression.Local && !spills.Any(spill => ReferenceEquals(spill.Value, argument)))
                    {
                        bases.Add(argument);
                    }
                }

                break;
            case SemanticStatement.Assign { Target: var target }:
                var root = target;
                while (root is SemanticExpression.Field { Receiver: { } receiver })
                {
                    root = receiver;
                }

                bases.Add(root);
                break;
        }

        foreach (var node in SemanticExpressionWalk.All(statement))
        {
            if (node is SemanticExpression.RuntimeIntrinsic { Arguments.Length: >= 1 } load
                && (IsLoad(load.Name) || load.Name == "load.compound_part")
                && load.Arguments[0] is SemanticExpression.Local)
            {
                bases.Add(load.Arguments[0]);
            }
        }

        return bases;
    }

    /// <summary>
    /// 这次调用可能还要从出参区读实参：说不清形参的（调用节点上没带签名、metadata 也查不到），或超过 8 个形参却没绑全的。
    /// 没有形参的方法读不了；后面几趟合成的调用（内联折回的 <c>Mathf.Clamp01</c>）节点上不带签名，按 metadata 的来。
    /// </summary>
    private static bool HasUnboundOutgoingArguments(SemanticExpression.Call call, IInstanceFieldLookup? lookup)
    {
        if (StackArgumentBinding.HasPendingStackArguments(call))
        {
            return true;
        }

        var parameters = call.ParameterTypes.IsDefaultOrEmpty && call.Method is { } method && (lookup as IMethodReturnTypeLookup)?.MethodParameterTypes(method) is { } declared
            ? declared
            : call.ParameterTypes;
        return parameters.IsDefault
            || parameters.IsEmpty && call.Arguments.Length > 0
            || parameters.Length > 8 && call.Arguments.Length < parameters.Length;
    }

    /// <summary>常数体积的整块内存操作：memcpy / memmove 给出源和体积，memset 没有源。别的返回 null。</summary>
    private static (SemanticExpression? Source, long Size)? BlockAccess(SemanticExpression.RuntimeIntrinsic intrinsic)
    {
        if (intrinsic.Arguments.Length < 3 || !TryConstant(intrinsic.Arguments[2], out var size) || size <= 0)
        {
            return null;
        }

        return intrinsic.Name switch
        {
            "call.memcpy" or "memcpy" or "call.memmove" or "memmove" => (intrinsic.Arguments[1], size),
            "call.memset" or "memset" => (null, size),
            _ => null
        };
    }

    private static bool TryDeadBlockWrite(
        SemanticStatement statement,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out (int Local, long Offset) slot,
        out long size)
    {
        slot = default;
        size = 0;
        if (statement is not SemanticStatement.Expression { Value: SemanticExpression.RuntimeIntrinsic intrinsic }
            || BlockAccess(intrinsic) is not var (source, blockSize))
        {
            return false;
        }

        if (source is null)
        {
            if (!TryConstant(intrinsic.Arguments[1], out _))
            {
                return false;
            }
        }
        else if (!IsPureBlockSource(source))
        {
            return false;
        }

        if (!BlockSourceSlot(intrinsic.Arguments[0], definitions, out var local, out var offset))
        {
            return false;
        }

        slot = (local, offset);
        size = blockSize;
        return true;
    }

    private static bool IsPureBlockSource(SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Constant => true,
            SemanticExpression.Field { Receiver: var receiver } => receiver is null || IsPureBlockSource(receiver),
            SemanticExpression.ArrayElement { Array: var array, Index: var index } => IsPureBlockSource(array) && IsPureBlockSource(index),
            SemanticExpression.Unary { Operand: var operand } => IsPureBlockSource(operand),
            SemanticExpression.Binary { Left: var left, Right: var right } => IsPureBlockSource(left) && IsPureBlockSource(right),
            SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" or "arm64.add" or "ptr.subtract" or "arm64.sub", Arguments: var args } =>
                args.All(IsPureBlockSource),
            _ => false
        };

    private static bool BlockSourceSlot(
        SemanticExpression source,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out int local,
        out long offset)
    {
        if (TryAddressSlot(source, definitions, out local, out offset))
        {
            (local, offset) = ResolvedSlot((local, offset), definitions);
            return true;
        }

        if (source is SemanticExpression.Local root && IsFrameAllocation(root, definitions))
        {
            local = root.Id;
            offset = 0;
            return true;
        }

        return false;
    }

    private static bool IsOutArgument(SemanticExpression.Call call, int index) =>
        !call.ParameterTypes.IsDefaultOrEmpty
        && (uint)index < (uint)call.ParameterTypes.Length
        && call.ParameterTypes[index] is TypeConstraint.ManagedByRef { Direction: ByRefDirection.Out };

    /// <summary>
    /// 实参是帧指针、形参是被调方要读的值类型或 <c>in</c>/<c>ref</c> 时，返回这段槽的字节数。
    /// <c>out</c> 由被调方覆盖，调用前的清零不算活。量不出体积时按 32 字节，
    /// 够 Vector3 / Quaternion，又不会把整帧 callee-saved 留下。
    /// </summary>
    private static bool TryCalleeReadBytes(
        SemanticExpression.Call call,
        int index,
        IInstanceFieldLookup? lookup,
        TypeKey context,
        out long bytes)
    {
        bytes = 0;
        return !call.ParameterTypes.IsDefaultOrEmpty
            && index >= 0
            && index < call.ParameterTypes.Length
            && TryParameterReadBytes(call.ParameterTypes[index], lookup, context, out bytes);
    }

    /// <summary>形参是值类型 / in / ref 时被调方读的字节数（out 不读）；体积量不出时按 32。</summary>
    private static bool TryParameterReadBytes(
        TypeConstraint parameter,
        IInstanceFieldLookup? lookup,
        TypeKey context,
        out long bytes)
    {
        bytes = 0;
        TypeKey? key;
        switch (parameter)
        {
            case TypeConstraint.ManagedByRef { Direction: ByRefDirection.Out }:
                return false;
            case TypeConstraint.ManagedByRef { Type: { } byRef }:
                key = byRef;
                break;
            case TypeConstraint.ManagedByRef:
                key = null;
                break;
            case TypeConstraint.ManagedValue { Type: { } value }:
                key = value;
                break;
            default:
                return false;
        }

        if (key is { } sized && lookup?.UnboxedInstanceSize(sized, context) is > 0 and var measured)
        {
            bytes = measured;
            return true;
        }

        bytes = 32;
        return true;
    }

    private static long AlignDown(long offset) => offset & ~7L;

    private static long AlignUp(long offset) => (offset + 7) & ~7L;

    /// <summary>load 的基址：<c>sp</c>、<c>sp + N</c>、<c>x8 = sp + N</c> 都归到 (帧局部, 位移)。</summary>
    private static bool TryLoadBase(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out int local,
        out long offset)
    {
        if (TryAddressSlot(expression, definitions, out local, out offset))
        {
            return true;
        }

        if (expression is SemanticExpression.Local bare)
        {
            local = bare.Id;
            offset = 0;
            return true;
        }

        local = 0;
        offset = 0;
        return false;
    }

    /// <summary>
    /// 名字就是 <c>sp</c> 的局部（入口栈指针的各个版本）一定是帧基址：它没有别的定义可顺，
    /// <see cref="IsFrameAllocation"/> 只能从派生局部往回找到它。
    /// </summary>
    private static Dictionary<int, bool> SeedStackPointerLocals(SemanticMethod method)
    {
        var frame = new Dictionary<int, bool>();
        var assigned = new HashSet<int>();
        var seen = new HashSet<int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target } assign)
            {
                assigned.Add(target.Id);
                // __cxa_allocate_exception 给出的是这次 throw 私有的一块内存：写进去的值只有 __cxa_throw
                // 读，和帧槽一样可以转发进 throw 实参、删掉那次写。
                if (assign.Value is SemanticExpression.RuntimeIntrinsic { Name: var name }
                    && name.EndsWith("__cxa_allocate_exception", StringComparison.Ordinal))
                {
                    frame[target.Id] = true;
                }
            }

            foreach (var local in SemanticExpressionWalk.All(statement).OfType<SemanticExpression.Local>())
            {
                seen.Add(local.Id);
                if (string.Equals(local.PreferredName, "sp", StringComparison.Ordinal))
                {
                    frame[local.Id] = true;
                }
            }
        }

        // 整个方法里从没被赋值的局部只可能是入口活跃的寄存器（帧指针那一类）：堆对象一定有一次
        // 定义（调用结果 / 字段读 / φ 拷贝）。
        foreach (var id in seen.Where(id => !assigned.Contains(id)))
        {
            frame.TryAdd(id, true);
        }

        return frame;
    }

    /// <summary>
    /// 无法解出固定帧偏移的帧写（如经多分支地址 φ 的 <c>store.unknown(v, x9)</c>，<c>x9 ∈ {sp, sp+4, sp+8, sp+12}</c>）：
    /// 必须使当前所有帧槽失效，否则前递会把写前的旧值越过这次写入直接传到后面的回读（静默丢写）。
    /// </summary>
    /// <summary>
    /// 收集多赋值局部中任意一条定义指向帧地址的局部（如 `ref T r = ref (c ? ref localS : ref obj.f)` 混合栈/堆地址 φ）。
    /// </summary>
    private static HashSet<int> CollectMultiDefFrameLocals(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        Dictionary<int, bool> frameLocals)
    {
        var result = new HashSet<int>();
        var allAssigns = new Dictionary<int, List<SemanticExpression>>();
        foreach (var statement in method.Blocks.SelectMany(b => b.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target } assign)
            {
                if (!allAssigns.TryGetValue(target.Id, out var list))
                {
                    allAssigns[target.Id] = list = [];
                }

                list.Add(assign.Value);
            }
        }

        // 不动点传播：若某局部任一定义可达帧指针，则该局部可能指向帧内存。
        var changed = true;
        while (changed)
        {
            changed = false;
            foreach (var (id, values) in allAssigns)
            {
                if (result.Contains(id))
                {
                    continue;
                }

                if (values.Any(v => MayAddressFrame(v, definitions, frameLocals, result, 0)))
                {
                    result.Add(id);
                    changed = true;
                }
            }
        }

        return result;
    }

    private static bool MayWriteFrame(
        SemanticStatement statement,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        Dictionary<int, bool> frameLocals,
        IReadOnlySet<int>? multiDefFrameLocals = null)
    {
        if (statement is not SemanticStatement.StoreIntrinsic { Name: "store.unknown" or "store.compound" } store
            || AsyncAwaitPlan.StoreDestinationIndex(store) is not { } destinationIndex
            || destinationIndex >= store.Arguments.Length)
        {
            return false;
        }

        return MayAddressFrame(store.Arguments[destinationIndex], definitions, frameLocals, multiDefFrameLocals, 0);
    }

    /// <summary>
    /// 判定地址表达式是否可能指向栈帧内存：支持变长下标（<c>sp + (i &lt;&lt; 2)</c>）、条件选择（<c>cselect</c>）、
    /// 混合栈/堆多定义 φ 局部，以及 <c>fp</c>/<c>x29</c> 帧指针。
    /// </summary>
    private static bool MayAddressFrame(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        Dictionary<int, bool> frameLocals,
        IReadOnlySet<int>? multiDefFrameLocals,
        int depth)
    {
        if (depth >= 8)
        {
            return false;
        }

        switch (expression)
        {
            case SemanticExpression.Local local:
                if (local.PreferredName is "sp" or "wsp" or "fp" or "x29"
                    || IsFrameSlot((local.Id, 0), definitions, frameLocals)
                    || (multiDefFrameLocals is not null && multiDefFrameLocals.Contains(local.Id)))
                {
                    return true;
                }

                return definitions.TryGetValue(local.Id, out var defined)
                    && MayAddressFrame(defined, definitions, frameLocals, multiDefFrameLocals, depth + 1);

            case SemanticExpression.Binary { Operator: "+" or "add" or "-" or "sub" } binary:
                return MayAddressFrame(binary.Left, definitions, frameLocals, multiDefFrameLocals, depth + 1)
                    || MayAddressFrame(binary.Right, definitions, frameLocals, multiDefFrameLocals, depth + 1);

            case SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" or "ptr.sub" or "ptr.subtract" or "arm64.add", Arguments: [var first, var second] }:
                return MayAddressFrame(first, definitions, frameLocals, multiDefFrameLocals, depth + 1)
                    || MayAddressFrame(second, definitions, frameLocals, multiDefFrameLocals, depth + 1);

            case SemanticExpression.RuntimeIntrinsic { Name: "cselect" or "ssa.select", Arguments: [_, var whenTrue, var whenFalse] }:
                return MayAddressFrame(whenTrue, definitions, frameLocals, multiDefFrameLocals, depth + 1)
                    || MayAddressFrame(whenFalse, definitions, frameLocals, multiDefFrameLocals, depth + 1);

            case SemanticExpression.RuntimeIntrinsic { Name: "arm64.store_writeback" or "arm64.load_writeback" or "arm64.address_writeback", Arguments: [var baseAddr, ..] }:
                return MayAddressFrame(baseAddr, definitions, frameLocals, multiDefFrameLocals, depth + 1);

            case SemanticExpression.Unknown { Reason: var reason }
                when reason.Contains("sp#0", StringComparison.Ordinal) || reason.Contains("x29#0", StringComparison.Ordinal):
                return true;

            default:
                return false;
        }
    }

    private static void KillAllFrameSlots(
        Dictionary<(int Local, long Offset), SemanticExpression> slots,
        Dictionary<(int Local, long Offset), UniqueReach> available,
        IReadOnlyDictionary<(int Local, long Offset), SemanticExpression> unique,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        Dictionary<int, bool> frameLocals)
    {
        foreach (var slot in slots.Keys.ToArray())
        {
            if (IsFrameSlot(slot, definitions, frameLocals))
            {
                slots.Remove(slot);
            }
        }

        foreach (var slot in unique.Keys)
        {
            if (IsFrameSlot(slot, definitions, frameLocals))
            {
                available[slot] = UniqueReach.Other;
            }
        }
    }

    /// <summary>槽的基址局部是不是本方法的帧指针（alloca 出来的 sp 派生局部）。</summary>
    private static bool IsFrameSlot(
        (int Local, long Offset) slot,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        Dictionary<int, bool> cache)
    {
        if (cache.TryGetValue(slot.Local, out var known))
        {
            return known;
        }

        var probe = new SemanticExpression.Local(slot.Local, null, new TypeConstraint.Unknown(EvidenceSet.Empty), EvidenceSet.Empty);
        var frame = IsFrameAllocation(probe, definitions);
        cache[slot.Local] = frame;
        return frame;
    }

    /// <summary>一次写盖住几个字节：整颗值类型按体积，SIMD 一路按 16，其余按 8；量不出就按 32 保守。</summary>
    private static long StoreWidth(SemanticExpression value, IInstanceFieldLookup? lookup, TypeKey context) =>
        value.Type switch
        {
            _ when IndirectResultAbi.IsPointerToCallerCopy(value, lookup) => 8,
            TypeConstraint.ManagedValue { Type: { } key } when lookup?.UnboxedInstanceSize(key, context) is { } size && size > 0 => Math.Max(size, 8),
            TypeConstraint.Integer { Width: > 0 } integer => Math.Max(1, integer.Width / 8),
            TypeConstraint.Float { Width: > 0 } floating => Math.Max(1, floating.Width / 8),
            TypeConstraint.ManagedReference or TypeConstraint.NativePointer => 8,
            _ => 32
        };

    /// <summary>
    /// 死写分析用的覆盖宽度。一条 <c>str</c> 最多一个 q 寄存器（16 字节），
    /// 类型还是未知时按通用寄存器 8 字节。按 metadata 体积或 32 字节去盖，
    /// 会把旁边保存的 <c>this</c> 当成被改写删掉，后面的 <c>ldr x</c> 就失去定义。
    /// </summary>
    private static long KillWidth(
        SemanticStatement statement,
        SemanticExpression value,
        long offset,
        IInstanceFieldLookup? lookup,
        TypeKey context)
    {
        var measured = StoreWidth(value, lookup, context);
        if (statement is not SemanticStatement.StoreIntrinsic store)
        {
            return measured;
        }

        // 只写一颗值的指令自己记着写了几个字节：`stur q0, [sp, #12]` 是 16 字节。LLVM 拷 28 字节的结构体用两次重叠的 q 写
        // （[0,16) 与 [12,28)），按「栈写按宽度对齐」去猜会把这次当成 4 字节，被 [0,16) 那次盖住、判成死写删掉，
        // 交给被调方的副本就缺了后半（sanandreas `new TransformSyncer(…, parameters, …)`）。
        if (store.AccessWidth > 0 && CollectSpills(statement).Count == 1)
        {
            return store.AccessWidth;
        }

        // stp 的每一路正好写一个寄存器宽（指令记在 abi.pair-stride 上或 AccessWidth / 2）。
        if (CollectSpills(statement).Count == 2)
        {
            if (TryInstructionPairStride(statement, out var stride))
            {
                return stride;
            }

            if (store.AccessWidth > 0 && store.AccessWidth % 2 == 0)
            {
                return store.AccessWidth / 2;
            }
        }

        var instruction = store.Name switch
        {
            "store.unknown" when !WidthIsMeasured(value, lookup, context) => 8,
            "store.unknown" or "store.compound" => 16,
            _ => measured
        };
        // 仅对宽 SIMD 向量寄存器的单槽浮点分量（v0.s）按对齐收窄；显式整数/引用宽度（如 stur x0, [sp, #4]）不得被缩窄。
        if (value.Type is not TypeConstraint.Float { Width: >= 128 })
        {
            return Math.Min(measured, instruction);
        }

        return AlignedStoreWidth(Math.Min(measured, instruction), offset);
    }

    /// <summary>
    /// clang 按访问宽度对齐栈写：<c>str q</c> 16 字节对齐，<c>str d</c> / <c>str x</c> 8 字节，
    /// <c>str s</c> / <c>str w</c> 4 字节。位移对不齐这次声称的宽度时，实际写的是更窄的那条。
    /// HFA 的第三个分量是 <c>str s2, [sp, #off]</c>，SSA 里那颗 v 寄存器仍是 16 字节；
    /// 按 16 字节去盖会把紧挨着的 <c>stp s1, s0</c> 判成被改写。
    /// 只收窄 2/4/8/16 这种单条 <c>str</c> 的宽度。12 字节的值类型不是一条指令，保持原宽。
    /// </summary>
    private static long AlignedStoreWidth(long width, long offset)
    {
        if (offset < 0 || width is not (2 or 4 or 8 or 16) || offset % width == 0)
        {
            return width;
        }

        foreach (var candidate in new long[] { 8, 4, 2, 1 })
        {
            if (candidate < width && offset % candidate == 0)
            {
                return candidate;
            }
        }

        return 1;
    }

    private static bool WidthIsMeasured(
        SemanticExpression value,
        IInstanceFieldLookup? lookup,
        TypeKey context) =>
        value.Type switch
        {
            TypeConstraint.Integer { Width: > 0 } => true,
            TypeConstraint.Float { Width: > 0 } => true,
            TypeConstraint.ManagedReference or TypeConstraint.NativePointer => true,
            TypeConstraint.ManagedValue { Type: { } key }
                when lookup?.UnboxedInstanceSize(key, context) is > 0 => true,
            _ => false
        };

    /// <summary>
    /// 这条语句把哪些帧地址交了出去，被调方从那里起可能写多少字节（<c>null</c> = 不知道，
    /// 从该位移起整段后缀都算）。sret 按返回类型体积算。还没具名的 <c>call.*</c>
    /// 只作废一个栈实参那么宽，避免把远处另一处 spill 一起丢掉。
    /// </summary>
    private static void KillHandedOutSlots(
        SemanticStatement statement,
        Dictionary<(int Local, long Offset), SemanticExpression> slots,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup? lookup,
        TypeKey context,
        Dictionary<int, bool> frameLocals)
    {
        if (slots.Count == 0)
        {
            return;
        }

        // 内存屏障或经解引用/ref局部的未知写入可能影响堆槽与已逃逸的帧槽，保守清空。
        if (statement is SemanticStatement.MemoryFence
            || statement is SemanticStatement.Assign { Target: SemanticExpression.Dereference or SemanticExpression.Local { Type: TypeConstraint.ManagedByRef } })
        {
            slots.Clear();
            return;
        }

        // 堆对象上的槽：任何一次调用或内存屏障都可能改写它（对象可能早就逃出去了），一律作废。
        if (SemanticExpressionWalk.All(statement).Any(expression => expression switch
            {
                SemanticExpression.Call or SemanticExpression.NewObject => true,
                SemanticExpression.RuntimeIntrinsic intrinsic =>
                    intrinsic.Name.StartsWith("call.", StringComparison.Ordinal)
                    || intrinsic.Operation == RuntimeOperation.MemoryBarrier
                    || FrameByteIntervals.IsVolatileOrAcquireLoad(intrinsic),
                _ => false
            }))
        {
            foreach (var slot in slots.Keys.ToArray())
            {
                if (!IsFrameSlot(slot, definitions, frameLocals))
                {
                    slots.Remove(slot);
                }
            }
        }

        foreach (var expression in SemanticExpressionWalk.All(statement))
        {
            switch (expression)
            {
                case SemanticExpression.Call call:
                    if (BareValueReceiverSlot(call, definitions, lookup, context) is { } bareReceiver)
                    {
                        KillRange(bareReceiver.Local, 0, bareReceiver.Extent);
                    }
                    else if (call.Receiver is { } receiver)
                    {
                        Kill(receiver, null);
                    }

                    if (call.StructureReturn is { } structureReturn)
                    {
                        long? extent = call.Type is TypeConstraint.ManagedValue { Type: { } key }
                            && lookup?.UnboxedInstanceSize(key, context) is { } size
                            && size > 0
                            ? size
                            : null;
                        Kill(structureReturn, extent);
                    }

                    for (var index = 0; index < call.Arguments.Length; index++)
                    {
                        if (BareByRefArgumentSlot(call, index, definitions, lookup, context) is { } bareArgument)
                        {
                            KillRange(bareArgument.Local, 0, bareArgument.Extent);
                            continue;
                        }

                        // 形参体积已知时只作废这一段。按值传入的大结构体地址在低位，
                        // 整段后缀作废会把几百字节外的另一处 spill 一起丢掉。
                        Kill(call.Arguments[index], null);
                    }

                    break;
                case SemanticExpression.NewObject created:
                    foreach (var argument in created.Arguments)
                    {
                        Kill(argument, null);
                    }

                    break;
                case SemanticExpression.RuntimeIntrinsic intrinsic
                    when !intrinsic.Name.StartsWith("load.", StringComparison.Ordinal)
                        && !intrinsic.Name.StartsWith("store.", StringComparison.Ordinal)
                        && !intrinsic.Name.StartsWith("ptr.", StringComparison.Ordinal)
                        && !intrinsic.Name.StartsWith("arm64.", StringComparison.Ordinal)
                        && !intrinsic.Name.StartsWith("metadata.", StringComparison.Ordinal):
                    foreach (var argument in intrinsic.Arguments)
                    {
                        // 未知签名的 call.*：按实参窗口并沿连续写出槽延伸（覆盖 >128B 连续结构体而不误杀远处独立 spill）。
                        Kill(argument, UnknownArgumentExtent(argument));
                    }

                    // 还没解析的调用（接口 / 虚调用的 blr）一样可能经 x8 写帧：返回类型还不知道，体积量不出来。
                    if (intrinsic.StructureReturn is { } unresolvedReturn)
                    {
                        Kill(unresolvedReturn, null);
                    }

                    break;
            }
        }

        long? UnknownArgumentExtent(SemanticExpression address)
        {
            var extent = UnsizedStackArgumentBytes;
            if (!TryAddressSlot(address, definitions, out var local, out var offset))
            {
                return extent;
            }

            if (slots.TryGetValue((local, offset), out var stored))
            {
                extent = Math.Max(extent, SpillWidth(null, stored, lookup, context));
            }

            // 若从 offset 起存在超过 128B 的连续写入结构体字段（间隙 ≤ 16B），随连续写区间自然延展，防止截断大型结构体。
            var ordered = slots
                .Where(pair => pair.Key.Local == local && pair.Key.Offset >= offset)
                .OrderBy(pair => pair.Key.Offset)
                .ToList();
            var contiguousEnd = offset;
            foreach (var (slot, val) in ordered)
            {
                if (slot.Offset <= contiguousEnd + 16)
                {
                    var end = slot.Offset + StoreWidth(val, lookup, context);
                    if (end > contiguousEnd)
                    {
                        contiguousEnd = end;
                    }
                }
                else
                {
                    break;
                }
            }

            return Math.Max(extent, contiguousEnd - offset);
        }

        void Kill(SemanticExpression address, long? extent)
        {
            if (TryAddressSlot(address, definitions, out var local, out var offset))
            {
                KillRange(local, offset, extent);
                return;
            }

            // 动态栈槽 / 计算指针（如 `x21 = x24 - x9` 交给 `call.memcpy(x21, ...)`）：
            // `TryAddressSlot` 解不出固定偏移，但 `slots` 可能直接以 `(x21.Id, 0)` 为键存过写值，同样必须作废。
            if (address is SemanticExpression.Local direct)
            {
                KillRange(direct.Id, 0, extent);
            }
        }

        void KillRange(int local, long offset, long? extent)
        {
            foreach (var (slot, storedValue) in slots.ToArray())
            {
                if (slot.Local != local)
                {
                    continue;
                }

                // 按半开字节区间求交：覆盖起始偏移在 offset 之前但延伸进入 [offset, offset + extent) 的宽槽。
                var slotWidth = StoreWidth(storedValue, lookup, context);
                if (slot.Offset + slotWidth > offset
                    && (extent is null || slot.Offset < offset + extent.Value))
                {
                    slots.Remove(slot);
                }
            }

            DropSlotsReading(slots, local, offset, extent, definitions);
        }
    }

    /// <summary>
    /// 溅进槽里的值本身是再读另一格（寄存器代回了读：<c>store(load(sp, 96), sp, 128)</c>）时，读发生在溅的那一刻。
    /// 那一格之后被写，后面按这个值代就成了读新值（sa StandAimState.UpdateAnimsNonAWA：栈着色让两颗 AnimId 先后用 sp+96，
    /// <c>Play2Anims(aim, lower)</c> 成了 <c>Play2Anims(lower, lower)</c>）。
    /// </summary>
    private static void DropSlotsReading(
        Dictionary<(int Local, long Offset), SemanticExpression> slots,
        int local,
        long offset,
        long? extent,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        foreach (var (slot, value) in slots.ToArray())
        {
            if (FrameReads(value, definitions).Any(read => read.Local == local
                    && read.Offset + read.Width > offset
                    && (extent is null || read.Offset < offset + extent.Value)))
            {
                slots.Remove(slot);
            }
        }
    }

    /// <summary>值里按帧地址读内存的那几格（只看直接写在式子里的读，局部是当时读好的值）。</summary>
    private static IEnumerable<(int Local, long Offset, int Width)> FrameReads(
        SemanticExpression value,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        foreach (var node in SemanticExpressionWalk.All(value))
        {
            if (node is SemanticExpression.RuntimeIntrinsic { Name: "load.compound" or "load.unknown" } load
                && TryLoadLocation(node, definitions, out var local, out var offset))
            {
                yield return (local, offset, FrameByteIntervals.ConservativeLoadWidth(load));
            }
        }
    }

    /// <summary>
    /// 值类型实例方法的 this 是那颗值的地址。值在帧上、直接拿帧基址当接收者时（<c>stp x0, x1, [sp]; mov x0, sp;
    /// bl JointDrive.set_positionSpring</c>），帧指针常常还是 i64，<see cref="TryAddressSlot"/> 认不出它交出了槽
    /// （裸帧指针那条路是给 call.unknown 的寄存器残留挡的）。已解析的值类型方法的接收者没有这种歧义：
    /// 交出去的就是 [基址, 基址 + sizeof(T))，被调方读它，也会改写它（setter），之后的读不能代成调用前写进去的值。
    /// </summary>
    private static (int Local, long Extent)? BareValueReceiverSlot(
        SemanticExpression.Call call,
        IReadOnlyDictionary<int, SemanticExpression>? definitions,
        IInstanceFieldLookup? lookup,
        TypeKey context)
    {
        if (call.Receiver is not SemanticExpression.Local frame
            || TryAddressSlot(frame, definitions, out _, out _)
            || call.Method?.DeclaringType is not { } owner
            || lookup?.IsValueType(owner, context) != true
            || lookup.UnboxedInstanceSize(owner, context) is not { } size
            || size <= 0)
        {
            return null;
        }

        return (frame.Id, size);
    }

    /// <summary>
    /// 同 <see cref="BareValueReceiverSlot"/>：已解析方法的 <c>ref</c> / <c>out</c> 实参是裸帧指针（<c>mov x1, sp</c>）时，交出去的就是 sp+0 那一格，
    /// 被调方会改写它。认不出来的话这一格的读被代成调用前写的值，紧挨着的另一格（<c>stp d1, d0, [sp]</c>，sp+8 交给了另一次 <c>ref</c>）却留着，
    /// <c>ldp</c> 一半被代换一半没有，第二路成了第一颗值的 lane（SplineTracer.CheckTriggers 的 <c>Check(to, to)</c>）。
    /// </summary>
    private static (int Local, long Extent)? BareByRefArgumentSlot(
        SemanticExpression.Call call,
        int index,
        IReadOnlyDictionary<int, SemanticExpression>? definitions,
        IInstanceFieldLookup? lookup,
        TypeKey context)
    {
        if (call.ParameterTypes.IsDefault
            || index >= call.ParameterTypes.Length
            || call.ParameterTypes[index] is not TypeConstraint.ManagedByRef byRef
            || call.Arguments[index] is not SemanticExpression.Local frame
            || TryAddressSlot(frame, definitions, out _, out _)
            || !IsFrameAllocation(frame, definitions))
        {
            return null;
        }

        return (frame.Id, byRef.Type is { } referent && lookup?.UnboxedInstanceSize(referent, context) is { } size and > 0
            ? size
            : UnsizedStackArgumentBytes);
    }

    /// <summary>
    /// 只有一个正常边前驱、且不是任何异常落地点的块 → 那个前驱。异常边到达的块看到的是
    /// 抛出那一刻的栈，不是前驱出口的栈。
    /// </summary>
    private static Dictionary<int, List<int>> NormalPredecessors(SemanticMethod method)
    {
        var predecessors = new Dictionary<int, List<int>>();
        foreach (var block in method.Blocks)
        {
            // 异常边看到的是抛出那一刻的栈，不参与正常路径上的槽汇合。
            // 把落地点算进前驱会让 finally 里的读对不上 try 之前溅出去的局部。
            foreach (var successor in SemanticReachability.StatementSuccessors(block))
            {
                if (!predecessors.TryGetValue(successor, out var list))
                {
                    list = [];
                    predecessors[successor] = list;
                }

                list.Add(block.Id);
            }
        }

        return predecessors;
    }

    private static Dictionary<int, int> UniqueNormalPredecessors(
        IReadOnlyDictionary<int, List<int>> predecessors,
        SemanticMethod method)
    {
        var exceptionTargets = new HashSet<int>();
        foreach (var block in method.Blocks)
        {
            foreach (var target in block.ExceptionSuccessors)
            {
                exceptionTargets.Add(target);
            }
        }

        var unique = new Dictionary<int, int>();
        foreach (var (block, list) in predecessors)
        {
            if (list.Count == 1 && !exceptionTargets.Contains(block) && list[0] != block)
            {
                unique[block] = list[0];
            }
        }

        return unique;
    }

    private static void InheritFrameSlots(
        Dictionary<(int Local, long Offset), SemanticExpression> reaching,
        Dictionary<(int Local, long Offset), SemanticExpression> slots,
        HashSet<(int Local, long Offset)> inherited,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        Dictionary<int, bool> frameLocals)
    {
        foreach (var (slot, value) in reaching)
        {
            // 只带帧上的槽：堆对象上的写跨块之后可能已被别的调用改掉。
            // 多次赋值的局部也能带：出口表里还指着它，说明前驱块在记下槽值之后没有再赋它。
            if (IsFrameSlot(slot, definitions, frameLocals)
                && (IsStableSpillValue(value, definitions) || value is SemanticExpression.Local))
            {
                slots[slot] = value;
                inherited.Add(slot);
            }
        }
    }

    /// <summary>
    /// 汇合块的每条正常入边出口都是同一个槽值时，这个值穿过了分支。
    /// 回边还没算完、或某一侧没有这次写，就不带。
    /// </summary>
    private static void InheritAgreedFrameSlots(
        IReadOnlyList<int> predecessors,
        IReadOnlyDictionary<int, Dictionary<(int Local, long Offset), SemanticExpression>> outgoing,
        Dictionary<(int Local, long Offset), SemanticExpression> slots,
        HashSet<(int Local, long Offset)> inherited,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        Dictionary<int, bool> frameLocals,
        SemanticMethod method,
        SpillStability? stability)
    {
        if (predecessors.Count < 2
            || predecessors.Any(predecessor => predecessor < 0 || !outgoing.ContainsKey(predecessor)))
        {
            return;
        }

        var blocks = method.Blocks.ToDictionary(block => block.Id);
        foreach (var (slot, value) in outgoing[predecessors[0]])
        {
            if (!IsFrameSlot(slot, definitions, frameLocals))
            {
                continue;
            }

            var agreed = true;
            for (var index = 1; index < predecessors.Count; index++)
            {
                if (!outgoing[predecessors[index]].TryGetValue(slot, out var other)
                    || !SameSpillValue(value, other))
                {
                    agreed = false;
                    break;
                }
            }

            // 单赋值局部 / 常数照旧。多次赋值的局部只有在每条入边出口都还指着它时才带：
            // 中途再赋一次会把槽从出口表里拿掉，这里看见的仍是内存里的那份。
            if (agreed && (IsStableSpillValue(value, definitions) || value is SemanticExpression.Local))
            {
                slots[slot] = value;
                inherited.Add(slot);
                continue;
            }

            // 两侧槽值不同，但同一个局部在每条入边上都刚被赋成那个槽值：
            // 一边是 `phi = list; store(list)`，另一边是 `phi = null` 且槽里还是 0。
            // 汇合后的读就是这个 phi，不是某一次写的单赋值局部。
            if (AgreedPhiLocal(slot, predecessors, outgoing, blocks) is { } phi)
            {
                slots[slot] = phi;
                inherited.Add(slot);
                continue;
            }

            // 两边写进同一帧槽的是不同的纯值，汇合块直接读槽。
            // 那次读就是分支上的选择，不是栈往返。只认恰好两条入边、
            // 且有一条条件分支正好通向这两个前驱。2020–6000 的 AAPCS64
            // 都用这种 spill 保住跨分支的标量。
            if (TryBranchSelect(slot, predecessors, outgoing, blocks, definitions, stability) is { } selected)
            {
                slots[slot] = selected;
                inherited.Add(slot);
            }
        }
    }

    /// <summary>
    /// 两个前驱槽值不同，但都是单赋值纯值，并且某个块的 <c>if</c> 正好跳进这两个前驱。
    /// 汇合后的读是 <c>cond ? a : b</c>。条件或槽值若会再被赋值，就不在这里重放。
    /// </summary>
    private static SemanticExpression? TryBranchSelect(
        (int Local, long Offset) slot,
        IReadOnlyList<int> predecessors,
        IReadOnlyDictionary<int, Dictionary<(int Local, long Offset), SemanticExpression>> outgoing,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        SpillStability? stability)
    {
        if (predecessors.Count != 2
            || !outgoing[predecessors[0]].TryGetValue(slot, out var left)
            || !outgoing[predecessors[1]].TryGetValue(slot, out var right)
            || SameSpillValue(left, right)
            || !IsStableSpillValue(left, definitions)
            || !IsStableSpillValue(right, definitions))
        {
            return null;
        }

        SemanticStatement.ConditionalBranch? branch = null;
        foreach (var block in blocks.Values)
        {
            if (block.Id == predecessors[0] || block.Id == predecessors[1])
            {
                continue;
            }

            foreach (var statement in block.Statements)
            {
                if (statement is not SemanticStatement.ConditionalBranch candidate
                    || candidate.TrueBlock == candidate.FalseBlock)
                {
                    continue;
                }

                var targetsArms =
                    (candidate.TrueBlock == predecessors[0] && candidate.FalseBlock == predecessors[1])
                    || (candidate.TrueBlock == predecessors[1] && candidate.FalseBlock == predecessors[0]);
                if (!targetsArms)
                {
                    continue;
                }

                if (branch is not null)
                {
                    return null;
                }

                branch = candidate;
            }
        }

        if (branch is null || !IsStableSpillValue(branch.Condition, definitions))
        {
            return null;
        }

        // 条件是在分支那一句求的值，这里拿到汇合块重算：两臂不能写到它读的东西。
        if (stability is not null
            && !stability.SurvivesBlocks(branch.Condition, [blocks[predecessors[0]], blocks[predecessors[1]]]))
        {
            return null;
        }

        var whenTrue = outgoing[branch.TrueBlock][slot];
        var whenFalse = outgoing[branch.FalseBlock][slot];
        var type = whenTrue.Type is TypeConstraint.ManagedValue ? whenTrue.Type
            : whenFalse.Type is TypeConstraint.ManagedValue ? whenFalse.Type
            : whenTrue.Type is TypeConstraint.Float or TypeConstraint.Integer ? whenTrue.Type
            : whenFalse.Type;
        return new SemanticExpression.RuntimeIntrinsic(
            "ssa.select",
            [branch.Condition, whenTrue, whenFalse],
            type,
            branch.Evidence);
    }

    /// <summary>
    /// 汇合槽收成 <c>cond ? a : b</c> 之后，原来的 <c>ldp</c> 仍按 lane 去读那颗 f128 局部。
    /// 两臂都是 Vector3 / Quaternion 时，lane 0/1/2/3 就是 .x/.y/.z/.w。
    /// </summary>
    private static SemanticMethod ProjectVectorSelectLanes(SemanticMethod method)
    {
        var definitions = SemanticDefinitions.Collect(method);
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var changed = false;
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            foreach (var statement in block.Statements)
            {
                var next = ProjectVectorSelectLanes(statement, definitions, ref changed);
                statements.Add(next);
            }

            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(
                    block.Id,
                    statements.ToImmutable(),
                    block.ExceptionSuccessors);
            }
        }

        return rewritten.Count == 0
            ? method
            : SemanticReachability.KeepReachable(method, rewritten);
    }

    private static SemanticStatement ProjectVectorSelectLanes(
        SemanticStatement statement,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        ref bool changed) =>
        statement switch
        {
            SemanticStatement.Assign assign => assign with
            {
                Value = ProjectVectorSelectLanes(assign.Value, definitions, ref changed)
            },
            SemanticStatement.Return returned => returned with
            {
                Value = returned.Value is { } value
                    ? ProjectVectorSelectLanes(value, definitions, ref changed)
                    : null
            },
            SemanticStatement.Expression expression => expression with
            {
                Value = ProjectVectorSelectLanes(expression.Value, definitions, ref changed)
            },
            SemanticStatement.StoreIntrinsic store => store with
            {
                Arguments = ProjectMany(store.Arguments, definitions, ref changed)
            },
            SemanticStatement.ConditionalBranch branch => branch with
            {
                Condition = ProjectVectorSelectLanes(branch.Condition, definitions, ref changed)
            },
            _ => statement
        };

    private static SemanticExpression ProjectVectorSelectLanes(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        ref bool changed)
    {
        if (expression is SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.compound_part",
                Arguments: [var source, var lane]
            }
            && SemanticConstants.TryInt64(lane, out var index)
            && index is >= 0 and <= 3
            && VectorSelect(SemanticDefinitions.Deref(source, definitions)) is { } select
            && VectorLane(select, (int)index) is { } component)
        {
            changed = true;
            return component;
        }

        return expression switch
        {
            SemanticExpression.Binary binary => binary with
            {
                Left = ProjectVectorSelectLanes(binary.Left, definitions, ref changed),
                Right = ProjectVectorSelectLanes(binary.Right, definitions, ref changed)
            },
            SemanticExpression.Unary unary => unary with
            {
                Operand = ProjectVectorSelectLanes(unary.Operand, definitions, ref changed)
            },
            SemanticExpression.Field field => field with
            {
                Receiver = field.Receiver is { } receiver
                    ? ProjectVectorSelectLanes(receiver, definitions, ref changed)
                    : null
            },
            SemanticExpression.Call call => call with
            {
                Receiver = call.Receiver is { } receiver
                    ? ProjectVectorSelectLanes(receiver, definitions, ref changed)
                    : null,
                Arguments = ProjectMany(call.Arguments, definitions, ref changed)
            },
            SemanticExpression.RuntimeIntrinsic intrinsic => intrinsic with
            {
                Arguments = ProjectMany(intrinsic.Arguments, definitions, ref changed)
            },
            SemanticExpression.NewObject created => created with
            {
                Arguments = ProjectMany(created.Arguments, definitions, ref changed)
            },
            _ => expression
        };
    }

    private static ImmutableArray<SemanticExpression> ProjectMany(
        ImmutableArray<SemanticExpression> expressions,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        ref bool changed)
    {
        var builder = ImmutableArray.CreateBuilder<SemanticExpression>(expressions.Length);
        foreach (var expression in expressions)
        {
            builder.Add(ProjectVectorSelectLanes(expression, definitions, ref changed));
        }

        return builder.MoveToImmutable();
    }

    private static SemanticExpression.RuntimeIntrinsic? VectorSelect(SemanticExpression expression) =>
        expression is SemanticExpression.RuntimeIntrinsic
        {
            Name: "ssa.select",
            Arguments: [_, var whenTrue, var whenFalse]
        } select
        && VectorKey(whenTrue) is { } left
        && VectorKey(whenFalse) is { } right
        && left.Name == right.Name
            ? select
            : null;

    private static TypeKey? VectorKey(SemanticExpression expression) =>
        expression.Type is TypeConstraint.ManagedValue { Type: { } key }
        && key.Name is "Vector2" or "Vector3" or "Vector4" or "Quaternion"
            ? key
            : null;

    private static SemanticExpression? VectorLane(SemanticExpression.RuntimeIntrinsic select, int lane)
    {
        if (select.Arguments.Length < 3)
        {
            return null;
        }

        if ((VectorKey(select.Arguments[1]) ?? VectorKey(select.Arguments[2])) is not { } key)
        {
            return null;
        }

        var name = (key.Name, lane) switch
        {
            ("Vector2", 0) or ("Vector3", 0) or ("Vector4", 0) or ("Quaternion", 0) => "x",
            ("Vector2", 1) or ("Vector3", 1) or ("Vector4", 1) or ("Quaternion", 1) => "y",
            ("Vector3", 2) or ("Vector4", 2) or ("Quaternion", 2) => "z",
            ("Vector4", 3) or ("Quaternion", 3) => "w",
            _ => null
        };
        if (name is null)
        {
            return null;
        }

        return new SemanticExpression.Field(
            new FieldKey(key, name),
            select,
            false,
            new TypeConstraint.Float(32, select.Evidence),
            select.Evidence);
    }

    private static SemanticExpression.Local? AgreedPhiLocal(
        (int Local, long Offset) slot,
        IReadOnlyList<int> predecessors,
        IReadOnlyDictionary<int, Dictionary<(int Local, long Offset), SemanticExpression>> outgoing,
        IReadOnlyDictionary<int, SemanticBlock> blocks)
    {
        if (!outgoing[predecessors[0]].TryGetValue(slot, out var firstValue)
            || !blocks.TryGetValue(predecessors[0], out var first))
        {
            return null;
        }

        var candidates = new List<SemanticExpression.Local>();
        foreach (var statement in first.Statements)
        {
            if (statement is not SemanticStatement.Assign { Target: SemanticExpression.Local local } assign)
            {
                continue;
            }

            candidates.RemoveAll(item => item.Id == local.Id);
            if (SpillMatches(assign.Value, firstValue))
            {
                candidates.Add(local);
            }
        }

        foreach (var candidate in candidates)
        {
            var matched = true;
            for (var index = 1; index < predecessors.Count; index++)
            {
                if (!outgoing[predecessors[index]].TryGetValue(slot, out var other)
                    || !blocks.TryGetValue(predecessors[index], out var block)
                    || !LastAssignMatches(block, candidate.Id, other))
                {
                    matched = false;
                    break;
                }
            }

            if (matched)
            {
                return candidate;
            }
        }

        return null;
    }

    private static bool LastAssignMatches(SemanticBlock block, int localId, SemanticExpression expected)
    {
        SemanticExpression? last = null;
        var seen = false;
        foreach (var statement in block.Statements)
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var id } } assign
                && id == localId)
            {
                seen = true;
                last = assign.Value;
            }
        }

        return seen && last is not null && SpillMatches(last, expected);
    }

    private static bool SpillMatches(SemanticExpression value, SemanticExpression expected) =>
        SameSpillValue(value, expected) || (IsZeroConstant(value) && IsZeroConstant(expected));

    private static bool IsZeroConstant(SemanticExpression expression) =>
        expression is SemanticExpression.Constant { Value: null or 0 or 0L or 0UL or 0u or 0f or 0d };

    private static void DropSlotsHolding(
        Dictionary<(int Local, long Offset), SemanticExpression> slots,
        HashSet<(int Local, long Offset)> inherited,
        int localId)
    {
        List<(int Local, long Offset)>? stale = null;
        foreach (var (slot, value) in slots)
        {
            if (inherited.Contains(slot)
                && value is SemanticExpression.Local held
                && held.Id == localId)
            {
                stale ??= [];
                stale.Add(slot);
            }
        }

        if (stale is null)
        {
            return;
        }

        foreach (var slot in stale)
        {
            slots.Remove(slot);
        }
    }

    private static List<SemanticBlock> ReversePostOrder(SemanticMethod method)
    {
        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var visited = new HashSet<int>();
        var order = new List<SemanticBlock>();
        void Visit(int id)
        {
            if (!visited.Add(id) || !blocks.TryGetValue(id, out var block))
            {
                return;
            }

            foreach (var successor in SemanticReachability.Successors(block))
            {
                Visit(successor);
            }

            foreach (var successor in block.ExceptionSuccessors)
            {
                Visit(successor);
            }

            order.Add(block);
        }

        Visit(method.EntryBlockId);
        foreach (var block in method.Blocks)
        {
            Visit(block.Id);
        }

        order.Reverse();
        return order;
    }

    /// <summary>跨块带过去的槽值只能是单赋值非 byref 局部、按值形参或常数，绝不可跨块无条件携带易变字段读或用户构造。</summary>
    private static bool IsStableSpillValue(
        SemanticExpression value,
        IReadOnlyDictionary<int, SemanticExpression> definitions) =>
        value switch
        {
            SemanticExpression.Local { Type: not TypeConstraint.ManagedByRef } local => definitions.ContainsKey(local.Id),
            SemanticExpression.Parameter param => !ByRefParameterAccessFolding.IsByRef(param),
            SemanticExpression.Constant => true,
            // 跨调用溅出的常常是已经算完的 select / Min / Clamp。值不再变，
            // 下一块的 load 可以换回这棵表达式。有副作用的调用不能复制。
            SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" } select =>
                select.Arguments.All(argument => IsStableSpillValue(argument, definitions)),
            SemanticExpression.RuntimeIntrinsic
            {
                Name: "arm64.lane_splat" or "arm64.dup",
                Arguments: [var broadcast]
            } => IsStableSpillValue(broadcast, definitions),
            // 寄存器里的 lane 拼装 / 取 lane，与只在寄存器里算的 arm64 运算（逐 lane 比较、位选择）：值只取决于操作数。
            // clang 把并成一条 `.2s` 的两个 int 整颗溅到栈上、跨调用再读回来就是这种值。
            SemanticExpression.RuntimeIntrinsic { Name: "insert.compound_part" or "load.compound_part" or RegisterLanes.Load } lanes =>
                lanes.Arguments.All(argument => IsStableSpillValue(argument, definitions)),
            SemanticExpression.RuntimeIntrinsic { Name: var registerOnly } computed
                when SemanticValueStability.IsRegisterOnlyArm64Intrinsic(registerOnly) =>
                computed.Arguments.All(argument => IsStableSpillValue(argument, definitions)),
            SemanticExpression.NewObject created
                when created.ObjectType.Namespace is "UnityEngine" or "Unity.Mathematics" or "System.Numerics"
                    && created.ObjectType.Name is "Vector2" or "Vector3" or "Vector4" or "Quaternion"
                    && created.Arguments.All(argument => IsStableSpillValue(argument, definitions)) =>
                true,
            SemanticExpression.Binary binary =>
                IsStableSpillValue(binary.Left, definitions)
                && IsStableSpillValue(binary.Right, definitions),
            SemanticExpression.Unary unary =>
                IsStableSpillValue(unary.Operand, definitions),
            SemanticExpression.Call call when IsPureMathCall(call) =>
                (call.Receiver is null || IsStableSpillValue(call.Receiver, definitions))
                && call.Arguments.All(argument => IsStableSpillValue(argument, definitions)),
            _ => false
        };

    private static bool IsPureMathCall(SemanticExpression.Call call)
    {
        var name = call.Method?.Name ?? call.DisplayName;
        if (name is not ("Min" or "Max" or "Clamp" or "Clamp01" or "Abs" or "Sqrt"
            or "Sin" or "Cos" or "Sign"))
        {
            return false;
        }

        if (call.Method?.DeclaringType is not { } type)
        {
            return false;
        }

        return type.Namespace is "UnityEngine" or "System" or "Unity.Mathematics"
            && type.Name is "Mathf" or "Math" or "MathF" or "math";
    }

    /// <summary>
    /// 整方法里只写过一次的栈槽。float 形参跨 call 会 <c>str sN,[sp,#off]</c>，
    /// 值类型实例方法常把 <c>this</c> 打到栈上再 <c>bl ToString</c>；中间隔着
    /// 一次会破坏 v0–v7 的调用就会换块，单块转发看不见那次 store。
    /// </summary>
    /// <summary>
    /// 既把地址交给过调用、又被按位移读回过的栈局部。
    ///
    /// 被调用方能顺着这枚指针改写槽里的内容，而那次写在 IR 里看不见。<c>foreach</c> 的
    /// 枚举器就是这样：序言把整槽清零，只把首地址交给 <c>MoveNext</c>，随后代码读槽内
    /// 偏移上的 <c>Current</c>。若把清零当成"该槽唯一的写入"forward 过去，
    /// <c>Current</c> 就成了常量 0，下游 <c>if (r != null)</c> 被折成恒假，源码里那条判断
    /// 整条消失。
    ///
    /// 顺序不能忽略：<c>store(value, sp)</c>、读回、最后 <c>op_Implicit(sp)</c> 是本 pass
    /// 要收的正常栈往返——那里调用是最后一次使用，forward 成 <c>op_Implicit(value)</c>
    /// 才对。只有"读在交出地址之后"才说明被调用方可能已经改写过槽。
    ///
    /// 只认地址形态的实参：<c>load.*</c> / <c>store.*</c> / <c>ptr.*</c> 拿基址不算交出去。
    /// </summary>
    private static EscapedFrameSlots CollectByRefEscapedLocals(
        SemanticMethod method,
        IInstanceFieldLookup? lookup)
    {
        var cfg = SemanticCfg.Build(method);
        var handedOutSites = new Dictionary<int, List<(int BlockId, int StatementIndex)>>();
        var readBackSites = new Dictionary<int, List<(int BlockId, int StatementIndex)>>();
        var storedTargets = new List<((int Local, long Offset) Target, (int Local, long Offset)? Holder)>();
        var suffixFrom = new Dictionary<int, long>();
        var ranges = new List<(int Local, long Start, long End)>();
        var definitions = SemanticDefinitions.Collect(method);
        var context = method.Method.DeclaringType;
        var currentBlockId = 0;
        var currentStatementIndex = 0;
        foreach (var block in method.Blocks)
        {
            currentBlockId = block.Id;
            for (var stmtIndex = 0; stmtIndex < block.Statements.Length; stmtIndex++)
            {
                currentStatementIndex = stmtIndex;
                Visit(block.Statements[stmtIndex]);
            }
        }

        // 按真实 CFG 可达性（含循环回边、跳转表、异常边与乱序块号）判定「读在交出地址之后」，彻底取代脆弱的 block.Id 数值序。
        var locals = new HashSet<int>();
        foreach (var (localId, outs) in handedOutSites)
        {
            if (!readBackSites.TryGetValue(localId, out var reads))
            {
                continue;
            }

            var reached = false;
            foreach (var (outBlock, outIdx) in outs)
            {
                foreach (var (readBlock, readIdx) in reads)
                {
                    if (cfg.CanReachStatementAfter(outBlock, outIdx, readBlock, readIdx))
                    {
                        reached = true;
                        break;
                    }
                }

                if (reached)
                {
                    break;
                }
            }

            if (reached)
            {
                locals.Add(localId);
            }
        }

        var storedRanges = StoredRanges(method, storedTargets, definitions);
        ranges.AddRange(storedRanges);
        if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_FRAME") == "1")
        {
            Console.Error.WriteLine(
                $"[slot-escape] 交出又读回 [{string.Join(",", locals.Select(local => $"{local}@{suffixFrom.GetValueOrDefault(local)}~"))}]"
                + $" 区间 [{string.Join(",", ranges.Select(range => $"{range.Local}@{range.Start}..{range.End}"))}]");
        }

        return new EscapedFrameSlots(locals, suffixFrom, ranges, storedRanges);

        void Visit(SemanticStatement statement)
        {
            switch (statement)
            {
                case SemanticStatement.Assign assign:
                    if (assign.Target is not SemanticExpression.Local)
                    {
                        Inspect(assign.Target);
                    }

                    Inspect(assign.Value);
                    break;
                case SemanticStatement.Expression expression:
                    Inspect(expression.Value);
                    break;
                case SemanticStatement.Return { Value: { } returned }:
                    Inspect(returned);
                    break;
                case SemanticStatement.Throw { Value: { } thrown }:
                    Inspect(thrown);
                    break;
                case SemanticStatement.IndirectBranch indirect:
                    Inspect(indirect.Target);
                    break;
                case SemanticStatement.StoreIntrinsic store:
                    // 存的值本身可能是别处交出去的地址；基址那一半由 Inspect 跳过。
                    foreach (var argument in store.Arguments)
                    {
                        Inspect(argument);
                    }

                    // 存进内存的值就是本帧某格的地址（FinallyHelper 的 [&] 捕获：helper 里存着 &槽）：
                    // 从此谁都能经那根指针读写那格——之后的任何调用（描出去的析构）都可能读它，
                    // 那格上的写不能当成没人读的死写删掉，读也不能直接代成之前写的值。不看先后。
                    foreach (var value in StoredValues(store))
                    {
                        if (TryAddressSlot(value, definitions, out var local, out var offset))
                        {
                            var holder = HolderSlot(store, definitions);
                            storedTargets.Add(((local, offset), holder));
                            // 若被存进内存的值本身是一颗独立的栈槽/alloca 地址局部（如完全共享泛型 WhenAll 的 args[] 指针表），
                            // 同时按该局部自身 0 偏移登记，避免后续按原始基址局部记槽的 store（`store(task_i, x9)`）匹配不到深链归约后的根。
                            if (value is SemanticExpression.Local directLocal && directLocal.Id != local)
                            {
                                storedTargets.Add(((directLocal.Id, 0), holder));
                            }
                        }
                    }

                    break;
                case SemanticStatement.ConditionalBranch branch:
                    Inspect(branch.Condition);
                    break;
            }
        }

        void Inspect(SemanticExpression expression)
        {
            switch (expression)
            {
                case SemanticExpression.Call call:
                    if (call.Receiver is { } receiver)
                    {
                        if (BareValueReceiverSlot(call, definitions, lookup, context) is { } bareReceiver)
                        {
                            ranges.Add((bareReceiver.Local, 0, bareReceiver.Extent));
                        }
                        else
                        {
                            MarkAddress(receiver);
                        }

                        Inspect(receiver);
                    }

                    if (call.StructureReturn is { } structureReturn)
                    {
                        MarkStructureReturn(structureReturn, call.Type);
                        Inspect(structureReturn);
                    }

                    for (var index = 0; index < call.Arguments.Length; index++)
                    {
                        if (BareByRefArgumentSlot(call, index, definitions, lookup, context) is { } bareArgument)
                        {
                            ranges.Add((bareArgument.Local, 0, bareArgument.Extent));
                        }
                        else
                        {
                            MarkAddress(call.Arguments[index]);
                        }

                        Inspect(call.Arguments[index]);
                    }

                    break;
                case SemanticExpression.NewObject created:
                    foreach (var argument in created.Arguments)
                    {
                        MarkAddress(argument);
                        Inspect(argument);
                    }

                    break;
                case SemanticExpression.NewArray newArray:
                    foreach (var length in newArray.Lengths)
                    {
                        Inspect(length);
                    }

                    if (!newArray.Elements.IsDefaultOrEmpty)
                    {
                        foreach (var element in newArray.Elements)
                        {
                            Inspect(element);
                        }
                    }

                    break;
                case SemanticExpression.AddressOf addressOf:
                    MarkAddress(addressOf.Target);
                    Inspect(addressOf.Target);
                    break;
                case SemanticExpression.Dereference dereference:
                    MarkReload(dereference.Pointer);
                    Inspect(dereference.Pointer);
                    break;
                case SemanticExpression.Await awaitExpr:
                    Inspect(awaitExpr.Expression);
                    break;
                case SemanticExpression.StackAlloc stackAlloc:
                    Inspect(stackAlloc.Count);
                    break;
                case SemanticExpression.Lambda lambda:
                    foreach (var innerStmt in lambda.BodyStatements)
                    {
                        Visit(innerStmt);
                    }

                    break;
                case SemanticExpression.RuntimeIntrinsic intrinsic:
                    var isLoad = intrinsic.Name.StartsWith("load.", StringComparison.Ordinal);
                    var passthrough = isLoad
                        || intrinsic.Name.StartsWith("store.", StringComparison.Ordinal)
                        || intrinsic.Name.StartsWith("ptr.", StringComparison.Ordinal);
                    if (isLoad && intrinsic.Arguments.Length > 0)
                    {
                        MarkReload(intrinsic.Arguments[0]);
                    }

                    foreach (var argument in intrinsic.Arguments)
                    {
                        if (!passthrough)
                        {
                            MarkAddress(argument);
                        }

                        Inspect(argument);
                    }

                    // 还没解析的调用经 x8 写帧（`add x8, sp, #64; blr x9`）：这一格之后读到的不是更晚的那次写。
                    if (intrinsic.StructureReturn is { } unresolvedReturn)
                    {
                        MarkAddress(unresolvedReturn);
                        Inspect(unresolvedReturn);
                    }

                    break;
                case SemanticExpression.Binary binary:
                    Inspect(binary.Left);
                    Inspect(binary.Right);
                    break;
                case SemanticExpression.Unary unary:
                    Inspect(unary.Operand);
                    break;
                case SemanticExpression.Field { Receiver: { } target }:
                    Inspect(target);
                    break;
                case SemanticExpression.ArrayElement element:
                    Inspect(element.Array);
                    Inspect(element.Index);
                    if (element.Second is { } trailing)
                    {
                        Inspect(trailing);
                    }

                    if (!element.ExtraIndices.IsDefaultOrEmpty)
                    {
                        foreach (var extra in element.ExtraIndices)
                        {
                            Inspect(extra);
                        }
                    }

                    break;
            }
        }

        // 交出地址记所有交出点，读回记所有读回点：若存在任一交出点沿 CFG 可达任一读回点就不能 forward。
        // 只挡住从交出位移起的后缀：sret 写 Ray 在 sp+0x38，不该让 [sp+0] 上的
        // callee-saved 溅写也变成「被调用方改过」。
        void MarkAddress(SemanticExpression expression)
        {
            if (TryAddressSlot(expression, definitions, out var local, out var offset))
            {
                AddSite(handedOutSites, local, currentBlockId, currentStatementIndex);
                if (!suffixFrom.TryGetValue(local, out var start) || offset < start)
                {
                    suffixFrom[local] = offset;
                }

                if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_FRAME") == "1")
                {
                    Console.Error.WriteLine($"[slot-escape]   交出 {local}@{offset}：{SemanticDump.Expression(expression)}");
                }

                return;
            }

            // 无法折算成 `基址 ± 常数` 的地址局部（如 `alloca` 动态栈槽 `x21 = x24 - x9`）直接交给调用 / memcpy / memset 时，
            // 同样可能被被调方改写，必须记为交出，禁止跨调用前递（避免把 `store(v, x21); memcpy(x21, x0, 8); load(x21)` 误折成 `v`）。
            if (expression is SemanticExpression.Local direct
                && direct.PreferredName is not ("sp" or "wsp")
                && !IsFrameAllocation(direct, definitions))
            {
                AddSite(handedOutSites, direct.Id, currentBlockId, currentStatementIndex);
                suffixFrom[direct.Id] = 0;
            }
        }

        // sret：被调方只写 [槽, 槽 + sizeof(T))。体积量得出来就只挡这一段，不然按普通交出处理。
        void MarkStructureReturn(SemanticExpression expression, TypeConstraint returned)
        {
            if (returned is TypeConstraint.ManagedValue { Type: { } key }
                && lookup?.UnboxedInstanceSize(key, context) is { } size
                && size > 0
                && TryAddressSlot(expression, definitions, out var local, out var offset))
            {
                ranges.Add((local, offset, offset + size));
                return;
            }

            MarkAddress(expression);
        }

        void MarkReload(SemanticExpression expression) =>
            Mark(expression, readBackSites, currentBlockId, currentStatementIndex);

        static void AddSite(
            Dictionary<int, List<(int BlockId, int StatementIndex)>> into,
            int local,
            int blockId,
            int statementIndex)
        {
            if (!into.TryGetValue(local, out var list))
            {
                into[local] = list = [];
            }

            list.Add((blockId, statementIndex));
        }

        static void Mark(
            SemanticExpression expression,
            Dictionary<int, List<(int BlockId, int StatementIndex)>> into,
            int blockId,
            int statementIndex)
        {
            switch (expression)
            {
                case SemanticExpression.Local local:
                    AddSite(into, local.Id, blockId, statementIndex);
                    break;
                case SemanticExpression.Binary { Operator: "+" or "-" } binary:
                    Mark(binary.Left, into, blockId, statementIndex);
                    Mark(binary.Right, into, blockId, statementIndex);
                    break;
                case SemanticExpression.RuntimeIntrinsic intrinsic
                    when intrinsic.Name.StartsWith("ptr.", StringComparison.Ordinal)
                        || intrinsic.Name is "arm64.add":
                    foreach (var argument in intrinsic.Arguments)
                    {
                        Mark(argument, into, blockId, statementIndex);
                    }

                    break;
            }
        }
    }

    /// <summary>
    /// 写入的值（去掉末尾的基址 / 位移）。位移为 0 时降层不带位移实参：末参是常量才是位移，基址在它前面。
    /// </summary>
    /// <summary>这次写落在帧上的哪一格（基址是帧地址、位移是常量）；说不清返回 null。</summary>
    private static (int Local, long Offset)? HolderSlot(
        SemanticStatement.StoreIntrinsic store,
        IReadOnlyDictionary<int, SemanticExpression> definitions) =>
        store.Arguments.Length >= 3
        && TryConstant(store.Arguments[^1], out var displacement)
        && TryBaseSlot(store.Arguments[^2], definitions, out var local, out var offset)
            ? (local, offset + displacement)
            : null;

    /// <summary>读写的基址落在哪一格：帧根局部本身就是它自己的第 0 格，否则按 <see cref="TryAddressSlot"/>。</summary>
    private static bool TryBaseSlot(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out int local,
        out long offset)
    {
        if (expression is SemanticExpression.Local root)
        {
            local = root.Id;
            offset = 0;
            if (!definitions.TryGetValue(root.Id, out var defined)
                || !TryAddressSlot(defined, definitions, out var inner, out var at))
            {
                return true;
            }

            local = inner;
            offset = at;
            return true;
        }

        return TryAddressSlot(expression, definitions, out local, out offset);
    }

    /// <summary>
    /// 存进内存的帧地址能被经那根指针访问到的范围。持有它的那一格的每一次读，结果都只拿来当基址按常量位移读写时，
    /// 范围就是这些访问盖到的最远处（并进来的析构 <c>*(*cap + k)</c> 看得见）；那一格的读另作他用、那一格本身也被交出去、
    /// 或者说不清持有它的是哪一格时，按 <see cref="StoredReach"/> 字节算。只挡住这一段，帧上别处的死写照删。
    /// </summary>
    private static List<(int Local, long Start, long End)> StoredRanges(
        SemanticMethod method,
        List<((int Local, long Offset) Target, (int Local, long Offset)? Holder)> targets,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var result = new List<(int Local, long Start, long End)>();
        if (targets.Count == 0)
        {
            return result;
        }

        var expressions = method.Blocks
            .SelectMany(block => block.Statements)
            .ToArray();
        var handed = HandedFrameAddresses(expressions, definitions);
        foreach (var (target, holder) in targets)
        {
            // 持有它的那一格能被调用够到（helper 基址交给了描出去的析构）：被调方怎么解引用看不见。
            var extent = holder is { } slot
                && !handed.Any(address => address.Local == slot.Local && address.Offset <= slot.Offset && slot.Offset < address.Offset + StoredReach)
                    ? DereferenceExtent(expressions, slot, definitions)
                    : StoredReach;
            result.Add((target.Local, target.Offset, target.Offset + extent));
        }

        return result;
    }

    /// <summary>交给调用 / 构造 / 运行时原语（读写原语除外）的帧地址。</summary>
    private static List<(int Local, long Offset)> HandedFrameAddresses(
        SemanticStatement[] statements,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var handed = new List<(int Local, long Offset)>();
        void Hand(SemanticExpression argument)
        {
            if (TryAddressSlot(argument, definitions, out var local, out var offset))
            {
                handed.Add((local, offset));
            }
        }

        foreach (var expression in statements.SelectMany(SemanticExpressionWalk.All))
        {
            switch (expression)
            {
                case SemanticExpression.Call call:
                    if (call.Receiver is { } receiver)
                    {
                        Hand(receiver);
                    }

                    if (call.StructureReturn is { } structureReturn)
                    {
                        Hand(structureReturn);
                    }

                    foreach (var argument in call.Arguments)
                    {
                        Hand(argument);
                    }

                    break;
                case SemanticExpression.NewObject created:
                    foreach (var argument in created.Arguments)
                    {
                        Hand(argument);
                    }

                    break;
                case SemanticExpression.RuntimeIntrinsic intrinsic
                    when !intrinsic.Name.StartsWith("load.", StringComparison.Ordinal)
                        && !intrinsic.Name.StartsWith("ptr.", StringComparison.Ordinal)
                        && !intrinsic.Name.StartsWith("il2cpp.write_barrier", StringComparison.Ordinal):
                    foreach (var argument in intrinsic.Arguments)
                    {
                        Hand(argument);
                    }

                    if (intrinsic.StructureReturn is { } unresolvedReturn)
                    {
                        Hand(unresolvedReturn);
                    }

                    break;
            }
        }

        return handed;
    }

    private const long StoredReach = 256;

    private static long DereferenceExtent(
        SemanticStatement[] statements,
        (int Local, long Offset) holder,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        bool IsHolderLoad(SemanticExpression expression) =>
            expression is SemanticExpression.RuntimeIntrinsic { Name: var name } load
            && name.StartsWith("load.", StringComparison.Ordinal)
            && load.Arguments.Length is 1 or 2
            && TryBaseSlot(load.Arguments[0], definitions, out var local, out var offset)
            && local == holder.Local
            && offset + (load.Arguments.Length == 2 && TryConstant(load.Arguments[1], out var displacement) ? displacement : 0) == holder.Offset
            && (load.Arguments.Length == 1 || TryConstant(load.Arguments[1], out _));
        bool IsPointer(SemanticExpression expression) =>
            IsHolderLoad(expression)
            || expression is SemanticExpression.Local local
                && definitions.TryGetValue(local.Id, out var defined)
                && IsHolderLoad(defined);

        var extent = 0L;
        var other = false;
        void Use(SemanticExpression expression, bool asBase, long displacement, long width)
        {
            if (IsPointer(expression))
            {
                if (asBase)
                {
                    extent = Math.Max(extent, displacement + width);
                }
                else
                {
                    other = true;
                }

                return;
            }

            switch (expression)
            {
                case SemanticExpression.RuntimeIntrinsic { Name: var name } access
                    when name.StartsWith("load.", StringComparison.Ordinal) && access.Arguments.Length is 1 or 2:
                    Use(
                        access.Arguments[0],
                        true,
                        access.Arguments.Length == 2 && TryConstant(access.Arguments[1], out var at) ? at : 0,
                        access.AccessWidth > 0 ? access.AccessWidth : 16);
                    if (access.Arguments.Length == 2)
                    {
                        Use(access.Arguments[1], false, 0, 0);
                    }

                    return;
                case SemanticExpression.Local:
                    return;
            }

            foreach (var child in SemanticExpressionWalk.Children(expression))
            {
                Use(child, false, 0, 0);
            }
        }

        foreach (var statement in statements)
        {
            switch (statement)
            {
                // 读出来的指针赋给局部：用处另看（局部的定义式就是那次读）。
                case SemanticStatement.Assign { Target: SemanticExpression.Local, Value: var value } when IsHolderLoad(value):
                    continue;
                case SemanticStatement.StoreIntrinsic store when store.Arguments.Length >= 3:
                    var width = store.Arguments.Length > 3 ? 2L * Math.Max(1, store.AccessWidth) : store.AccessWidth > 0 ? store.AccessWidth : 16;
                    Use(store.Arguments[^2], true, TryConstant(store.Arguments[^1], out var displacement) ? displacement : 0, width);
                    foreach (var value in store.Arguments[..^2])
                    {
                        Use(value, false, 0, 0);
                    }

                    continue;
            }

            foreach (var root in SemanticExpressionWalk.Roots(statement))
            {
                Use(root, false, 0, 0);
            }
        }

        // 经这格读出的指针被另作他用（交给调用、存起来、参与运算）：看不清访问范围。
        return other || extent == 0 ? StoredReach : extent;
    }

    private static IEnumerable<SemanticExpression> StoredValues(SemanticStatement.StoreIntrinsic store) =>
        store.Arguments.Length < 2
            ? []
            : SemanticConstants.TryInt64(store.Arguments[^1], out _) && store.Arguments.Length >= 3
                ? store.Arguments[..^2]
                : store.Arguments[..^1];

    private static Dictionary<int, ImmutableArray<SemanticExpression>> CollectAssignments(
        SemanticMethod method)
    {
        var assigns = new Dictionary<int, List<SemanticExpression>>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is not SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local target
                } assign)
            {
                continue;
            }

            if (!assigns.TryGetValue(target.Id, out var values))
            {
                values = [];
                assigns[target.Id] = values;
            }

            values.Add(assign.Value);
        }

        return assigns.ToDictionary(
            entry => entry.Key,
            entry => entry.Value.ToImmutableArray());
    }

    private static Dictionary<(int Local, long Offset), SemanticExpression> CollectUniqueSpills(
        SemanticMethod method,
        EscapedFrameSlots escaped,
        IReadOnlyDictionary<int, ImmutableArray<SemanticExpression>> assignments,
        out Dictionary<(int Local, long Offset), SemanticExpression> fieldBacked)
    {
        var definitions = SemanticDefinitions.Collect(method);
        var spills = new Dictionary<(int Local, long Offset), SemanticExpression>();
        var ambiguous = new HashSet<(int Local, long Offset)>();
        var frameLocals = SeedStackPointerLocals(method);
        var written = new HashSet<(int Local, long Offset)>();
        fieldBacked = [];
        // 本块里到这一句为止每个局部最后一次赋的值（见 IsReloadOfSlot）。
        SemanticBlock? currentBlock = null;
        var assignedInBlock = new Dictionary<int, SemanticExpression>();
        foreach (var (block, statement) in method.Blocks.SelectMany(block => block.Statements.Select(statement => (block, statement))))
        {
            if (!ReferenceEquals(block, currentBlock))
            {
                currentBlock = block;
                assignedInBlock.Clear();
            }

            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local blockTarget, Value: var blockValue })
            {
                assignedInBlock[blockTarget.Id] = blockValue;
            }

            foreach (var (slot, value) in CollectSpills(statement))
            {
                written.Add(slot);
                // 整方法唯一一次写、跨块转发并删写：只对帧上的槽成立。
                if (escaped.Blocks(slot) || !IsFrameSlot(slot, definitions, frameLocals))
                {
                    continue;
                }

                if (spills.TryGetValue(slot, out var existing))
                {
                    if (IsZeroOrPlaceholder(existing) && !IsZeroOrPlaceholder(value))
                    {
                        spills[slot] = value;
                        continue;
                    }

                    if (!IsZeroOrPlaceholder(existing) && IsZeroOrPlaceholder(value))
                    {
                        continue;
                    }

                    // 两次 Class::Init 把同一对 SIMD 寄存器溅到同一槽，值没变。
                    if (SameSpillValue(existing, value))
                    {
                        continue;
                    }

                    // 第二次溅的是第一次读回来的值（ldp 之后再 stp），槽里仍是原先那份。
                    if (IsReloadOfSlot(value, slot, definitions, assignments, held: existing, assignedInBlock))
                    {
                        continue;
                    }

                    if (IsReloadOfSlot(existing, slot, definitions, assignments, held: value, assignedInBlock: null))
                    {
                        spills[slot] = value;
                        continue;
                    }

                    ambiguous.Add(slot);
                    continue;
                }

                spills[slot] = value;
            }
        }

        foreach (var slot in ambiguous)
        {
            spills.Remove(slot);
            if (TryFieldBackedSpill(method, slot, definitions) is { } field)
            {
                fieldBacked[slot] = field;
            }
        }

        // 见 DropSlotsReading：不分先后的表说不清读的那一格写在这次溅之前还是之后，那一格只要写过就不算唯一的值。
        foreach (var (slot, value) in spills.ToArray())
        {
            if (FrameReads(value, definitions).Any(read => written.Any(other => other.Local == read.Local
                    && other.Offset < read.Offset + 16
                    && read.Offset < other.Offset + 16)))
            {
                spills.Remove(slot);
            }
        }

        return spills;
    }

    /// <summary>
    /// unique 槽在某个程序点上，沿来路最后一次落在它上面的写是什么。
    /// </summary>
    private enum UniqueReach
    {
        /// <summary>来路上没人写过。Class::Init 守卫的已就绪路径就是这样：寄存器没被溅出去，
        /// 汇合块里按帧读的仍是同一个寄存器值，可以换成 unique 值。</summary>
        Untouched = 0,

        /// <summary>最后一次写就是 unique 写（同值多写、读回再写都算它）。</summary>
        Unique = 1,

        /// <summary>某条来路上最后一次写是别的东西：占位 / 清零、盖住它的邻槽写。这里读到的不是 unique 值。</summary>
        Other = 2,

        /// <summary>所有写过的来路上，最后都是一次更宽的写把它整个盖住（<c>str q</c> 的高半段）：这几个字节是那次写的一部分，不是另一颗值。</summary>
        Covered = 3
    }

    /// <summary>
    /// unique 表里每个槽在每个块入口的 <see cref="UniqueReach"/>。unique 表只说"整方法就这一次真正的写"，
    /// 不说这次写到没到读的位置：先 <c>str d1</c> 存一颗还没绑定的寄存器（占位）、读回、随后才写
    /// 真正的值——读到的是占位，不是后面那次写；换成后面的值会让定义链接成环
    /// （v0 用 v4，v4 又变成 v0），之后每趟代入都把表达式翻一倍，最后整个进程栈溢出。
    ///
    /// 汇合按 <see cref="UniqueReach.Other"/> 优先：任何一条来路读到别的值就不能换。没人写过的来路
    /// 不拦（<see cref="UniqueReach.Untouched"/>），否则 Class::Init 守卫两侧汇合后的帧读就全丢了。
    /// 前向迭代到不动点。
    /// </summary>
    private static Dictionary<int, HashSet<int>> ComputeDominators(
        SemanticMethod method,
        IReadOnlyList<SemanticBlock> order,
        Dictionary<int, List<(int Id, bool IsException)>> predecessors)
    {
        var all = order.Select(b => b.Id).ToHashSet();
        var doms = order.ToDictionary(b => b.Id, _ => new HashSet<int>(all));
        if (doms.ContainsKey(method.EntryBlockId))
        {
            doms[method.EntryBlockId] = [method.EntryBlockId];
        }

        var changed = true;
        while (changed)
        {
            changed = false;
            foreach (var block in order)
            {
                if (block.Id == method.EntryBlockId
                    || !predecessors.TryGetValue(block.Id, out var preds)
                    || preds.Count == 0)
                {
                    continue;
                }

                HashSet<int>? merged = null;
                foreach (var (predId, _) in preds)
                {
                    if (!doms.TryGetValue(predId, out var predDom))
                    {
                        continue;
                    }

                    if (merged is null)
                    {
                        merged = [.. predDom];
                    }
                    else
                    {
                        merged.IntersectWith(predDom);
                    }
                }

                merged ??= [];
                merged.Add(block.Id);
                if (!merged.SetEquals(doms[block.Id]))
                {
                    doms[block.Id] = merged;
                    changed = true;
                }
            }
        }

        return doms;
    }

    private static Dictionary<int, HashSet<int>> CollectLocalDefBlocks(SemanticMethod method)
    {
        var map = new Dictionary<int, HashSet<int>>();
        foreach (var block in method.Blocks)
        {
            foreach (var stmt in block.Statements)
            {
                if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local local })
                {
                    if (!map.TryGetValue(local.Id, out var set))
                    {
                        map[local.Id] = set = [];
                    }

                    set.Add(block.Id);
                }
            }
        }

        return map;
    }

    private static bool ValueDominatesBlock(
        SemanticExpression value,
        int targetBlock,
        Dictionary<int, HashSet<int>> dominators,
        Dictionary<int, HashSet<int>> localDefBlocks)
    {
        if (!dominators.TryGetValue(targetBlock, out var domSet))
        {
            return false;
        }

        foreach (var local in SemanticExpressionWalk.All(value).OfType<SemanticExpression.Local>())
        {
            if (localDefBlocks.TryGetValue(local.Id, out var defBlocks)
                && !defBlocks.Any(defBlock => defBlock != targetBlock && domSet.Contains(defBlock)))
            {
                return false;
            }
        }

        return true;
    }

    private Dictionary<int, Dictionary<(int Local, long Offset), UniqueReach>> AnalyzeUniqueAvailability(
        SemanticMethod method,
        IReadOnlyDictionary<(int Local, long Offset), SemanticExpression> unique,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, ImmutableArray<SemanticExpression>> assignments,
        IInstanceFieldLookup? lookup,
        TypeKey context,
        SpillStability? stability,
        Dictionary<int, bool> frameLocals,
        IReadOnlySet<int> multiDefFrameLocals)
    {
        var incoming = new Dictionary<int, Dictionary<(int Local, long Offset), UniqueReach>>();
        if (unique.Count == 0 && t_rewrittenSlots is not { Count: > 0 })
        {
            return incoming;
        }

        var predecessors = new Dictionary<int, List<(int Id, bool IsException)>>();
        foreach (var block in method.Blocks)
        {
            predecessors[block.Id] = [];
        }

        foreach (var block in method.Blocks)
        {
            foreach (var successor in SemanticReachability.StatementSuccessors(block))
            {
                if (predecessors.TryGetValue(successor, out var list) && !list.Contains((block.Id, false)))
                {
                    list.Add((block.Id, false));
                }
            }

            foreach (var handler in block.ExceptionSuccessors)
            {
                if (predecessors.TryGetValue(handler, out var list) && !list.Contains((block.Id, true)))
                {
                    list.Add((block.Id, true));
                }
            }
        }

        // 槽里存的是个多次赋值的局部：存完之后它又被赋值的话，读槽读到的是存进去的那个旧值，不再等于这个局部。
        // 拆 lane 之后 φ 连着的几个值共用一个局部（循环外算好存进槽、每圈读回，循环里这个寄存器又当临时量用），不记这一条就把读回换成了被改过的局部（错码）。
        var heldBy = new Dictionary<int, List<(int Local, long Offset)>>();
        foreach (var (slot, value) in unique)
        {
            foreach (var local in SemanticExpressionWalk.All(value).OfType<SemanticExpression.Local>().Where(local => !definitions.ContainsKey(local.Id)))
            {
                if (!heldBy.TryGetValue(local.Id, out var slots))
                {
                    heldBy[local.Id] = slots = [];
                }

                slots.Add(slot);
            }
        }

        var order = ReversePostOrder(method);
        var dominators = ComputeDominators(method, order, predecessors);
        var localDefBlocks = CollectLocalDefBlocks(method);
        var outgoing = new Dictionary<int, Dictionary<(int Local, long Offset), UniqueReach>>();
        // 入口 sp 及以上的格是本方法的入参区（再往上是调用者的帧），入口时已经是调用者写好的值：那里「没人写过」
        // 不是 Untouched。方法里唯一那次写（尾调用前往入参区写实参）到不了它前面的读。
        var callerWritten = unique.Keys.Where(slot => IsCallerWritten(slot, definitions)).ToHashSet();
        var changed = true;
        var guard = 0;
        while (changed && guard++ < method.Blocks.Count * 4 + 4)
        {
            changed = false;
            foreach (var block in order)
            {
                var joined = new Dictionary<(int Local, long Offset), UniqueReach>();
                if (block.Id == method.EntryBlockId)
                {
                    foreach (var slot in callerWritten)
                    {
                        joined[slot] = UniqueReach.Other;
                    }
                }

                var mergedAny = block.Id == method.EntryBlockId;
                foreach (var (predecessor, isException) in predecessors[block.Id])
                {
                    // 异常边不能将 try 块出口才发生的写入带入 catch/finally：异常可能在写入之前就已抛出，
                    // 取受保护块入口状态与出口状态的交集（块内才写入的槽置为 Other）。
                    Dictionary<(int Local, long Offset), UniqueReach>? reaching;
                    if (isException)
                    {
                        if (!incoming.TryGetValue(predecessor, out var predIn))
                        {
                            continue;
                        }

                        reaching = new Dictionary<(int Local, long Offset), UniqueReach>(predIn);
                        if (outgoing.TryGetValue(predecessor, out var predOut))
                        {
                            foreach (var (slot, outReach) in predOut)
                            {
                                var inReach = predIn.GetValueOrDefault(slot);
                                if (outReach != inReach)
                                {
                                    reaching[slot] = UniqueReach.Other;
                                }
                            }
                        }
                    }
                    else if (!outgoing.TryGetValue(predecessor, out reaching))
                    {
                        continue;
                    }

                    if (!mergedAny)
                    {
                        foreach (var (slot, reach) in reaching)
                        {
                            joined[slot] = reach;
                        }

                        mergedAny = true;
                        continue;
                    }

                    // 正常汇合：
                    // - 两侧相同：保持不变；
                    // - 一侧 Unique + 另一侧 Untouched（如 Class::Init 冷路径溢出寄存器，快路径原样在寄存器里）：
                    //   仅当非调用方写入槽且 unique[slot] 依赖的所有局部均严格支配本汇合块（确保快路径该值也早已定义）时
                    //   才保留 Unique；否则降为 Other，绝不把仅在单分支里计算的值跨未写入路径前递！
                    var allKeys = new HashSet<(int Local, long Offset)>(joined.Keys);
                    allKeys.UnionWith(reaching.Keys);
                    foreach (var slot in allKeys)
                    {
                        var left = joined.GetValueOrDefault(slot);
                        var right = reaching.GetValueOrDefault(slot);
                        if (left == right)
                        {
                            joined[slot] = left;
                        }
                        else if (!isException
                            && ((left == UniqueReach.Unique && right == UniqueReach.Untouched)
                                || (left == UniqueReach.Untouched && right == UniqueReach.Unique))
                            && !callerWritten.Contains(slot)
                            && unique.TryGetValue(slot, out var uniqueVal)
                            && ValueDominatesBlock(uniqueVal, block.Id, dominators, localDefBlocks))
                        {
                            joined[slot] = UniqueReach.Unique;
                        }
                        else
                        {
                            joined[slot] = UniqueReach.Other;
                        }
                    }
                }

                incoming[block.Id] = joined;
                var next = new Dictionary<(int Local, long Offset), UniqueReach>(joined);
                var assignedInBlock = new Dictionary<int, SemanticExpression>();
                for (var index = 0; index < block.Statements.Length; index++)
                {
                    var statement = block.Statements[index];
                    if (statement is SemanticStatement.MemoryFence)
                    {
                        foreach (var key in unique.Keys)
                        {
                            next[key] = UniqueReach.Other;
                        }

                        continue;
                    }

                    if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local blockTarget, Value: var blockValue })
                    {
                        assignedInBlock[blockTarget.Id] = blockValue;
                    }

                    var spills = CollectSpills(statement);
                    if (spills.Count > 0)
                    {
                        ApplyUniqueSpillTransfer(statement, spills, next, unique, definitions, assignments, lookup, context, assignedInBlock);
                    }
                    else if (MayWriteFrame(statement, definitions, frameLocals, multiDefFrameLocals))
                    {
                        foreach (var slot in unique.Keys)
                        {
                            if (IsFrameSlot(slot, definitions, frameLocals))
                            {
                                next[slot] = UniqueReach.Other;
                            }
                        }
                    }

                    // call.memcpy / call.memmove / call.memset 直接写入目的地址（即使目的地址是动态偏移的局部，如 x21#912）：
                    // 使该目的基址对应的 unique 槽作废，避免跨块前递越过内存拷贝/清零。
                    foreach (var node in SemanticExpressionWalk.All(statement))
                    {
                        if (node is SemanticExpression.RuntimeIntrinsic
                            {
                                Name: "call.memcpy" or "memcpy" or "call.memmove" or "memmove" or "call.memset" or "memset",
                                Arguments: [var destination, ..]
                            })
                        {
                            if (TryAddressSlot(destination, definitions, out var dstLocal, out var dstOffset))
                            {
                                foreach (var slot in unique.Keys)
                                {
                                    if (slot.Local == dstLocal && slot.Offset >= dstOffset)
                                    {
                                        next[slot] = UniqueReach.Other;
                                    }
                                }
                            }
                            else if (destination is SemanticExpression.Local directDst)
                            {
                                foreach (var slot in unique.Keys)
                                {
                                    if (slot.Local == directDst.Id)
                                    {
                                        next[slot] = UniqueReach.Other;
                                    }
                                }
                            }
                        }
                    }

                    if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local assigned }
                        && heldBy.TryGetValue(assigned.Id, out var stale))
                    {
                        foreach (var slot in stale)
                        {
                            next[slot] = UniqueReach.Other;
                        }
                    }

                    // 这一句写到了槽里那个式子读的内存 / 改了它读的局部：此后读槽读到的是写那一刻的旧值，不再等于这个式子（SpillStability）。
                    stability?.MarkChanged(stability.WritesAt(block.Id, index), unique, next, unchangedLocal: null);
                }

                if (!outgoing.TryGetValue(block.Id, out var previous) || !SameReach(previous, next))
                {
                    outgoing[block.Id] = next;
                    changed = true;
                }
            }
        }

        return incoming;
    }

    /// <summary>槽在入口 sp 及以上（相对入口 sp 的位移 ≥ 0）：基址是开槽局部，沿定义链算出它的位移。</summary>
    private static bool IsCallerWritten(
        (int Local, long Offset) slot,
        IReadOnlyDictionary<int, SemanticExpression> definitions) =>
        definitions.TryGetValue(slot.Local, out var defined)
        && FramePointerAddressFolding.StackAllocationOffset(defined, definitions) is { } allocation
        && allocation + slot.Offset >= 0;

    private static bool SameReach(
        Dictionary<(int Local, long Offset), UniqueReach> left,
        Dictionary<(int Local, long Offset), UniqueReach> right)
    {
        foreach (var slot in left.Keys.Concat(right.Keys))
        {
            if (left.GetValueOrDefault(slot) != right.GetValueOrDefault(slot))
            {
                return false;
            }
        }

        return true;
    }

    /// <summary>
    /// 一条 store 语句之后 unique 槽的状态：写的就是 unique 值 → <see cref="UniqueReach.Unique"/>；
    /// 占位 / 清零 → <see cref="UniqueReach.Other"/>；读回本槽再写 → 不变；
    /// 落在别的键上但字节范围盖到本槽 → <see cref="UniqueReach.Other"/>。
    /// </summary>
    private void ApplyUniqueSpillTransfer(
        SemanticStatement statement,
        List<((int Local, long Offset) Slot, SemanticExpression Value)> spills,
        Dictionary<(int Local, long Offset), UniqueReach> reach,
        IReadOnlyDictionary<(int Local, long Offset), SemanticExpression> unique,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, ImmutableArray<SemanticExpression>> assignments,
        IInstanceFieldLookup? lookup,
        TypeKey context,
        IReadOnlyDictionary<int, SemanticExpression> assignedInBlock)
    {
        foreach (var (slot, value) in spills)
        {
            var width = SpillWidth(statement, value, lookup, context);
            foreach (var (tracked, expected) in unique)
            {
                if (tracked.Local != slot.Local)
                {
                    continue;
                }

                if (tracked == slot)
                {
                    if (IsZeroOrPlaceholder(value))
                    {
                        reach[slot] = UniqueReach.Other;
                    }
                    else if (ReferenceEquals(value, expected) || SameSpillValue(value, expected))
                    {
                        reach[slot] = UniqueReach.Unique;
                    }
                    else if (!IsReloadOfSlot(value, slot, definitions, assignments, held: expected, assignedInBlock))
                    {
                        reach[slot] = UniqueReach.Other;
                    }

                    continue;
                }

                // 同一条成对写的另一路各写各的字节：还没定型的那一路按 8 字节估，`stp s12, s11` 的第二路就把第一路杀了。
                if (spills.Any(other => other.Slot == tracked))
                {
                    continue;
                }

                var trackedWidth = SpillWidth(statement: null, expected, lookup, context);
                if (slot.Offset < tracked.Offset + trackedWidth && tracked.Offset < slot.Offset + width)
                {
                    reach[tracked] = slot.Offset <= tracked.Offset
                        && tracked.Offset + trackedWidth <= slot.Offset + width
                        && !IsZeroOrPlaceholder(value)
                            ? UniqueReach.Covered
                            : UniqueReach.Other;
                }
            }

            // 写过不止一次的格没有唯一的值可前递，但旁边那格的宽读要知道此刻这几个字节算不算另一颗值：
            // 最后一次写落在它自己头上 → Other；被一次更宽的写整个盖住 → Covered（与上面 unique 槽被邻槽写盖住同一条规矩）。
            if (t_rewrittenSlots is not { Count: > 0 } rewritten)
            {
                continue;
            }

            foreach (var (tracked, trackedWidth) in rewritten)
            {
                if (tracked.Local != slot.Local)
                {
                    continue;
                }

                if (tracked == slot)
                {
                    reach[tracked] = UniqueReach.Other;
                }
                else if (!spills.Any(other => other.Slot == tracked)
                    && slot.Offset < tracked.Offset + trackedWidth
                    && tracked.Offset < slot.Offset + width)
                {
                    reach[tracked] = slot.Offset <= tracked.Offset
                        && tracked.Offset + trackedWidth <= slot.Offset + width
                        && !IsZeroOrPlaceholder(value)
                            ? UniqueReach.Covered
                            : UniqueReach.Other;
                }
            }
        }
    }

    /// <summary>
    /// 整方法有过非占位写、却不在 unique 表里的格（写过不止一次，或地址交出去过）→ 那些写里最宽的一次（字节）。
    /// 它们在每个程序点上的状态和 unique 槽记在同一张表里（<see cref="ApplyUniqueSpillTransfer"/>），只用来回答「邻格此刻是不是另一颗值」。
    /// </summary>
    private Dictionary<(int Local, long Offset), long>? t_rewrittenSlots;

    private static Dictionary<(int Local, long Offset), long> RewrittenSlots(
        SemanticMethod method,
        IReadOnlyDictionary<(int Local, long Offset), SemanticExpression> unique,
        IInstanceFieldLookup? lookup,
        TypeKey context)
    {
        var widths = new Dictionary<(int Local, long Offset), long>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            foreach (var (slot, value) in CollectSpills(statement))
            {
                if (unique.ContainsKey(slot) || IsZeroOrPlaceholder(value))
                {
                    continue;
                }

                widths[slot] = Math.Max(widths.GetValueOrDefault(slot), SpillWidth(statement, value, lookup, context));
            }
        }

        return widths;
    }

    /// <summary>
    /// 一次溅写盖住几个字节。类型量得出就按类型（f128 的 q 寄存器 16、值类型按体积）；
    /// 量不出时按这条写指令：成对写每路是 <c>abi.pair-stride</c>，单写是指令宽度；连指令宽度也没有才
    /// <c>store.compound</c> 按 16、其余按 8——这里只用来判断邻槽是否被盖住，
    /// 不能像 <see cref="StoreWidth"/> 那样按 32 保守，否则相邻的 HFA lane 会互相打掉。
    /// 寄存器还没定型的 <c>stp s14, s13, [sp, #8]</c> 第一路按 16 算就盖到了 [8, 24)，把 sp+20 上另一对
    /// float 溢出的可见性杀掉，循环里 <c>ldp</c> 读回的那一路转不过去，留成帧读。
    /// </summary>
    private static long SpillWidth(
        SemanticStatement? statement,
        SemanticExpression value,
        IInstanceFieldLookup? lookup,
        TypeKey context) =>
        InstructionSpillWidth(statement) is { } written
            ? written
            : value.Type switch
        {
            _ when IndirectResultAbi.IsPointerToCallerCopy(value, lookup) => 8,
            TypeConstraint.ManagedValue { Type: { } key }
                when lookup?.UnboxedInstanceSize(key, context) is { } size && size > 0 => Math.Max(size, 4),
            TypeConstraint.Integer { Width: > 0 } integer => Math.Max(1, integer.Width / 8),
            TypeConstraint.Float { Width: > 0 } floating => Math.Max(1, floating.Width / 8),
            TypeConstraint.ManagedReference or TypeConstraint.NativePointer => 8,
            _ => statement switch
            {
                SemanticStatement.StoreIntrinsic { Name: "store.compound" } when TryInstructionPairStride(statement, out var stride) => stride,
                SemanticStatement.StoreIntrinsic { Name: "store.compound" } => 16,
                SemanticStatement.StoreIntrinsic { Name: "store.unknown", AccessWidth: > 0 and var width } => width,
                _ => 8
            }
        };

    /// <summary>
    /// 这条写指令每一路写了几个字节。指令本身的宽度先于值的类型：<c>stp q3, q2</c> 里 v2 哪怕只算出了两条 lane（定成 f64），写的也是 16 字节，
    /// 盖掉的是槽里后面那半段（g2 ScreenSpaceOutline.ComputeComposeRect：高半段上另一条路先前写的 lane 一直算「还可见」，整次读回就转发不成，读到了更早那颗 (1, 1)）。
    /// </summary>
    private static long? InstructionSpillWidth(SemanticStatement? statement) =>
        statement is SemanticStatement.StoreIntrinsic { Name: "store.compound" or "store.unknown", AccessWidth: > 0 and var total } store
            ? total / (store.Arguments.Length == 4 || store.Arguments.Length == 3 && store.Arguments[2] is SemanticExpression.Local ? 2 : 1)
            : null;

    /// <summary>
    /// unique 表在某个程序点上的可见部分：只露出此刻读得到 unique 值的槽（来路上没人写过、
    /// 或最后一次写就是它）。问到了表里有、但此刻读到的是别的值的槽，记进 <c>blocked</c>——
    /// 那条读没换成值，槽上的写不能按 unique 的规矩删。
    /// </summary>
    private sealed class AvailableUniqueSpills(
        IReadOnlyDictionary<(int Local, long Offset), SemanticExpression> unique,
        Dictionary<(int Local, long Offset), UniqueReach> reach,
        HashSet<(int Local, long Offset)> blocked)
        : IReadOnlyDictionary<(int Local, long Offset), SemanticExpression>
    {
        public SemanticExpression this[(int Local, long Offset) key] =>
            TryGetValue(key, out var value) ? value : throw new KeyNotFoundException();

        public IEnumerable<(int Local, long Offset)> Keys =>
            unique.Keys.Where(key => reach.GetValueOrDefault(key) == UniqueReach.Unique);

        public IEnumerable<SemanticExpression> Values => Keys.Select(key => unique[key]);

        public int Count => Keys.Count();

        public bool ContainsKey((int Local, long Offset) key) => TryGetValue(key, out _);

        /// <summary>
        /// 这一位移上有过溅写，哪怕当前读点把它当成占位、不能拿来替换。
        /// 占位的 <c>str s2</c> 紧挨着一条 4 字节 <c>str</c> 时，<c>ldp</c> 不能收成低地址那一颗。
        /// 写过不止一次的格不在 unique 表里（g3 TournamentManager.SyncPlayers：<c>[sp+4]</c> 的 score 循环里写一次、循环后又写一次，
        /// <c>ldr x1, [sp]</c> 一次读回 id 和 score）：此刻它上面最后一次写是它自己的那颗值时（见 <see cref="RewrittenSlots"/>）同样占着。
        /// </summary>
        public bool Occupies((int Local, long Offset) key) =>
            unique.ContainsKey(key) || reach.GetValueOrDefault(key) == UniqueReach.Other;

        /// <summary>此刻这一位移上的字节属于一次盖住它的更宽的写。</summary>
        public bool Covered((int Local, long Offset) key) => reach.GetValueOrDefault(key) == UniqueReach.Covered;

        /// <summary>这一位移上整方法只有清零 / 占位写（表里留下的就是那颗 0）。</summary>
        public bool OnlyPlaceholderWrites((int Local, long Offset) key) =>
            unique.TryGetValue(key, out var raw) && IsZeroOrPlaceholder(raw);

        public bool TryGetValue((int Local, long Offset) key, out SemanticExpression value)
        {
            if (!unique.TryGetValue(key, out value!))
            {
                return false;
            }

            // 来路上至少有一条写过才算数。所有来路都没写过（Untouched）时这次读在 unique 写之前，读到的是更早的东西
            // （sret 落在这格、调用写的），用后面那次写回答前面的读会连成 x = x，真实来源就没了。
            if (reach.GetValueOrDefault(key) == UniqueReach.Unique)
            {
                return true;
            }

            blocked.Add(key);
            value = default!;
            return false;
        }

        public IEnumerator<KeyValuePair<(int Local, long Offset), SemanticExpression>> GetEnumerator() =>
            Keys.Select(key => new KeyValuePair<(int Local, long Offset), SemanticExpression>(key, unique[key])).GetEnumerator();

        System.Collections.IEnumerator System.Collections.IEnumerable.GetEnumerator() => GetEnumerator();
    }

    /// <summary>
    /// 同一栈槽在不同路径上各写一次，值不同，但每路写的都是刚赋给同一字段的值：
    /// <c>inputDelta = clamped; str q, [sp,#off]</c> / <c>inputDelta = delta; str q, [sp,#off]</c>
    /// 再 <c>ldr</c> 传给调用。槽里就是那颗字段，不是更早那个还没钳制的寄存器。
    /// </summary>
    private static SemanticExpression? TryFieldBackedSpill(
        SemanticMethod method,
        (int Local, long Offset) slot,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        SemanticExpression? recovered = null;
        var matched = 0;
        foreach (var block in method.Blocks)
        {
            var stores = new List<(SemanticExpression Recovered, SemanticExpression Value)>();
            var spilled = new List<SemanticExpression>();
            foreach (var statement in block.Statements)
            {
                if (TryInstanceStore(statement, definitions, out var stored, out var location))
                {
                    stores.Add((location, stored));
                }

                foreach (var (found, value) in CollectSpills(statement))
                {
                    if (found == slot)
                    {
                        spilled.Add(value);
                    }
                }
            }

            foreach (var value in spilled)
            {
                if (!TryMatchingInstanceStore(stores, value, definitions, out var location))
                {
                    continue;
                }

                matched++;
                if (recovered is null)
                {
                    recovered = location;
                    continue;
                }

                if (!SameRecoveredLocation(recovered, location))
                {
                    if (location is SemanticExpression.Field && recovered is not SemanticExpression.Field)
                    {
                        recovered = location;
                        continue;
                    }

                    if (recovered is SemanticExpression.Field && location is not SemanticExpression.Field)
                    {
                        continue;
                    }

                    return null;
                }
            }
        }

        if (recovered is SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown",
                Arguments: { Length: >= 1 } arguments
            }
            && arguments[0] is SemanticExpression.Local baseLocal
            && baseLocal.Id == slot.Local)
        {
            var offset = 0L;
            if (arguments.Length < 2
                || TryConstant(arguments[1], out offset) && offset == slot.Offset)
            {
                return null;
            }
        }

        return matched >= 2 ? recovered : null;
    }

    private enum SpillReach : byte
    {
        None,
        Field,
        Other,
        Mixed
    }

    /// <summary>
    /// 歧义槽不能放进 unique：支配块里可能先溅了别的值（max float），
    /// 后面两路才各写一次字段。只在到达定值全是字段配对的 load 上收成字段。
    /// </summary>
    private static StackSlotForwardingResult ForwardFieldBackedLoads(
        SemanticMethod method,
        IReadOnlyDictionary<(int Local, long Offset), SemanticExpression> fieldBacked)
    {
        if (fieldBacked.Count == 0)
        {
            return new StackSlotForwardingResult(method, 0);
        }

        var definitions = SemanticDefinitions.Collect(method);
        var tracked = fieldBacked.Keys.ToHashSet();
        var incoming = AnalyzeReachingSpills(method, tracked, fieldBacked, definitions);
        var rewritten = new Dictionary<int, SemanticBlock>();
        var folded = 0;
        foreach (var block in method.Blocks)
        {
            var reach = CopyReach(incoming[block.Id], tracked);
            var stores = CollectBlockInstanceStores(block, definitions);
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            var changed = false;
            foreach (var statement in block.Statements)
            {
                var next = RewriteFieldLoads(
                    statement,
                    reach,
                    fieldBacked,
                    definitions,
                    ref folded);
                statements.Add(next);
                changed |= !ReferenceEquals(next, statement);
                ApplySpills(statement, reach, tracked, stores, fieldBacked, definitions);
            }

            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(
                    block.Id,
                    statements.ToImmutable(),
                    block.ExceptionSuccessors);
            }
        }

        folded += DropFieldBackedStores(method, rewritten, tracked, fieldBacked, definitions);

        return folded == 0
            ? new StackSlotForwardingResult(method, 0)
            : new StackSlotForwardingResult(
                SemanticReachability.KeepReachable(method, rewritten),
                folded);
    }

    private static int DropFieldBackedStores(
        SemanticMethod method,
        Dictionary<int, SemanticBlock> rewritten,
        HashSet<(int Local, long Offset)> tracked,
        IReadOnlyDictionary<(int Local, long Offset), SemanticExpression> fieldBacked,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        // **读仍在就不删**：`fieldBacked` 只说明"这段槽的值被转发进了**字段读**"，
        // 不保证这段槽的读**都**被替换过。当前语句表里还留着 `load.*(槽)` 时删掉这次写，
        // 产物就会读"没人写过的栈"（实测 `AsteroidBelt::OnDrawGizmos` 的 by-value 实参暂存区：
        // 两对搬运被删、另一对搬运还在读它 ⇒ 产物 4 处 load.compound 读的是被删掉的写）。
        // 判据只看"这段偏移上还有没有没被替换的读"，纯结构性，与脚本/类型名/Unity 版本无关。
        var stillRead = RemainingFrameReads(method, rewritten, definitions);
        var dropped = 0;
        foreach (var block in method.Blocks)
        {
            var source = rewritten.TryGetValue(block.Id, out var updated)
                ? updated
                : block;
            var stores = CollectBlockInstanceStores(source, definitions);
            var kept = ImmutableArray.CreateBuilder<SemanticStatement>(source.Statements.Length);
            var changed = false;
            foreach (var statement in source.Statements)
            {
                var fieldStore = false;
                foreach (var (slot, value) in CollectSpills(statement))
                {
                    if (tracked.Contains(slot)
                        && ClassifySpill(slot, value, stores, fieldBacked, definitions) == SpillReach.Field)
                    {
                        fieldStore = true;
                        break;
                    }
                }

                if (fieldStore)
                {
                    if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_FRAME") == "1")
                    {
                        var text = statement is SemanticStatement.StoreIntrinsic traceStore
                            ? string.Join(",", traceStore.Arguments.Select(SemanticDump.Expression))
                            : statement.GetType().Name;
                        Console.Error.WriteLine(
                            $"[slot-fielddrop] B{block.Id} 仍读={SpillsStillRead(statement, stillRead, definitions)} stmt={text}");
                    }

                    if (!SpillsStillRead(statement, stillRead, definitions))
                    {
                        dropped++;
                        changed = true;
                        continue;
                    }
                }

                kept.Add(statement);
            }

            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(
                    source.Id,
                    kept.ToImmutable(),
                    source.ExceptionSuccessors);
            }
        }

        return dropped;
    }

    /// <summary>
    /// 这次写值不值得为了"后面还有人读"而留着：只有当写进去的值**带得出类型**时才留 ——
    /// 帧恢复（跑在这之后）能按那个类型把这一格建出来，写和读就都变成那颗局部（净收益）。
    /// 类型带不出来的写（`i64:Unknown` 的无类型暂存、寄存器存档）留也建不出槽，
    /// 只是把一条本该消失的原始访存留在产物里（实测 g2 净 +24）。判据只看值自己的类型，
    /// 与脚本、类型名、Unity 版本无关。
    /// 例外：这一格的式子中途失效过（<see cref="SpillStability"/>）——失效之后的读没换成值，读的就是这次写，带不带得出类型都得留。
    /// </summary>
    private static bool IsWorthKeeping(
        SemanticStatement statement,
        IEnumerable<(int Local, long Offset)> stillRead,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        SpillStability? stability)
    {
        foreach (var (slot, value) in CollectSpills(statement))
        {
            if (!PromotableFrameValue(value) && stability?.WentStale(slot) != true)
            {
                continue;
            }

            // 写按语句里原样的基址局部记格，读（ReadsOf）顺着定义把基址解到了上一层：两边都换成解开后的那一套再比。
            // iTween.LookUpdate：`x22 = x23 - 16` 这块缓冲上 UnBoxNullable 写进 `(Vector3?)args["up"]`，读 Value 的 `ldp s0, s1, [x22, #4]`
            // 记成了 (x23, -12)，对不上 (x22, 0) 就当没人读，写被删了，Value.x / .z 读成 0（静默错码）。
            var resolved = ResolvedSlot(slot, definitions);
            foreach (var (local, offset) in stillRead)
            {
                if (local == slot.Local
                    && offset < slot.Offset + 16
                    && slot.Offset < offset + 16
                    || local == resolved.Local
                    && offset < resolved.Offset + 16
                    && resolved.Offset < offset + 16)
                {
                    return true;
                }
            }
        }

        return false;
    }

    /// <summary>写进的那一格按读的口径（<see cref="TryLoadBase"/>：顺着单定义把基址局部解到底）重新记：基址局部 + 位移。</summary>
    private static (int Local, long Offset) ResolvedSlot((int Local, long Offset) slot, IReadOnlyDictionary<int, SemanticExpression> definitions) =>
        TryLoadBase(new SemanticExpression.Local(slot.Local, null, new TypeConstraint.Unknown(EvidenceSet.Empty), EvidenceSet.Empty), definitions, out var local, out var offset)
            ? (local, offset + slot.Offset)
            : slot;

    /// <summary>写进帧槽的值能不能给出一颗帧变量的类型：浮点 / 声明过符号的整数 / 值类型 / 引用 / 枚举。</summary>
    private static bool PromotableFrameValue(SemanticExpression value) =>
        value.Type switch
        {
            TypeConstraint.Float { Width: > 0 } => true,
            TypeConstraint.Integer { Width: > 0, Signedness: Signedness.Signed or Signedness.Unsigned } => true,
            TypeConstraint.Integer { Width: > 0 and <= 32 } => true,
            TypeConstraint.ManagedValue { Type.Name.Length: > 0 } => true,
            TypeConstraint.ManagedReference { Type.Name.Length: > 0 } => true,
            TypeConstraint.Enum { Type.Name.Length: > 0 } => true,
            _ => false
        };

    /// <summary>当前语句表里还没被替换掉的帧读：`(局部, 偏移)`（16 字节粒度）。</summary>
    private static List<(int Local, long Offset)> RemainingFrameReads(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticBlock> rewritten,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var reads = new List<(int Local, long Offset)>();
        foreach (var block in method.Blocks)
        {
            var statements = rewritten.TryGetValue(block.Id, out var updated)
                ? updated.Statements
                : block.Statements;
            foreach (var statement in statements)
            {
                reads.AddRange(ReadsOf(statement, definitions));
            }
        }

        return reads;
    }

    /// <summary>这条语句写的槽里，有哪一格在 <paramref name="stillRead"/> 里还被读着。</summary>
    private static bool SpillsStillRead(
        SemanticStatement statement,
        IEnumerable<(int Local, long Offset)> stillRead,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        foreach (var (slot, _) in CollectSpills(statement))
        {
            foreach (var (local, offset) in stillRead)
            {
                if (local == slot.Local
                    && offset < slot.Offset + 16
                    && slot.Offset < offset + 16)
                {
                    return true;
                }
            }
        }

        return false;
    }

    private static Dictionary<int, Dictionary<(int Local, long Offset), SpillReach>> AnalyzeReachingSpills(
        SemanticMethod method,
        HashSet<(int Local, long Offset)> tracked,
        IReadOnlyDictionary<(int Local, long Offset), SemanticExpression> fieldBacked,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var predecessors = new Dictionary<int, List<int>>();
        foreach (var block in method.Blocks)
        {
            predecessors[block.Id] = [];
        }

        foreach (var block in method.Blocks)
        {
            foreach (var successor in SemanticReachability.Successors(block))
            {
                if (predecessors.TryGetValue(successor, out var list))
                {
                    list.Add(block.Id);
                }
            }
        }

        var incoming = method.Blocks.ToDictionary(
            block => block.Id,
            _ => tracked.ToDictionary(slot => slot, _ => SpillReach.None));
        var outgoing = method.Blocks.ToDictionary(
            block => block.Id,
            _ => tracked.ToDictionary(slot => slot, _ => SpillReach.None));

        var changed = true;
        var guard = 0;
        while (changed && guard++ < method.Blocks.Count * 4)
        {
            changed = false;
            foreach (var block in method.Blocks)
            {
                var joined = JoinPreds(predecessors[block.Id], outgoing, tracked);
                if (!SameReach(joined, incoming[block.Id], tracked))
                {
                    incoming[block.Id] = joined;
                    changed = true;
                }

                var next = CopyReach(joined, tracked);
                var stores = CollectBlockInstanceStores(block, definitions);
                foreach (var statement in block.Statements)
                {
                    ApplySpills(statement, next, tracked, stores, fieldBacked, definitions);
                }

                if (!SameReach(next, outgoing[block.Id], tracked))
                {
                    outgoing[block.Id] = next;
                    changed = true;
                }
            }
        }

        return incoming;
    }

    private static Dictionary<(int Local, long Offset), SpillReach> JoinPreds(
        List<int> preds,
        Dictionary<int, Dictionary<(int Local, long Offset), SpillReach>> outgoing,
        HashSet<(int Local, long Offset)> tracked)
    {
        if (preds.Count == 0)
        {
            return tracked.ToDictionary(slot => slot, _ => SpillReach.None);
        }

        var joined = CopyReach(
            outgoing.GetValueOrDefault(preds[0])
                ?? tracked.ToDictionary(slot => slot, _ => SpillReach.None),
            tracked);
        for (var index = 1; index < preds.Count; index++)
        {
            if (!outgoing.TryGetValue(preds[index], out var reach))
            {
                continue;
            }

            foreach (var slot in tracked)
            {
                joined[slot] = JoinReach(
                    joined[slot],
                    reach.GetValueOrDefault(slot, SpillReach.None));
            }
        }

        return joined;
    }

    private static SpillReach JoinReach(SpillReach left, SpillReach right) =>
        left == right ? left : SpillReach.Mixed;

    private static bool SameReach(
        Dictionary<(int Local, long Offset), SpillReach> left,
        Dictionary<(int Local, long Offset), SpillReach> right,
        HashSet<(int Local, long Offset)> tracked)
    {
        foreach (var slot in tracked)
        {
            if (left.GetValueOrDefault(slot) != right.GetValueOrDefault(slot))
            {
                return false;
            }
        }

        return true;
    }

    private static Dictionary<(int Local, long Offset), SpillReach> CopyReach(
        Dictionary<(int Local, long Offset), SpillReach> source,
        HashSet<(int Local, long Offset)> tracked) =>
        tracked.ToDictionary(
            slot => slot,
            slot => source.GetValueOrDefault(slot, SpillReach.None));

    private static List<(SemanticExpression Recovered, SemanticExpression Value)> CollectBlockInstanceStores(
        SemanticBlock block,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var stores = new List<(SemanticExpression Recovered, SemanticExpression Value)>();
        foreach (var statement in block.Statements)
        {
            if (TryInstanceStore(statement, definitions, out var stored, out var location))
            {
                stores.Add((location, stored));
            }
        }

        return stores;
    }

    private static void ApplySpills(
        SemanticStatement statement,
        Dictionary<(int Local, long Offset), SpillReach> reach,
        HashSet<(int Local, long Offset)> tracked,
        List<(SemanticExpression Recovered, SemanticExpression Value)> stores,
        IReadOnlyDictionary<(int Local, long Offset), SemanticExpression> fieldBacked,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        foreach (var (slot, value) in CollectSpills(statement))
        {
            if (!tracked.Contains(slot))
            {
                continue;
            }

            reach[slot] = ClassifySpill(slot, value, stores, fieldBacked, definitions);
        }
    }

    private static SpillReach ClassifySpill(
        (int Local, long Offset) slot,
        SemanticExpression value,
        List<(SemanticExpression Recovered, SemanticExpression Value)> stores,
        IReadOnlyDictionary<(int Local, long Offset), SemanticExpression> fieldBacked,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (!fieldBacked.TryGetValue(slot, out var field)
            || !TryMatchingInstanceStore(stores, value, definitions, out var location)
            || !SameRecoveredLocation(location, field))
        {
            return SpillReach.Other;
        }

        return SpillReach.Field;
    }

    private static SemanticStatement RewriteFieldLoads(
        SemanticStatement statement,
        Dictionary<(int Local, long Offset), SpillReach> reach,
        IReadOnlyDictionary<(int Local, long Offset), SemanticExpression> fieldBacked,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        ref int folded) =>
        statement switch
        {
            SemanticStatement.Assign assign => assign with
            {
                Value = RewriteFieldLoads(
                    assign.Value,
                    reach,
                    fieldBacked,
                    definitions,
                    ref folded)
            },
            SemanticStatement.Expression expression => expression with
            {
                Value = RewriteFieldLoads(
                    expression.Value,
                    reach,
                    fieldBacked,
                    definitions,
                    ref folded)
            },
            SemanticStatement.Return { Value: { } value } returned =>
                returned with
                {
                    Value = RewriteFieldLoads(
                        value,
                        reach,
                        fieldBacked,
                        definitions,
                        ref folded)
                },
            SemanticStatement.Throw thrown => thrown with
            {
                Value = RewriteFieldLoads(
                    thrown.Value,
                    reach,
                    fieldBacked,
                    definitions,
                    ref folded)
            },
            SemanticStatement.ConditionalBranch branch => branch with
            {
                Condition = RewriteFieldLoads(
                    branch.Condition,
                    reach,
                    fieldBacked,
                    definitions,
                    ref folded)
            },
            SemanticStatement.StoreIntrinsic store => store with
            {
                Arguments = RewriteFieldLoadArguments(
                    store.Arguments,
                    reach,
                    fieldBacked,
                    definitions,
                    address: true,
                    ref folded,
                    StoreBaseIndex(store.Arguments))
            },
            _ => statement
        };

    private static ImmutableArray<SemanticExpression> RewriteFieldLoadArguments(
        ImmutableArray<SemanticExpression> arguments,
        Dictionary<(int Local, long Offset), SpillReach> reach,
        IReadOnlyDictionary<(int Local, long Offset), SemanticExpression> fieldBacked,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        bool address,
        ref int folded,
        int addressIndex = 1)
    {
        if (arguments.IsDefaultOrEmpty)
        {
            return arguments;
        }

        var builder = arguments.ToBuilder();
        for (var index = 0; index < builder.Count; index++)
        {
            if (address && index == addressIndex)
            {
                continue;
            }

            builder[index] = RewriteFieldLoads(
                builder[index],
                reach,
                fieldBacked,
                definitions,
                ref folded);
        }

        return builder.ToImmutable();
    }

    private static SemanticExpression RewriteFieldLoads(
        SemanticExpression expression,
        Dictionary<(int Local, long Offset), SpillReach> reach,
        IReadOnlyDictionary<(int Local, long Offset), SemanticExpression> fieldBacked,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        ref int folded)
    {
        if (TryLoadLocation(expression, definitions, out var local, out var offset)
            && fieldBacked.TryGetValue((local, offset), out var field)
            && reach.GetValueOrDefault((local, offset)) == SpillReach.Field)
        {
            folded++;
            return field;
        }

        return expression switch
        {
            SemanticExpression.Call call => call with
            {
                Receiver = call.Receiver is { } receiver
                    ? RewriteFieldLoads(receiver, reach, fieldBacked, definitions, ref folded)
                    : null,
                Arguments = RewriteFieldLoadArguments(
                    call.Arguments,
                    reach,
                    fieldBacked,
                    definitions,
                    address: false,
                    ref folded)
            },
            SemanticExpression.Field fieldExpr => fieldExpr with
            {
                Receiver = fieldExpr.Receiver is { } receiver
                    ? RewriteFieldLoads(receiver, reach, fieldBacked, definitions, ref folded)
                    : null
            },
            SemanticExpression.Binary binary => binary with
            {
                Left = RewriteFieldLoads(binary.Left, reach, fieldBacked, definitions, ref folded),
                Right = RewriteFieldLoads(binary.Right, reach, fieldBacked, definitions, ref folded)
            },
            SemanticExpression.Unary unary => unary with
            {
                Operand = RewriteFieldLoads(unary.Operand, reach, fieldBacked, definitions, ref folded)
            },
            SemanticExpression.NewObject created => created with
            {
                Arguments = RewriteFieldLoadArguments(
                    created.Arguments,
                    reach,
                    fieldBacked,
                    definitions,
                    address: false,
                    ref folded)
            },
            SemanticExpression.RuntimeIntrinsic intrinsic => intrinsic with
            {
                Arguments = RewriteFieldLoadArguments(
                    intrinsic.Arguments,
                    reach,
                    fieldBacked,
                    definitions,
                    address: IsLoad(intrinsic.Name) || IsPointerArithmetic(intrinsic.Name),
                    ref folded)
            },
            SemanticExpression.ArrayElement element => element with
            {
                Array = RewriteFieldLoads(element.Array, reach, fieldBacked, definitions, ref folded),
                Index = RewriteFieldLoads(element.Index, reach, fieldBacked, definitions, ref folded),
                Second = element.Second is { } trailing ? RewriteFieldLoads(trailing, reach, fieldBacked, definitions, ref folded) : null
            },
            _ => expression
        };
    }

    private static bool TryInstanceStore(
        SemanticStatement statement,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression value,
        out SemanticExpression recovered)
    {
        value = null!;
        recovered = null!;
        if (statement is SemanticStatement.Assign
            {
                Target: SemanticExpression.Field field
            } assign)
        {
            value = assign.Value;
            recovered = field;
            return true;
        }

        if (statement is not SemanticStatement.StoreIntrinsic store
            || store.Arguments.Length < 2
            || store.Name is not "store.unknown")
        {
            return false;
        }

        value = store.Arguments[0];
        var address = store.Arguments[1];
        if (address is SemanticExpression.Local frame
            && IsFrameAllocation(frame, definitions))
        {
            return false;
        }

        recovered = store.Arguments.Length >= 3
            ? new SemanticExpression.RuntimeIntrinsic(
                "load.unknown",
                [address, store.Arguments[2]],
                value.Type,
                store.Evidence) { AccessWidth = store.AccessWidth }
            : new SemanticExpression.RuntimeIntrinsic(
                "load.unknown",
                [address],
                value.Type,
                store.Evidence) { AccessWidth = store.AccessWidth };
        return true;
    }

    private static bool TryMatchingInstanceStore(
        List<(SemanticExpression Recovered, SemanticExpression Value)> stores,
        SemanticExpression spilled,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression recovered)
    {
        recovered = null!;
        foreach (var (location, stored) in stores)
        {
            if (SameOrDefined(spilled, stored, definitions))
            {
                recovered = location;
                return true;
            }
        }

        return false;
    }

    private static bool SameRecoveredLocation(SemanticExpression left, SemanticExpression right) =>
        left is SemanticExpression.Field leftField
            && right is SemanticExpression.Field rightField
            && SameField(leftField, rightField)
        || left is SemanticExpression.RuntimeIntrinsic leftLoad
            && right is SemanticExpression.RuntimeIntrinsic rightLoad
            && leftLoad.Name == "load.unknown"
            && rightLoad.Name == "load.unknown"
            && leftLoad.Arguments.Length == rightLoad.Arguments.Length
            && SameAddress(leftLoad.Arguments[0], rightLoad.Arguments[0])
            && (leftLoad.Arguments.Length < 2
                || leftLoad.Arguments[1].Equals(rightLoad.Arguments[1]));

    private static bool SameAddress(SemanticExpression left, SemanticExpression right) =>
        SameSpillValue(left, right)
        || left is SemanticExpression.Parameter leftParam
            && right is SemanticExpression.Parameter rightParam
            && leftParam.Index == rightParam.Index;

    private static bool SameOrDefined(
        SemanticExpression left,
        SemanticExpression right,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (SameSpillValue(left, right)
            || left.Equals(right)
            || SemanticDefinitions.StructurallyEqual(left, right))
        {
            return true;
        }

        var a = SemanticDefinitions.Deref(left, definitions);
        var b = SemanticDefinitions.Deref(right, definitions);
        return SameSpillValue(a, b)
            || a.Equals(b)
            || SemanticDefinitions.StructurallyEqual(a, b);
    }

    private static bool SameField(SemanticExpression.Field left, SemanticExpression.Field right) =>
        string.Equals(left.Key.Name, right.Key.Name, StringComparison.Ordinal)
        && left.IsStatic == right.IsStatic
        && Equals(left.Key.DeclaringType, right.Key.DeclaringType)
        && (left.Receiver is null && right.Receiver is null
            || left.Receiver is SemanticExpression.Parameter leftThis
                && right.Receiver is SemanticExpression.Parameter rightThis
                && leftThis.Index == rightThis.Index
            || left.Receiver is SemanticExpression.Local leftLocal
                && right.Receiver is SemanticExpression.Local rightLocal
                && leftLocal.Id == rightLocal.Id);

    private static bool SpillConsumed(
        SemanticStatement statement,
        HashSet<(int Local, long Offset)> consumed)
    {
        var spills = CollectSpills(statement);
        if (spills.Count == 0 || spills.Any(spill => IsZeroOrPlaceholder(spill.Value)))
        {
            return false;
        }

        return spills.Any(spill => consumed.Contains(spill.Slot));
    }

    /// <summary>
    /// 一次栈写对应的槽。HFA / 值类型整槽有几种降层形状：
    /// <c>store.compound(v, leftover, sp, off)</c> —— leftover 是占位时这一槽就是 v；
    /// leftover 和 v 同类（两路 float、两颗四元数）时是 <c>stp</c> 成对写，两槽都记；
    /// leftover 是别的活寄存器（四元数旁边的 Transform）时只记 v；
    /// <c>store.compound(v, sp, off)</c> —— 16 字节 q 寄存器一次写完，没有 leftover。
    /// </summary>
    private static List<((int Local, long Offset) Slot, SemanticExpression Value)> CollectSpills(
        SemanticStatement statement)
    {
        var spills = new List<((int Local, long Offset) Slot, SemanticExpression Value)>();
        if (statement is SemanticStatement.StoreIntrinsic
            {
                Name: "store.unknown",
                Arguments: { Length: 2 or 3 } arguments
            })
        {
            var unknownOffset = 0L;
            if (arguments.Length == 3 && !TryConstant(arguments[2], out unknownOffset))
            {
                return spills;
            }

            if (arguments[1] is not SemanticExpression.Local unknownLocal)
            {
                return spills;
            }

            spills.Add((
                (unknownLocal.Id, unknownOffset),
                statement is SemanticStatement.StoreIntrinsic { AccessWidth: 4 } ? FourByteLane(arguments[0]) : arguments[0]));
            return spills;
        }

        if (statement is not SemanticStatement.StoreIntrinsic
            {
                Name: "store.compound",
                Arguments: { Length: 2 or 3 or 4 } compound
            })
        {
            return spills;
        }

        SemanticExpression.Local? local = null;
        SemanticExpression? leftover = null;
        var offset = 0L;
        if (compound.Length == 4
            && compound[2] is SemanticExpression.Local four
            && TryConstant(compound[3], out offset))
        {
            local = four;
            leftover = compound[1];
        }
        else if (compound.Length == 3
            && compound[1] is SemanticExpression.Local three
            && TryConstant(compound[2], out offset))
        {
            local = three;
        }
        else if (compound.Length == 2 && compound[1] is SemanticExpression.Local two)
        {
            local = two;
        }
        else if (compound.Length == 3
            && compound[2] is SemanticExpression.Local leftoverBase)
        {
            local = leftoverBase;
            leftover = compound[1];
        }

        if (local is null
            || local.Type is TypeConstraint.ManagedValue or TypeConstraint.ManagedReference)
        {
            return spills;
        }

        if (IsZeroOrPlaceholder(compound[0]))
        {
            if (leftover is not null && !IsZeroOrPlaceholder(leftover))
            {
                // 第一路是占位时，活着的第二路在相邻那一槽：
                // stp q1, q0 的 q 寄存器相隔 16（帧上 splat 的 float / Vector2）；
                // stp s1, s0 的第二路是 +4（v0 里整颗 Vector3 的 .x）。
                // 不能把第二路记到 off 本身，否则 ldr q, [sp, #off+16] 对不上。
                if (TryPlaceholderPairStride(compound[0], leftover, out var swappedStride))
                {
                    spills.Add(((local.Id, offset), compound[0]));
                    spills.Add((
                        (local.Id, offset + swappedStride),
                        swappedStride == 4 && IsInteriorAggregate(leftover)
                            ? ExtractFloatLane(leftover, 0)
                            : leftover));
                }
                // 第二路还没定型（调用刚返回，`stp s1, s0` 里 v0 那颗的类型要等调用名解出来）：指令自己的宽度说了第二路在哪。
                // 记到 off 本身的话，off 上那个 s1 的读就成了 v0 的第 0 条 lane（BulletNormalAction.AddBullet 的 `attackPoint.x + d.y`，错码）。
                else if (TryInstructionPairStride(statement, out var instructionStride))
                {
                    spills.Add(((local.Id, offset), compound[0]));
                    spills.Add(((local.Id, offset + instructionStride), instructionStride == 4 ? FourByteLane(leftover) : leftover));
                }
                else
                {
                    spills.Add(((local.Id, offset), leftover));
                }
            }
            else
            {
                // 两路都是 0，或只有一路。不记的话这次清零永远删不掉。
                spills.Add(((local.Id, offset), compound[0]));
                if (leftover is not null && TryPairStride(compound[0], leftover, out var zeroStride))
                {
                    spills.Add(((local.Id, offset + zeroStride), leftover));
                }
            }

            return spills;
        }

        if (leftover is null || IsZeroOrPlaceholder(leftover))
        {
            var firstValue = TryInstructionPairStride(statement, out var singleStride) && singleStride == 4
                ? FourByteLane(compound[0])
                : compound[0];
            spills.Add(((local.Id, offset), firstValue));
            // stp q0, q1：q0 是刚返回的 HFA，q1 在 SSA 里是未绑定 live-in。
            // AAPCS64 把第 i 个 float 分量放在 si（2020–6000 都这样），
            // [off+16] 的 lane 0 是 .y / .z，会盖住这个位移上更早的写。
            if (leftover is not null && TryHfaRegisterTail(compound[0], leftover, out var component))
            {
                spills.Add(((local.Id, offset + 16), component));
            }

            return spills;
        }

        // 指令给出的寄存器宽度优先于值类型推出来的步长。stp q 的两路
        // 在语义里可以是 f32 + f64，第二路仍在 +16，不是 +4。
        if (!TryInstructionPairStride(statement, out var stride)
            && !TryPairStride(compound[0], leftover, out stride))
        {
            // leftover 是旁边那颗活寄存器（四元数边上的 Transform）时，这一槽仍是 v。
            spills.Add(((local.Id, offset), compound[0]));
            return spills;
        }

        spills.Add(((local.Id, offset), stride == 4 ? FourByteLane(compound[0]) : compound[0]));
        spills.Add(((local.Id, offset + stride), stride == 4 ? FourByteLane(leftover) : leftover));
        return spills;
    }

    /// <summary>
    /// 一条 4 字节的写（<c>str s</c>、<c>stp s, s</c>、<c>str w</c>、<c>stp w, w</c> 的一路）写进槽里的值：
    /// 寄存器里是一颗打包的浮点值（调用刚返回的 HFA、d / q 上的向量）时，写进去的只是它的第 0 条 float lane；
    /// 寄存器里是宽于 32 位的整数（如 64 位寄存器字 <c>load.register_lane</c> 或零扩展后的 64 位值）时，
    /// ARM64 32 位存储指令只写入低 4 字节，必须保留 32 位截断语义，避免后续 4 字节读丢失截断而阻断字段解析或扭曲有符号比较。
    /// 占位（还没认领的 HFA 分量）本身就是一条 lane，不动。
    /// </summary>
    private static SemanticExpression FourByteLane(SemanticExpression value)
    {
        if (IsInteriorAggregate(value) && !IsZeroOrPlaceholder(value))
        {
            return ExtractFloatLane(value, 0);
        }

        if (value is not SemanticExpression.Constant
            && !IsZeroOrPlaceholder(value)
            && value.Type is TypeConstraint.Integer { Width: > 32 })
        {
            return new SemanticExpression.Unary(
                "truncate",
                value,
                new TypeConstraint.Integer(32, Signedness.Unknown, value.Evidence),
                value.Evidence);
        }

        return value;
    }

    /// <summary><c>stp</c> 的第二条寄存器在 <c>off + 寄存器字节数</c>。见 <c>abi.pair-stride</c>。</summary>
    private static bool TryInstructionPairStride(SemanticStatement statement, out long stride)
    {
        stride = 0;
        foreach (var item in statement.Evidence.Items)
        {
            if (item.RuleId == "abi.pair-stride"
                && long.TryParse(item.Note, out stride)
                && stride is 4 or 8 or 16)
            {
                return true;
            }
        }

        return false;
    }

    private SemanticStatement Rewrite(
        SemanticStatement statement,
        IReadOnlyDictionary<(int Local, long Offset), SemanticExpression> slots,
        IReadOnlyDictionary<(int Local, long Offset), SemanticExpression> unique,
        HashSet<(int Local, long Offset)> consumedUnique,
        HashSet<(int Local, long Offset)> usedSameBlock,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, ImmutableArray<SemanticExpression>> assignments,
        ref int folded) =>
        statement switch
        {
            SemanticStatement.Assign assign
                when RememberSpannedLanes(assign, slots, unique, consumedUnique, usedSameBlock, definitions) =>
                    assign.Target is SemanticExpression.Local own && FirstRegisterLane(own, own) is { } ownLane
                        ? Counted(assign with { Value = ownLane }, ref folded)
                        : assign,
            SemanticStatement.Assign { Target: SemanticExpression.Local register, Value: SemanticExpression.Local token } assign
                when FirstRegisterLane(register, token) is { } lane => Counted(assign with { Value = lane }, ref folded),
            SemanticStatement.Assign assign => assign with
            {
                Value = Rewrite(
                    assign.Value,
                    slots,
                    unique,
                    consumedUnique,
                    usedSameBlock,
                    definitions,
                    assignments,
                    address: false,
                    ref folded)
            },
            SemanticStatement.Expression expression => expression with
            {
                Value = Rewrite(
                    expression.Value,
                    slots,
                    unique,
                    consumedUnique,
                    usedSameBlock,
                    definitions,
                    assignments,
                    address: false,
                    ref folded)
            },
            SemanticStatement.Return { Value: { } value } returned =>
                returned with
                {
                    Value = Rewrite(
                        value,
                        slots,
                        unique,
                        consumedUnique,
                        usedSameBlock,
                        definitions,
                        assignments,
                        address: false,
                        ref folded)
                },
            SemanticStatement.Throw thrown =>
                thrown with
                {
                    Value = Rewrite(
                        thrown.Value,
                        slots,
                        unique,
                        consumedUnique,
                        usedSameBlock,
                        definitions,
                        assignments,
                        address: false,
                        ref folded)
                },
            SemanticStatement.ConditionalBranch branch => branch with
            {
                Condition = Rewrite(
                    branch.Condition,
                    slots,
                    unique,
                    consumedUnique,
                    usedSameBlock,
                    definitions,
                    assignments,
                    address: false,
                    ref folded)
            },
            SemanticStatement.StoreIntrinsic store => store with
            {
                Arguments = RewriteStore(
                    store.Arguments,
                    slots,
                    unique,
                    consumedUnique,
                    usedSameBlock,
                    definitions,
                    assignments,
                    ref folded)
            },
            _ => statement
        };

    private ImmutableArray<SemanticExpression> RewriteStore(
        ImmutableArray<SemanticExpression> arguments,
        IReadOnlyDictionary<(int Local, long Offset), SemanticExpression> slots,
        IReadOnlyDictionary<(int Local, long Offset), SemanticExpression> unique,
        HashSet<(int Local, long Offset)> consumedUnique,
        HashSet<(int Local, long Offset)> usedSameBlock,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, ImmutableArray<SemanticExpression>> assignments,
        ref int folded)
    {
        if (arguments.IsDefaultOrEmpty)
        {
            return arguments;
        }

        var builder = arguments.ToBuilder();
        var basis = StoreBaseIndex(arguments);
        for (var index = 0; index < builder.Count; index++)
        {
            // 值在前，地址随后；地址位不能换成原值，否则下一次栈写会写到对象上。
            builder[index] = Rewrite(
                builder[index],
                slots,
                unique,
                consumedUnique,
                usedSameBlock,
                definitions,
                assignments,
                address: index == basis,
                ref folded);
        }

        return builder.ToImmutable();
    }

    /// <summary>溢出语句的值里嵌着的读帧换成槽里的值；整路是局部的留着（见调用处），基址同 <see cref="RewriteStore"/>。</summary>
    private ImmutableArray<SemanticExpression> RewriteSpilledReads(
        ImmutableArray<SemanticExpression> arguments,
        IReadOnlyDictionary<(int Local, long Offset), SemanticExpression> slots,
        IReadOnlyDictionary<(int Local, long Offset), SemanticExpression> unique,
        HashSet<(int Local, long Offset)> consumedUnique,
        HashSet<(int Local, long Offset)> usedSameBlock,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, ImmutableArray<SemanticExpression>> assignments,
        ref int folded)
    {
        if (arguments.IsDefaultOrEmpty)
        {
            return arguments;
        }

        var builder = arguments.ToBuilder();
        var basis = StoreBaseIndex(arguments);
        for (var index = 0; index < builder.Count; index++)
        {
            if (index < basis && builder[index] is SemanticExpression.Local)
            {
                continue;
            }

            builder[index] = Rewrite(
                builder[index],
                slots,
                unique,
                consumedUnique,
                usedSameBlock,
                definitions,
                assignments,
                address: index == basis,
                ref folded);
        }

        return builder.ToImmutable();
    }

    /// <summary>
    /// store 的写基址在实参里的位置，与 <see cref="CollectSpills"/> 认的形状一致：值在前，基址随后，末位是常量时那是位移。
    /// 成对写 <c>store.compound(v, leftover, 基址, 位移)</c> 的基址在 2——当成值换掉，就把槽里的东西写成了基址。
    /// </summary>
    private static int StoreBaseIndex(ImmutableArray<SemanticExpression> arguments) =>
        arguments.Length - (arguments.Length >= 3 && TryConstant(arguments[^1], out _) ? 2 : 1);

    private ImmutableArray<SemanticExpression> Rewrite(
        ImmutableArray<SemanticExpression> expressions,
        IReadOnlyDictionary<(int Local, long Offset), SemanticExpression> slots,
        IReadOnlyDictionary<(int Local, long Offset), SemanticExpression> unique,
        HashSet<(int Local, long Offset)> consumedUnique,
        HashSet<(int Local, long Offset)> usedSameBlock,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, ImmutableArray<SemanticExpression>> assignments,
        bool address,
        ref int folded)
    {
        if (expressions.IsDefaultOrEmpty)
        {
            return expressions;
        }

        var builder = expressions.ToBuilder();
        for (var index = 0; index < builder.Count; index++)
        {
            builder[index] = Rewrite(
                builder[index],
                slots,
                unique,
                consumedUnique,
                usedSameBlock,
                definitions,
                assignments,
                address,
                ref folded);
        }

        return builder.ToImmutable();
    }

    private SemanticExpression Rewrite(
        SemanticExpression expression,
        IReadOnlyDictionary<(int Local, long Offset), SemanticExpression> slots,
        IReadOnlyDictionary<(int Local, long Offset), SemanticExpression> unique,
        HashSet<(int Local, long Offset)> consumedUnique,
        HashSet<(int Local, long Offset)> usedSameBlock,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, ImmutableArray<SemanticExpression>> assignments,
        bool address,
        ref int folded)
    {
        if (TryReload(
                expression,
                slots,
                unique,
                consumedUnique,
                usedSameBlock,
                definitions,
                assignments) is { } reloaded)
        {
            folded++;
            return reloaded;
        }

        // 栈指针是帧基址，不是哪一格里的值：`[sp]` 上溅出过东西，地址算式 `sp + 16` 里的 sp 也不能换成它
        // （CharacterAbilityManager 协程里帧上结构体的地址成了 `x12 + 16`）。
        if (!address
            && expression is SemanticExpression.Local { PreferredName: not ("sp" or "wsp" or "fp" or "x29") } local
            && !KeepsAddress(expression, definitions)
            && !IsLowPieceOfPiecewiseLocal(local, slots, unique)
            && TryTakeSlot((local.Id, 0), slots, unique, consumedUnique, usedSameBlock, out var spilled))
        {
            folded++;
            return spilled;
        }

        return expression switch
        {
            SemanticExpression.Call call => call with
            {
                Receiver = call.Receiver is { } nested
                    ? TryForwardSlotAddress(nested, call, slots, unique, consumedUnique, usedSameBlock, ref folded)
                        ?? Rewrite(
                            nested,
                            slots,
                            unique,
                            consumedUnique,
                            usedSameBlock,
                            definitions,
                            assignments,
                            address: false,
                            ref folded)
                    : null,
                Arguments = RewriteCallArguments(
                    call,
                    slots,
                    unique,
                    consumedUnique,
                    usedSameBlock,
                    definitions,
                    assignments,
                    ref folded)
            },
            SemanticExpression.Field field => field with
            {
                Receiver = field.Receiver is { } receiver
                    ? Rewrite(
                        receiver,
                        slots,
                        unique,
                        consumedUnique,
                        usedSameBlock,
                        definitions,
                        assignments,
                        address: false,
                        ref folded)
                    : null
            },
            SemanticExpression.Binary binary
                when IsAddressOffset(binary, slots) => binary,
            SemanticExpression.Binary binary => binary with
            {
                Left = Rewrite(
                    binary.Left,
                    slots,
                    unique,
                    consumedUnique,
                    usedSameBlock,
                    definitions,
                    assignments,
                    address: false,
                    ref folded),
                Right = Rewrite(
                    binary.Right,
                    slots,
                    unique,
                    consumedUnique,
                    usedSameBlock,
                    definitions,
                    assignments,
                    address: false,
                    ref folded)
            },
            SemanticExpression.Unary unary =>
                unary with
                {
                    Operand = Rewrite(
                        unary.Operand,
                        slots,
                        unique,
                        consumedUnique,
                        usedSameBlock,
                        definitions,
                        assignments,
                        address: false,
                        ref folded)
                },
            SemanticExpression.NewObject created =>
                created with
                {
                    Arguments = Rewrite(
                        created.Arguments,
                        slots,
                        unique,
                        consumedUnique,
                        usedSameBlock,
                        definitions,
                        assignments,
                        address: false,
                        ref folded)
                },
            // 写屏障 `write_barrier(槽地址, 值)` 的头一位是刚写过的那一格的地址（`str x19, [x22]; bl barrier(x22, x19)`），
            // 不是格里的值：换成值的话屏障登记的就成了另一个对象，按地址认「这是对哪一格的屏障」的趟也对不上了。
            SemanticExpression.RuntimeIntrinsic { Operation: RuntimeOperation.WriteBarrier, Arguments: [var barrierSlot, .. var barrierRest] } intrinsic =>
                intrinsic with
                {
                    Arguments =
                    [
                        Rewrite(barrierSlot, slots, unique, consumedUnique, usedSameBlock, definitions, assignments, address: true, ref folded),
                        .. Rewrite([.. barrierRest], slots, unique, consumedUnique, usedSameBlock, definitions, assignments, address: false, ref folded)
                    ]
                },
            SemanticExpression.RuntimeIntrinsic intrinsic =>
                intrinsic with
                {
                    Arguments = Rewrite(
                        intrinsic.Arguments,
                        slots,
                        unique,
                        consumedUnique,
                        usedSameBlock,
                        definitions,
                        assignments,
                        address: IsLoad(intrinsic.Name) || IsPointerArithmetic(intrinsic.Name),
                        ref folded)
                },
            SemanticExpression.ArrayElement element => element with
            {
                Array = Rewrite(
                    element.Array,
                    slots,
                    unique,
                    consumedUnique,
                    usedSameBlock,
                    definitions,
                    assignments,
                    address: false,
                    ref folded),
                Index = Rewrite(
                    element.Index,
                    slots,
                    unique,
                    consumedUnique,
                    usedSameBlock,
                    definitions,
                    assignments,
                    address: false,
                    ref folded),
                Second = element.Second is { } trailing
                    ? Rewrite(trailing, slots, unique, consumedUnique, usedSameBlock, definitions, assignments, address: false, ref folded)
                    : null
            },
            SemanticExpression.Lambda lambda => lambda with
            {
                Body = RewriteLambda(
                    lambda.Body,
                    slots,
                    unique,
                    consumedUnique,
                    usedSameBlock,
                    definitions,
                    assignments,
                    ref folded)
            },
            _ => expression
        };
    }

    private ImmutableArray<SemanticStatement> RewriteLambda(
        ImmutableArray<SemanticStatement> body,
        IReadOnlyDictionary<(int Local, long Offset), SemanticExpression> slots,
        IReadOnlyDictionary<(int Local, long Offset), SemanticExpression> unique,
        HashSet<(int Local, long Offset)> consumedUnique,
        HashSet<(int Local, long Offset)> usedSameBlock,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, ImmutableArray<SemanticExpression>> assignments,
        ref int folded)
    {
        if (body.IsDefaultOrEmpty)
        {
            return body;
        }

        var builder = body.ToBuilder();
        for (var index = 0; index < builder.Count; index++)
        {
            builder[index] = Rewrite(
                builder[index],
                slots,
                unique,
                consumedUnique,
                usedSameBlock,
                definitions,
                assignments,
                ref folded);
        }

        return builder.ToImmutable();
    }

    /// <summary>
    /// 值类型实例方法的 this 是栈槽地址（<c>(sp+8).ToString(format)</c>）。
    /// C# 源码写的是那个值本身，把地址换成打进去的原值。
    /// 同一块里的 spill 优先；跨基本块时，整方法只有一次写入的槽也可以用。
    /// 槽里得是 this 指向的整颗值（<see cref="IsWholeReceiverValue"/>）。
    /// </summary>
    private SemanticExpression? TryForwardSlotAddress(
        SemanticExpression expression,
        SemanticExpression.Call call,
        IReadOnlyDictionary<(int Local, long Offset), SemanticExpression> slots,
        IReadOnlyDictionary<(int Local, long Offset), SemanticExpression> unique,
        HashSet<(int Local, long Offset)> consumedUnique,
        HashSet<(int Local, long Offset)> usedSameBlock,
        ref int folded)
    {
        if ((TrySlotAddress(expression, slots, out var slot) && PeekSlot(slot, slots, unique, out var peeked)
                || TrySlotAddress(expression, unique, out slot) && PeekSlot(slot, slots, unique, out peeked))
            && IsWholeReceiverValue(peeked, call)
            && !HasRawReadsInside(slot, peeked)
            && TryTakeSlot(slot, slots, unique, consumedUnique, usedSameBlock, out var value))
        {
            folded++;
            return value;
        }

        return null;
    }

    private static Dictionary<int, HashSet<long>> FrameReads(SemanticMethod method)
    {
        var reads = new Dictionary<int, HashSet<long>>();
        foreach (var node in method.Blocks.SelectMany(block => block.Statements).SelectMany(SemanticExpressionWalk.All))
        {
            if (node is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound", Arguments: [SemanticExpression.Local root, .. var rest] }
                && (rest.Length == 0 || rest.Length == 1 && TryConstant(rest[0], out _)))
            {
                if (!reads.TryGetValue(root.Id, out var offsets))
                {
                    reads[root.Id] = offsets = [];
                }

                offsets.Add(rest.Length == 1 && TryConstant(rest[0], out var offset) ? offset : 0);
            }
        }

        return reads;
    }

    /// <summary>
    /// 槽里还有按帧地址的字段读（foreach 的循环格：<c>en.MoveNext()</c> 按地址调，<c>Current</c> 内联成 <c>ldr x0, [sp, #0x40]</c>）：this 换成原值之后，
    /// 这些读没有人接，留成 <c>load(sp, 64)</c>，MoveNext 改的也成了原值。留给帧变量恢复把整格认成一个局部。
    /// </summary>
    private bool HasRawReadsInside((int Local, long Offset) slot, SemanticExpression value) =>
        value.Type is TypeConstraint.ManagedValue { Type: var type }
        && t_lookup?.UnboxedInstanceSize(type) is { } size
        && t_frameReads?.TryGetValue(slot.Local, out var reads) == true
        && reads.Any(offset => offset >= slot.Offset && offset < slot.Offset + size);

    /// <summary>
    /// 槽里那颗值就是 this 指向的整颗值：同一个值类型；或者方法属于基元（<c>Double.ToString</c>）、值是标量。
    /// 只装了起头一段的槽不算：trench 一族 <c>hit.collider</c>（RaycastHit2D 36 字节，`ldp q0, q1` + `ldr w8` 拷进帧，槽里记的是 q0），
    /// 以前把 this 换成了 q0，随后解成首字段，写成 <c>centroid.collider</c>（<b>错码</b>，Vector2 上没有 collider）。
    /// 类型说不清的不换，留给帧变量恢复按槽认。
    /// </summary>
    /// <remarks>
    /// 标量只当基元自己的 this（ECMA-335 的基元集合、宽度相同）：以前按「命名空间是 System」认，<c>Nullable&lt;Vector4&gt;</c> 也在 System 里，
    /// 帧上那份拷贝首字节读出来的 hasValue 被当成整颗接收者（Mirror WriteVector4Nullable 写成 <c>value.HasValue.Value</c>，<b>错码</b>）。
    /// 枚举值只当它自己的类型、或 Enum / ValueType / Object 上的方法的 this。
    /// </remarks>
    private bool IsWholeReceiverValue(SemanticExpression value, SemanticExpression.Call call) =>
        call.Method is not { DeclaringType: var owner }
        || value.Type switch
        {
            TypeConstraint.ManagedValue { Type: { } valueType } => TypeKey.SameDefinition(valueType, owner),
            TypeConstraint.Integer { Width: var bits } => PrimitiveBits(owner) is { } width && (width == bits || width == 8 && bits == 1 && owner.Name == "Boolean"),
            TypeConstraint.Float { Width: var bits } => PrimitiveBits(owner) is { } width && width == bits && owner.Name is "Single" or "Double",
            TypeConstraint.Enum { Type: var enumType } => TypeKey.SameDefinition(enumType, owner)
                || owner is { Namespace: "System", Name: "Enum" or "ValueType" or "Object", IsConstructed: false },
            TypeConstraint.ManagedReference { Type: { } referenced } => IsSoleReferenceField(owner, referenced),
            _ => false
        };

    /// <summary>ECMA-335 的基元值类型（I.8.2.2）各自的位宽；别的类型（含同在 System 里的 Nullable、DateTime）为空。</summary>
    private static int? PrimitiveBits(TypeKey type) =>
        type is { Namespace: "System", IsConstructed: false }
            ? type.Name switch
            {
                "Boolean" or "SByte" or "Byte" => 8,
                "Char" or "Int16" or "UInt16" => 16,
                "Int32" or "UInt32" or "Single" => 32,
                "Int64" or "UInt64" or "Double" or "IntPtr" or "UIntPtr" => 64,
                _ => null
            }
            : null;

    /// <summary>
    /// 只装着一个引用字段的结构体：写进它唯一的字段就是写了整颗值（g3 Dreamteck ParticleController：
    /// <c>_particleSystem.main.maxParticles</c> 内联成把 _particleSystem 写进帧上那颗 MainModule、再以它为 this 调 get_maxParticles；
    /// 不换的话接收者留成帧地址，被同一格先前装过的 this 认走，写成 <c>this.maxParticles</c>，<b>错码</b>）。
    /// </summary>
    private bool IsSoleReferenceField(TypeKey owner, TypeKey referenced) =>
        t_lookup is { } lookup
        && lookup.IsValueType(owner) == true
        && lookup.UnboxedInstanceSize(owner) == 8
        && lookup.FindInstanceField(owner, 0) is { Type: TypeConstraint.ManagedReference { Type: { } field } }
        && TypeKey.SameDefinition(field, referenced);

    private static bool TrySlotAddress(
        SemanticExpression expression,
        IReadOnlyDictionary<(int Local, long Offset), SemanticExpression> slots,
        out (int Local, long Offset) slot)
    {
        slot = default;
        if (expression is SemanticExpression.RuntimeIntrinsic
            {
                Name: "ptr.add" or "ptr.subtract",
                Arguments.Length: 2
            } pointer)
        {
            expression = new SemanticExpression.Binary(
                pointer.Name == "ptr.add" ? "+" : "-",
                pointer.Arguments[0],
                pointer.Arguments[1],
                pointer.Type,
                pointer.Evidence);
        }

        if (expression is not SemanticExpression.Binary
            {
                Operator: "+" or "-"
            } binary)
        {
            return false;
        }

        SemanticExpression.Local? local = null;
        var offset = 0L;
        if (binary.Left is SemanticExpression.Local left
            && TryConstant(binary.Right, out offset))
        {
            local = left;
        }
        else if (binary.Operator == "+"
            && binary.Right is SemanticExpression.Local right
            && TryConstant(binary.Left, out offset))
        {
            local = right;
        }

        if (local is null)
        {
            return false;
        }

        if (binary.Operator == "-")
        {
            offset = -offset;
        }

        slot = (local.Id, offset);
        return slots.ContainsKey(slot);
    }

    /// <summary>
    /// 实参里的栈地址：<c>sp</c>、<c>sp+N</c>、<c>ptr.add(sp, N)</c>。
    /// 给 by-ref 逃逸用，不要求这个位移已经有一次 spill。
    /// </summary>
    private static bool TryAddressSlot(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression>? definitions,
        out int local,
        out long offset)
    {
        local = 0;
        offset = 0;
        var current = expression;
        HashSet<int>? seen = null;
        for (var depth = 0; depth < 64; depth++)
        {
            if (definitions is not null
                && current is SemanticExpression.Local addressed
                && (seen ??= []).Add(addressed.Id)
                && definitions.TryGetValue(addressed.Id, out var definition)
                && definition is SemanticExpression.Binary
                    or SemanticExpression.RuntimeIntrinsic
                    or SemanticExpression.Local)
            {
                current = definition;
                continue;
            }

            break;
        }

        expression = current;
        if (expression is SemanticExpression.RuntimeIntrinsic
            {
                Name: "ptr.add" or "ptr.subtract" or "arm64.add",
                Arguments.Length: 2
            } pointer)
        {
            expression = new SemanticExpression.Binary(
                pointer.Name == "ptr.subtract" ? "-" : "+",
                pointer.Arguments[0],
                pointer.Arguments[1],
                pointer.Type,
                pointer.Evidence);
        }

        if (expression is SemanticExpression.Local frameLocal)
        {
            // 裸局部只有在类型就是指针 / byref 时才是「交出整槽」。
            // 帧指针本身（alloca：sp-N）即使类型是 NativePointer，被 call.unknown
            // 误当成实参也不能把 [sp+0] 的 callee-saved 溅写一起标成逃逸。
            if (frameLocal.Type is TypeConstraint.NativePointer
                or TypeConstraint.ManagedReference
                or TypeConstraint.ManagedByRef)
            {
                if (IsFrameAllocation(frameLocal, definitions))
                {
                    return false;
                }

                local = frameLocal.Id;
                return true;
            }

            return false;
        }

        // clang 知道低 4 位是零时用 orr 代替 add（`orr x0, sp, #4` 或 `add x28, sp, #104; orr x0, x28, #4`：值类型 this 指向帧上结构体字段，
        // `p2.score.CompareTo(…)` / `rewards[0].amount.ToString()`）。入口 sp 16 字节对齐、开帧大小也是 16 的倍数，
        // 剥回帧分配根后只要偏移低 4 位与 bits 不相交，`| bits` 就等价于 `+ bits`。
        if (expression is SemanticExpression.Binary { Operator: "|" } orred)
        {
            var (aligned, bitsExpression) = orred.Left is SemanticExpression.Local orLeft
                ? (orLeft, orred.Right)
                : (orred.Right as SemanticExpression.Local, orred.Left);
            if (aligned is not null
                && TryConstant(bitsExpression, out var bits)
                && bits is > 0 and < 16
                && IsFrameAllocation(aligned, definitions))
            {
                var orFrame = aligned;
                var orOffset = 0L;
                for (var depth = 0; depth < 6 && definitions is not null && !IsDirectFrameRoot(orFrame, definitions); depth++)
                {
                    if (!definitions.TryGetValue(orFrame.Id, out var inner)
                        || !TryLocalPlusConstant(inner, out var innerLocal, out var innerOffset))
                    {
                        break;
                    }

                    orFrame = innerLocal;
                    orOffset += innerOffset;
                }

                if ((orOffset & bits) == 0)
                {
                    local = orFrame.Id;
                    offset = orOffset + bits;
                    return true;
                }
            }

            return false;
        }

        if (expression is not SemanticExpression.Binary
            {
                Operator: "+" or "-"
            } binary)
        {
            return false;
        }

        SemanticExpression? frameSide = null;
        if (TryConstant(binary.Right, out offset))
        {
            frameSide = binary.Left;
        }
        else if (binary.Operator == "+" && TryConstant(binary.Left, out offset))
        {
            frameSide = binary.Right;
        }

        if (binary.Operator == "-")
        {
            offset = -offset;
        }

        // 替换阶段把地址链内联成一棵树：`4 + (80 + sp)` 是帧上 sp+84 那一格（`add x8, sp, #0x50; orr x23, x8, #4`）。
        for (var depth = 0; depth < 6 && frameSide is not SemanticExpression.Local && frameSide is not null; depth++)
        {
            if (!TryOffsetPlusConstant(frameSide, out var inner, out var delta))
            {
                break;
            }

            frameSide = inner;
            offset += delta;
        }

        if (frameSide is not SemanticExpression.Local frame)
        {
            return false;
        }

        // 位移装不进一条 add 时（大帧 >4095）或局部缓存了帧槽基址（`x28 = sp + 104; x0 = x28 + 4`），
        // 地址分两步算：继续沿"局部 + 常数"往下剥，直到落在帧分配根局部上——那才是 store / load 记槽用的基址。
        // 注意不能用 IsFrameAllocation 停步：LinearFrameAddresses.IsFrameDerived 对衍生槽指针 `x28 = sp + 104` 也为 true，
        // 停在 x28 上会让 (x28, 4) 对不上 candidates 里的 (sp, 104)，误删对 [sp+104] 的写。
        HashSet<int>? seenFrames = null;
        for (var depth = 0; depth < 64 && definitions is not null && !IsDirectFrameRoot(frame, definitions); depth++)
        {
            if (!(seenFrames ??= []).Add(frame.Id)
                || !definitions.TryGetValue(frame.Id, out var inner)
                || !TryLocalPlusConstant(inner, out var innerLocal, out var innerOffset))
            {
                break;
            }

            frame = innerLocal;
            offset += innerOffset;
        }

        local = frame.Id;
        return true;
    }

    /// <summary>
    /// 真正的栈帧分配根（如 <c>sp#149 = sp#0 - 208</c> 或 <c>arm64.store_writeback(sp#0, -N)</c>），而非其上的衍生槽指针（<c>x28 = sp + 104</c>）。
    /// </summary>
    private static bool IsDirectFrameRoot(
        SemanticExpression.Local local,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (string.Equals(local.PreferredName, "sp", StringComparison.Ordinal))
        {
            return true;
        }

        if (!definitions.TryGetValue(local.Id, out var definition))
        {
            return false;
        }

        if (FramePointerAddressFolding.IsLostStackAllocation(definition))
        {
            return true;
        }

        return definition is SemanticExpression.Unknown unknown
            && unknown.Reason.Contains("sp#", StringComparison.Ordinal);
    }

    /// <summary>`local + c` / `c + local` / `local - c` / `ptr.add(local, c)` / `arm64.add(local, c)`。</summary>
    /// <summary>`x + c` / `c + x` / `x - c` / `ptr.add(x, c)` / `arm64.add(x, c)`，x 是任意表达式。</summary>
    private static bool TryOffsetPlusConstant(
        SemanticExpression expression,
        out SemanticExpression inner,
        out long offset)
    {
        inner = null!;
        offset = 0;
        if (expression is SemanticExpression.RuntimeIntrinsic
            {
                Name: "ptr.add" or "ptr.subtract" or "arm64.add",
                Arguments.Length: 2
            } pointer)
        {
            expression = new SemanticExpression.Binary(
                pointer.Name == "ptr.subtract" ? "-" : "+",
                pointer.Arguments[0],
                pointer.Arguments[1],
                pointer.Type,
                pointer.Evidence);
        }

        if (expression is not SemanticExpression.Binary { Operator: "+" or "-" } binary)
        {
            return false;
        }

        if (TryConstant(binary.Right, out offset))
        {
            inner = binary.Left;
            offset = binary.Operator == "-" ? -offset : offset;
            return true;
        }

        if (binary.Operator == "+" && TryConstant(binary.Left, out offset))
        {
            inner = binary.Right;
            return true;
        }

        return false;
    }

    private static bool TryLocalPlusConstant(
        SemanticExpression expression,
        out SemanticExpression.Local local,
        out long offset)
    {
        local = null!;
        offset = 0;
        if (expression is SemanticExpression.RuntimeIntrinsic
            {
                Name: "ptr.add" or "ptr.subtract" or "arm64.add",
                Arguments.Length: 2
            } pointer)
        {
            expression = new SemanticExpression.Binary(
                pointer.Name == "ptr.subtract" ? "-" : "+",
                pointer.Arguments[0],
                pointer.Arguments[1],
                pointer.Type,
                pointer.Evidence);
        }

        if (expression is not SemanticExpression.Binary { Operator: "+" or "-" } binary)
        {
            return false;
        }

        if (binary.Left is SemanticExpression.Local left && TryConstant(binary.Right, out offset))
        {
            local = left;
        }
        else if (binary.Operator == "+"
            && binary.Right is SemanticExpression.Local right
            && TryConstant(binary.Left, out offset))
        {
            local = right;
        }
        else
        {
            return false;
        }

        if (binary.Operator == "-")
        {
            offset = -offset;
        }

        return true;
    }

    /// <summary>
    /// 这个局部是不是方法开头的 alloca 帧指针（<c>sp - N</c> / 未绑定 live-in sp /
    /// <c>stp x29, x30, [sp, #-N]!</c> 的写回结果再减帧大小）。大帧序言
    /// <c>stp …, [sp, #-16]!; sub sp, sp, #N</c> 的定义链经过一次
    /// <c>arm64.store_writeback</c>，不能只认减法；没有定义的裸 <c>sp</c> 局部
    /// 仍按「槽地址」处理（按值传的大结构体就在 <c>[sp]</c>）。
    /// </summary>
    private static bool IsFrameAllocation(
        SemanticExpression.Local local,
        IReadOnlyDictionary<int, SemanticExpression>? definitions)
    {
        if (definitions is null || !definitions.TryGetValue(local.Id, out var definition))
        {
            return false;
        }

        // 序言那几种写法（写回、丢了来源的 sp）先按写法认；认不出来再问地址的线性形，定义链多长都算（见 LinearFrameAddresses）。
        return IsFrameAllocationShape(definition, definitions)
            || (!DisabledLinearFrameAllocation && LinearFrameAddresses.Of(definitions).IsFrameDerived(local));
    }

    private static bool IsFrameAllocationShape(
        SemanticExpression definition,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var current = definition;
        for (var depth = 0; depth < 4; depth++)
        {
            if (current is SemanticExpression.Unknown unknown
                && unknown.Reason.Contains("sp#", StringComparison.Ordinal))
            {
                return true;
            }

            if (FramePointerAddressFolding.IsLostStackAllocation(current)
                || FramePointerAddressFolding.IsFrameAddress(current))
            {
                return true;
            }

            if (current is SemanticExpression.Binary { Operator: "-" or "+" } binary
                && (binary.Left is SemanticExpression.Unknown
                    || binary.Right is SemanticExpression.Unknown
                    || binary.Left is SemanticExpression.Local
                    || binary.Right is SemanticExpression.Constant))
            {
                if (binary.Left is SemanticExpression.Local nested
                    && definitions.TryGetValue(nested.Id, out var nestedDef))
                {
                    current = nestedDef;
                    continue;
                }

                current = binary.Left;
                continue;
            }

            if (current is SemanticExpression.Local next
                && definitions.TryGetValue(next.Id, out var nextDef))
            {
                current = nextDef;
                continue;
            }

            break;
        }

        return current is SemanticExpression.Unknown unknownFrame
            && unknownFrame.Reason.Contains("sp#", StringComparison.Ordinal);
    }

    /// <summary>
    /// <c>stp q0, qN</c> 里 N 是未绑定的 live-in。HFA 返回的第 N 个分量在 sN，
    /// 这次写的第二槽就是那个分量，不能让更早写进同一位移的值透过来。
    /// </summary>
    private static bool TryHfaRegisterTail(
        SemanticExpression first,
        SemanticExpression leftover,
        out SemanticExpression component)
    {
        component = null!;
        if (first.Type is not TypeConstraint.ManagedValue { Type: { } key }
            || !TryLiveInVectorRegister(leftover, out var index))
        {
            return false;
        }

        var count = key.Name switch
        {
            "Vector2" => 2,
            "Vector3" => 3,
            "Vector4" or "Quaternion" => 4,
            _ => 0
        };
        if (index < 1 || index >= count)
        {
            return false;
        }

        var name = index switch
        {
            1 => "y",
            2 => "z",
            3 => "w",
            _ => null
        };
        if (name is null)
        {
            return false;
        }

        component = new SemanticExpression.Field(
            new FieldKey(key, name),
            first,
            false,
            new TypeConstraint.Float(32, first.Evidence),
            first.Evidence);
        return true;
    }

    private static bool TryLiveInVectorRegister(SemanticExpression expression, out int index)
    {
        index = 0;
        if (expression is not SemanticExpression.Unknown { Reason: { } reason })
        {
            return false;
        }

        const string marker = "live-in v";
        var at = reason.IndexOf(marker, StringComparison.Ordinal);
        if (at < 0)
        {
            return false;
        }

        var start = at + marker.Length;
        var end = start;
        while (end < reason.Length && char.IsDigit(reason[end]))
        {
            end++;
        }

        return end > start
            && int.TryParse(reason.AsSpan(start, end - start), out index);
    }

    /// <summary>
    /// 两路同类值一次 <c>stp</c>：float 相隔 4/8，四元数相隔 16。
    /// leftover 是另一颗活寄存器（引用 vs 值类型）时不是成对写。
    /// </summary>
    private static bool TryPairStride(
        SemanticExpression first,
        SemanticExpression second,
        out long stride)
    {
        stride = 0;
        if (first.Type is TypeConstraint.Float firstFloat
            && second.Type is TypeConstraint.Float secondFloat)
        {
            // stp s1, s0：HFA 溅出后第一路是 .y / .z，第二路是
            // load.compound_part(返回值, 0)（.x）。两路都是 32 位，但第二路不是字段。
            // 只记第一路时，+4 的读会掉回同一分量。
            // 两颗普通 float 局部（callee-saved 的 q 被拆成 lane 再 stp 回去）不是这种形状。
            if (firstFloat.Width <= 32
                && secondFloat.Width <= 32
                && (IsVectorComponent(first) || IsVectorComponent(second)))
            {
                stride = 4;
                return true;
            }

            if (IsFieldComponent(first) && IsFieldComponent(second))
            {
                stride = Math.Max(firstFloat.Width, secondFloat.Width) / 8;
                return stride is 4 or 8;
            }

            // stp q6, q5 / stp d6, d5：还没收成字段的 SIMD 寄存器对。
            // 降层时类型常还是 Unknown，不能只认已经是 float64 的。
            if (firstFloat.Width >= 64 && secondFloat.Width >= 64)
            {
                stride = Math.Max(firstFloat.Width, secondFloat.Width) / 8;
                return stride is 8 or 16;
            }
        }

        if (IsSimdRegister(first) && IsSimdRegister(second))
        {
            stride = 16;
            return true;
        }

        // stp s1, s0 在 HFA 折完之后是 (.y 标量, 整颗 Vector3)：第二路只占 +4 的 .x。
        if (IsFloat32Scalar(first) && IsInteriorAggregate(second))
        {
            stride = 4;
            return true;
        }

        if (first.Type is TypeConstraint.ManagedValue
            && second.Type is TypeConstraint.ManagedValue)
        {
            stride = 16;
            return true;
        }

        if (IsGprValue(first) && IsGprValue(second))
        {
            stride = 8;
            return true;
        }

        return false;
    }

    /// <summary>
    /// 第一路占位、第二路有值的 <c>stp</c> 步长。
    /// 帧上 clang 把 caller-saved 的 splat / Vector2 按 <c>stp qN, qM</c>
    /// 溅出去（AAPCS64，2020–6000 同一套）：第二路在 +16，不是 s 寄存器的 +4。
    /// <c>stp s1, s0</c> 仍走 <see cref="TrySwappedScalarStride"/>：第二路是
    /// v0 里整颗 Vector3 的 .x，只占 4 字节。
    /// </summary>
    private static bool TryPlaceholderPairStride(
        SemanticExpression first,
        SemanticExpression leftover,
        out long stride)
    {
        stride = 0;
        if (IsSimdRegister(first)
            && (leftover.Type is TypeConstraint.Float { Width: <= 32 }
                || leftover.Type is TypeConstraint.ManagedValue { Type.Name: "Vector2" }))
        {
            stride = 16;
            return true;
        }

        // stp q3, q0, [sp, #N]：第一路是调用后未绑定的 v3，第二路是刚返回的
        // Quaternion / Vector4。q 寄存器相隔 16，第二路在 N+16，不是 N。
        // 2020–6000 的 AAPCS64 都用这条 stp 保住 caller-saved。
        if (IsSimdRegister(first) && IsQuadSlotValue(leftover))
        {
            stride = 16;
            return true;
        }

        // stp xzr, xN, [fp, #off]：第一路是整数零，第二路是托管引用或原生指针。
        // 两条 GPR 相隔 8。引用在 off+8，off 上是空指针。2020–6000 的 AAPCS64 都这样。
        if (IsIntegerZero(first)
            && leftover.Type is TypeConstraint.ManagedReference or TypeConstraint.NativePointer)
        {
            stride = 8;
            return true;
        }

        return TrySwappedScalarStride(leftover, out stride);
    }

    private static bool IsIntegerZero(SemanticExpression expression) =>
        expression is SemanticExpression.Constant { Value: 0 or 0L or 0UL or 0u or (int)0 }
        && expression.Type is TypeConstraint.Integer
            or TypeConstraint.NativePointer
            or TypeConstraint.Unknown;

    /// <summary>
    /// <c>stp s1, s0</c> 第二路相对第一路的字节步长。标量 float 按宽度；
    /// Vector3 这类 HFA 在 v0 里时，第二路只是 .x，占 4 字节。
    /// </summary>
    private static bool TrySwappedScalarStride(SemanticExpression leftover, out long stride)
    {
        stride = 0;
        if (leftover.Type is TypeConstraint.Float leftoverFloat)
        {
            stride = Math.Max(4, leftoverFloat.Width / 8);
            return stride is 4 or 8 or 16;
        }

        if (leftover.Type is TypeConstraint.ManagedValue
            {
                Type.Name: "Vector2" or "Vector3" or "Vector4" or "Quaternion"
            })
        {
            stride = 4;
            return true;
        }

        return false;
    }

    private static bool IsFloat32Scalar(SemanticExpression expression) =>
        expression.Type is TypeConstraint.Float { Width: <= 32 };

    /// <summary>
    /// 槽里是整颗 HFA，这次读却是一颗 float：那是 lane 0，不是把结构体当成标量。
    /// </summary>
    private static bool IsWideCompoundLoad(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var current = expression;
        for (var depth = 0; depth < 4; depth++)
        {
            if (current is SemanticExpression.Local local
                && definitions.TryGetValue(local.Id, out var definition))
            {
                current = definition;
                continue;
            }

            break;
        }

        return current is SemanticExpression.RuntimeIntrinsic { Name: "load.compound" };
    }

    /// <summary>
    /// 宽读（<c>ldp</c> / <c>ldr q</c>）的范围里，低地址之后还有另一颗值的写（<c>stp w9, w27</c> 的第二路、
    /// 紧挨着的另一次 <c>str x</c>，或落在任意字节位移上的窄写：UniTask&lt;bool&gt; 在 +10 的 <c>strh</c> token）：整次读是几路拼起来的，
    /// 不是低地址这一颗。范围里每个字节位移都要看，只看 4 / 8 的话 `ldp x0, x1, [sp]` 被收成 +0 那颗 8 字节的引用，+10 的 token 就丢了。
    /// 宽度看读本身，不看寄存器在 SSA 里的类型（<c>w9</c> 照样叫 <c>x9</c>、定成 i64）。同一颗值拆出来记在邻格上的 lane 不算另一次写。
    /// </summary>
    private static bool SpansAnotherSpill(
        SemanticExpression low,
        (int Local, long Offset) slot,
        long loadWidth,
        IReadOnlyDictionary<(int Local, long Offset), SemanticExpression> slots,
        IReadOnlyDictionary<(int Local, long Offset), SemanticExpression> unique)
    {
        for (var delta = 1L; delta < loadWidth; delta++)
        {
            if (!HasNeighborSpill(slot, delta, slots, unique))
            {
                continue;
            }

            var neighbor = (slot.Local, slot.Offset + delta);
            if (!PeekSlot(neighbor, slots, unique, out var other) || !IsLaneOf(other, low))
            {
                // 邻格整方法只被清零 / 占位写过（帧初始化的 stp xzr, xzr）：那不是另一颗值。
                // 低地址这一格此刻读得到 low，说明盖住两格的那次清零在 low 写进去之前。
                // 邻格上那次写被一次更宽的写盖住了（`stp q3, q2` 之后 `ldp q3, q0`）：此刻整段读的是那一次写。
                if (!slots.ContainsKey(neighbor)
                    && unique is AvailableUniqueSpills available
                    && (available.OnlyPlaceholderWrites(neighbor) || available.Covered(neighbor)))
                {
                    continue;
                }

                return true;
            }
        }

        return false;
    }

    /// <summary>
    /// 一次写盖住 [start, start + width) 的每个字节：表里任何与之存在字节区间重叠
    /// （<c>key.Offset &lt; writeEnd &amp;&amp; key.Offset + keyWidth &gt; writeStart</c>）且不是本次写的旧格一律作废！
    /// 不仅宽写覆盖窄格（<c>str q</c> 覆盖高 8B），窄写（<c>str w1, [sp, #20]</c>）也必须立即作废包含它的宽格（<c>str x0, [sp, #16]</c>）。
    /// </summary>
    private static void KillOverwrittenSlots(
        SemanticStatement statement,
        List<((int Local, long Offset) Slot, SemanticExpression Value)> spills,
        Dictionary<(int Local, long Offset), SemanticExpression> slots,
        Dictionary<(int Local, long Offset), int> slotWidths)
    {
        if (statement is not SemanticStatement.StoreIntrinsic { AccessWidth: > 0 and var width })
        {
            return;
        }

        var local = spills[0].Slot.Local;
        var writeStart = spills.Min(spill => spill.Slot.Offset);
        var writeEnd = writeStart + width;
        foreach (var key in slots.Keys.ToArray())
        {
            if (key.Local != local || spills.Any(spill => spill.Slot == key))
            {
                continue;
            }

            var keyWidth = slotWidths.GetValueOrDefault(key, 8);
            var keyEnd = key.Offset + keyWidth;
            if (key.Offset < writeEnd && keyEnd > writeStart)
            {
                slots.Remove(key);
                slotWidths.Remove(key);
            }
        }
    }

    /// <summary>
    /// 只被同一块里的 <c>compound_part(令牌, k)</c> 读的宽读令牌（赋值一次，读都在赋值所在的块里）：令牌 → 块号。
    /// </summary>
    private Dictionary<int, int> PartOnlyTokens(SemanticMethod method)
    {
        var assignedIn = new Dictionary<int, int>();
        var assignments = new Dictionary<int, int>();
        foreach (var block in method.Blocks)
        {
            foreach (var statement in block.Statements)
            {
                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local local })
                {
                    assignments[local.Id] = assignments.GetValueOrDefault(local.Id) + 1;
                    if (statement is SemanticStatement.Assign { Value: SemanticExpression.RuntimeIntrinsic { Name: "load.compound" } })
                    {
                        assignedIn[local.Id] = block.Id;
                    }
                }
            }
        }

        var invalid = new HashSet<int>(assignedIn.Keys.Where(id => assignments[id] != 1));
        foreach (var block in method.Blocks)
        {
            foreach (var statement in block.Statements)
            {
                foreach (var root in SemanticExpressionWalk.Roots(statement))
                {
                    if (statement is SemanticStatement.Assign { Target: var target } && ReferenceEquals(root, target))
                    {
                        continue;
                    }

                    Visit(root, block.Id);
                }
            }
        }

        return assignedIn.Where(entry => !invalid.Contains(entry.Key)).ToDictionary(entry => entry.Key, entry => entry.Value);

        void Visit(SemanticExpression node, int blockId)
        {
            if (node is SemanticExpression.RuntimeIntrinsic { Name: "load.compound_part", Arguments: [SemanticExpression.Local part, var lane] }
                && assignedIn.TryGetValue(part.Id, out var home)
                && SemanticConstants.TryInt64(lane, out _))
            {
                if (home != blockId)
                {
                    invalid.Add(part.Id);
                }

                return;
            }

            if (node is SemanticExpression.Local local && assignedIn.ContainsKey(local.Id))
            {
                invalid.Add(local.Id);
                return;
            }

            foreach (var child in SemanticExpressionWalk.Children(node))
            {
                Visit(child, blockId);
            }
        }
    }

    /// <summary>令牌 <c>load_result = load.compound(sp, off)</c> 读到的、跨了几次写的那几段：按读内字节位移记下来。</summary>
    private Dictionary<int, Dictionary<long, SemanticExpression>>? t_tokenLanes;

    /// <summary>本次 <see cref="Apply"/> 的字段表（量值类型的布局用）。</summary>
    private IInstanceFieldLookup? t_lookup;

    /// <summary>本趟方法里按「局部 + 常量位移」读过的位置（<see cref="HasRawReadsInside"/>）。</summary>
    private Dictionary<int, HashSet<long>>? t_frameReads;

    /// <summary>本方法里被分段写过的值类型局部 → 它的体积（量不出为 0），见 <see cref="PiecewiseValueLocals"/>。</summary>
    private Dictionary<int, int>? t_piecewiseValueLocals;

    /// <summary>
    /// 值类型 / 引用类型局部在方法里被按非零位移写过（<c>store.unknown / store.compound(v, t, 8)</c>）或被写过字段：
    /// 这颗值是几段拼起来的。那种位移上的写不进槽表（<see cref="CollectSpills"/> 只把它们当字段写），所以整颗读回来时
    /// 槽表里只看得见低地址那一格——sret 的 <c>str d0, [x8]; stur q1, [x8, #8]</c> 之后 <c>return load.compound(t)</c>
    /// 不能前递成 d0（那样后 16 字节就丢了）。
    /// </summary>
    private Dictionary<int, int> PiecewiseValueLocals(SemanticMethod method, IInstanceFieldLookup? lookup)
    {
        var locals = new Dictionary<int, int>();
        void Add(SemanticExpression.Local local) =>
            locals[local.Id] = local.Type is TypeConstraint.ManagedValue { Type: var type }
                ? lookup?.UnboxedInstanceSize(type, method.Method.DeclaringType) ?? 0
                : 0;
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            switch (statement)
            {
                case SemanticStatement.StoreIntrinsic { Name: "store.unknown", Arguments: [_, SemanticExpression.Local target, var offset] }
                    when IsValueLocal(target) && TryConstant(offset, out var unknownOffset) && unknownOffset != 0:
                    Add(target);
                    break;
                case SemanticStatement.StoreIntrinsic { Name: "store.compound", Arguments: [_, SemanticExpression.Local target, var offset] }
                    when IsValueLocal(target) && TryConstant(offset, out var compoundOffset) && compoundOffset != 0:
                    Add(target);
                    break;
                case SemanticStatement.StoreIntrinsic { Name: "store.compound", Arguments: [_, _, SemanticExpression.Local target, var offset] }
                    when IsValueLocal(target) && TryConstant(offset, out var pairOffset) && pairOffset != 0:
                    Add(target);
                    break;
                case SemanticStatement.Assign { Target: SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.Local target } }
                    when IsValueLocal(target):
                    Add(target);
                    break;
            }
        }

        return locals;

        static bool IsValueLocal(SemanticExpression.Local local) => local.Type is TypeConstraint.ManagedValue;
    }

    /// <summary>值类型局部上每个位移被写过的最窄指令宽度（字节），见 <see cref="ValueLocalStoreWidths"/>。</summary>
    private Dictionary<(int Local, long Offset), int>? t_valueLocalStoreWidths;

    /// <summary>整方法里有过非占位写的 (帧局部, 位移)，见 <see cref="WrittenWithin"/>。</summary>
    private HashSet<(int Local, long Offset)>? t_writtenOffsets;

    /// <summary>只被整颗写进内存过的值类型局部（见 <see cref="WholeStoredLocals"/>）：读它所在那格时比它窄的宽读是它的一截。</summary>
    private HashSet<int>? t_wholeStoredLocals;

    /// <summary>
    /// 比 16 字节大的值类型局部，凡是作为整颗值写进内存的写（值实参就是它本身），记下的写宽都盖得住它的体积
    /// （值类型构造折叠后整颗写回帧格的那条，见 StackValueTypeCtorFolding）。这样的局部写进的那格里，一次 16 字节的 <c>ldr q</c>
    /// 读到的只是它开头一截：照首寄存器约定代成整颗值，后面那截还是帧读，两段读就认不出是同一次搬运。
    /// 按首寄存器约定写的（写宽比体积窄，<c>stp x0, x1</c> 写 24 字节值的头 16 字节）不在此列，照旧前递。
    /// </summary>
    private static HashSet<int> WholeStoredLocals(SemanticMethod method, IInstanceFieldLookup? lookup)
    {
        var whole = new HashSet<int>();
        var partial = new HashSet<int>();
        if (lookup is null)
        {
            return whole;
        }

        var context = method.Method.DeclaringType;
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is not SemanticStatement.StoreIntrinsic { Name: "store.unknown" or "store.compound", Arguments: [SemanticExpression.Local { Type: TypeConstraint.ManagedValue { Type: var type } } stored, ..] } store
                || lookup.UnboxedInstanceSize(type, context) is not int size
                || size <= 16)
            {
                continue;
            }

            (store.AccessWidth >= size ? whole : partial).Add(stored.Id);
        }

        whole.ExceptWith(partial);
        return whole;
    }

    private static HashSet<(int Local, long Offset)> WrittenOffsets(SemanticMethod method) =>
        method.Blocks
            .SelectMany(block => block.Statements)
            .SelectMany(CollectSpills)
            .Where(spill => !IsZeroOrPlaceholder(spill.Value))
            .Select(spill => spill.Slot)
            .ToHashSet();

    /// <summary>
    /// 宽读（<c>ldr q</c>）的范围里、低地址那颗窄值之后，整方法还有别的非占位写（同一帧局部）。同块的槽表与 unique 表都是过滤过的
    /// （值不可搬运的写不继承进后继块、地址交出去过的段不进 unique 表），只看它们会以为后面那几个字节没人写过，把整次读收成低地址
    /// 那一颗（g2 SurfaceEvents.Dispatch：`ldp q1, q0` 整块搬 SurfaceContactEvent，q0 收成了 Intensity，Normal 三个分量成了它的 lane）。
    /// 写在别的路上 / 读之后也算：宁可不收，留给帧变量那几趟。
    /// </summary>
    private bool WrittenWithin((int Local, long Offset) slot, long loadWidth) =>
        t_writtenOffsets is { } written
        && written.Any(other => other.Local == slot.Local && other.Offset > slot.Offset && other.Offset < slot.Offset + loadWidth);

    /// <summary>
    /// 写指令自己的宽度（<see cref="SemanticStatement.StoreIntrinsic.AccessWidth"/>，<c>str d0</c> 是 8）按 (局部, 位移) 取最窄的一次。
    /// 值上的类型说不准一段有多宽：HFA 打包把 <c>fadd v0.2s</c> 的结果和 <c>ldr d</c>（降层定成 f128）并成一张网，
    /// 那颗 d 寄存器的值也成了 f128，看上去盖得住 16 字节。
    /// </summary>
    private static Dictionary<(int Local, long Offset), int> ValueLocalStoreWidths(SemanticMethod method)
    {
        var widths = new Dictionary<(int Local, long Offset), int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is not SemanticStatement.StoreIntrinsic { Name: "store.unknown" or "store.compound", AccessWidth: > 0 } store)
            {
                continue;
            }

            var (target, offset, width) = store.Arguments switch
            {
                [_, SemanticExpression.Local { Type: TypeConstraint.ManagedValue } local] => (local, 0L, store.AccessWidth),
                [_, SemanticExpression.Local { Type: TypeConstraint.ManagedValue } local, var at]
                    when TryConstant(at, out var displacement) => (local, displacement, store.AccessWidth),
                [_, _, SemanticExpression.Local { Type: TypeConstraint.ManagedValue } local]
                    when store.Name == "store.compound" => (local, 0L, 2 * store.AccessWidth),
                [_, _, SemanticExpression.Local { Type: TypeConstraint.ManagedValue } local, var at]
                    when store.Name == "store.compound" && TryConstant(at, out var displacement) => (local, displacement, 2 * store.AccessWidth),
                _ => (null, 0L, 0)
            };
            if (target is null)
            {
                continue;
            }

            widths[(target.Id, offset)] = widths.TryGetValue((target.Id, offset), out var known) ? Math.Min(known, width) : width;
        }

        return widths;
    }

    private int? StoredWidth(int local, long offset) =>
        t_valueLocalStoreWidths?.TryGetValue((local, offset), out var width) == true ? width : null;

    /// <summary>
    /// 整颗用一个被分段写过的值类型局部时，槽表里位移 0 那格只是它的第一段（<c>t.isStream</c>），不是这颗值。
    /// </summary>
    private bool IsLowPieceOfPiecewiseLocal(
        SemanticExpression.Local local,
        IReadOnlyDictionary<(int Local, long Offset), SemanticExpression> slots,
        IReadOnlyDictionary<(int Local, long Offset), SemanticExpression> unique) =>
        local.Type is TypeConstraint.ManagedValue { Type: var wholeType }
        && t_piecewiseValueLocals?.ContainsKey(local.Id) == true
        && PeekSlot((local.Id, 0), slots, unique, out var low)
        && !IsWholeValueOf(low, wholeType);

    /// <summary>
    /// 整颗读一个被分段写过的值类型局部（<c>load.compound(t)</c>，只有基址、没有位移）：读回来的是那几段拼起来的值，
    /// 不能拿低地址那一格前递。
    /// </summary>
    private bool IsWholeReadOfPiecewiseLocal(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out TypeKey wholeType,
        out int wholeSize)
    {
        wholeType = default;
        wholeSize = 0;
        var current = expression;
        for (var depth = 0; depth < 4 && current is SemanticExpression.Local local && definitions.TryGetValue(local.Id, out var definition); depth++)
        {
            current = definition;
        }

        if (current is SemanticExpression.RuntimeIntrinsic { Name: "load.compound", Arguments: [SemanticExpression.Local whole] }
            && whole.Type is TypeConstraint.ManagedValue { Type: var type }
            && t_piecewiseValueLocals?.TryGetValue(whole.Id, out var size) == true)
        {
            wholeType = type;
            wholeSize = size;
            return true;
        }

        return false;
    }

    /// <summary>
    /// 槽里那颗是不是这个值类型的整颗值（同一个定义的 ManagedValue，或它的构造）：是整颗就照常前递（Renderer.bounds 写进来的 Bounds）；
    /// 是一段（<c>str d0</c> 的 f64）就不是整颗读的结果。
    /// </summary>
    /// <summary>
    /// 标量寄存器值的字节宽：≤64 位浮点、整数、引用 / 指针。整颗 q 寄存器（f128）不在此列——HFA 惯例下它是按 lane 取的一袋分量，
    /// 后面的 lane 由按 lane 的前递接上，不当成一段窄值。
    /// </summary>
    private static int? ScalarRegisterWidth(TypeConstraint type) =>
        type switch
        {
            TypeConstraint.Float { Width: > 0 and <= 64 } floating => floating.Width / 8,
            TypeConstraint.Integer { Width: > 1 and <= 64 } integer => integer.Width / 8,
            TypeConstraint.ManagedReference or TypeConstraint.NativePointer => 8,
            _ => null
        };

    private static bool IsWholeValueOf(SemanticExpression value, TypeKey wholeType) =>
        value.Type is TypeConstraint.ManagedValue { Type: var type } && TypeKey.SameDefinition(type, wholeType)
        || value is SemanticExpression.NewObject { ObjectType: var constructed } && TypeKey.SameDefinition(constructed, wholeType);

    /// <summary>
    /// 宽读跨了几次写（<see cref="SpansAnotherSpill"/>）、或最低那段的值比这次读窄（通用寄存器里的值最多 8 字节，见
    /// <see cref="KnownWidth"/>）时整次读收不成一颗值，但读点上每段字节是哪次写的值是确定的：
    /// 就在这条读语句上按位移把它们记给令牌，随后 <c>compound_part(令牌, k)</c> 按 lane 宽 k×w 取，
    /// <c>ldp</c> 的第一个目的寄存器（令牌整颗拷进去）取最低那段（<see cref="FirstRegisterLane"/>）。
    /// 读已经在这里发生，之后再有写也不影响这几段。
    /// </summary>
    private bool RememberSpannedLanes(
        SemanticStatement.Assign assign,
        IReadOnlyDictionary<(int Local, long Offset), SemanticExpression> slots,
        IReadOnlyDictionary<(int Local, long Offset), SemanticExpression> unique,
        HashSet<(int Local, long Offset)> consumedUnique,
        HashSet<(int Local, long Offset)> usedSameBlock,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (assign is not { Target: SemanticExpression.Local token, Value: SemanticExpression.RuntimeIntrinsic { Name: "load.compound" } load }
            || !definitions.ContainsKey(token.Id)
            || !TryLoadLocation(load, definitions, out var slotId, out var offset, out var viaValueLocal)
            || viaValueLocal
            || CompoundLoadWidth(load, definitions) is not (> 0 and var width)
            || !PeekSlot((slotId, offset), slots, unique, out var low)
            || !(SpansAnotherSpill(low, (slotId, offset), width, slots, unique)
                || KnownWidth(low) is { } lowWidth && lowWidth < width))
        {
            return false;
        }

        var bytes = new Dictionary<long, SemanticExpression>();
        for (var delta = 0L; delta < width; delta += 4)
        {
            if (TryTakeSlot((slotId, offset + delta), slots, unique, consumedUnique, usedSameBlock, out var value))
            {
                bytes[delta] = value;
            }
        }

        (t_tokenLanes ??= [])[token.Id] = bytes;
        return true;
    }

    /// <summary>
    /// 降层把 <c>ldp xA, xB, [sp, #off]</c> 写成 <c>令牌 = load.compound(sp, off)</c>、<c>xA = 令牌</c>、
    /// <c>xB = compound_part(令牌, 1)</c>（复制传播之后也可能是 <c>xA = load.compound(sp, off)</c>，xA 自己就是令牌）。
    /// xA 是通用寄存器，装得下的只有读的最低 8 字节（w 是 4 字节）：令牌按位移记过各段时，就是最低那段的值，宽度也得正好对上。
    /// </summary>
    private SemanticExpression? FirstRegisterLane(SemanticExpression.Local register, SemanticExpression.Local token) =>
        register.PreferredName is [var bank and ('x' or 'w'), _, ..] name
        && name[1..].All(char.IsAsciiDigit)
        && t_tokenLanes is { } spanned
        && spanned.TryGetValue(token.Id, out var bytes)
        && bytes.TryGetValue(0, out var low)
        && KnownWidth(low) == (bank == 'x' ? 8 : 4)
            ? low
            : null;

    private static SemanticStatement Counted(SemanticStatement statement, ref int folded)
    {
        folded++;
        return statement;
    }

    private static bool IsLaneOf(SemanticExpression lane, SemanticExpression whole) =>
        ReferenceEquals(lane, whole)
        || lane is SemanticExpression.RuntimeIntrinsic
        {
            Name: "load.compound_part" or RegisterLanes.Load,
            Arguments: [var source, _]
        } && (ReferenceEquals(source, whole) || source is SemanticExpression.Local a && whole is SemanticExpression.Local b && a.Id == b.Id);

    /// <summary>
    /// 宽读本身的字节数：令牌记着指令总宽；没记宽度时按读出的类型（d / x 寄存器 8 字节），
    /// 类型也说不出就当单条 q 读（降层只给 ≥16 字节的单读起这个名）。
    /// </summary>
    private static long CompoundLoadWidth(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var current = expression;
        for (var depth = 0; depth < 4 && current is SemanticExpression.Local local && definitions.TryGetValue(local.Id, out var definition); depth++)
        {
            current = definition;
        }

        return current is SemanticExpression.RuntimeIntrinsic { Name: "load.compound" } load
            ? load.AccessWidth > 0
                ? load.AccessWidth
                : load.Type switch
                {
                    TypeConstraint.Float { Width: > 0 and <= 64 } floating => floating.Width / 8,
                    TypeConstraint.Integer { Width: > 0 and <= 64 } integer => integer.Width / 8,
                    _ => 16
                }
            : 0;
    }

    /// <summary>
    /// 通用寄存器里的值确定的字节宽：引用 / 指针 8，整数按位宽。一个通用寄存器最多 8 字节，
    /// 比这次宽读（ldp 16 字节）窄的这种值不可能是整次读的结果：读的另一段是别的字节，交给按 lane 的前递。
    /// SIMD 寄存器不在此列：降层按指令操作数给的 <c>vN</c> 局部最多 16 字节，<c>str q</c> 写进去的是整颗寄存器，
    /// 值上的整数 / 浮点类型只是某条 lane 的标注（q 寄存器里的 splat、HFA 的首成员），宽读读回的仍是它。
    /// 浮点同理。值类型、未知说不清，为空。
    /// 降层把比字段宽的读记成「首字段 + 宽度」（<c>ldr q0, [x0]</c> 一次读走 16 字节的 <c>*this</c>）：值上的类型是首字段的，宽度在证据里，
    /// 按证据算——那颗 v 局部被代成字段读之后，照类型看就成了「8 字节的引用」，整次读回被拆成「低 8 字节是它、高 8 字节没人写过」。
    /// </summary>
    private static long? KnownWidth(SemanticExpression value) =>
        value is SemanticExpression.Local { PreferredName: ['v', _, ..] name } && name[1..].All(char.IsAsciiDigit)
            ? null
            : value is SemanticExpression.RuntimeIntrinsic { Name: "load.compound" } compound
                ? compound.AccessWidth > 0 ? compound.AccessWidth : 16
            : value is SemanticExpression.RuntimeIntrinsic { Name: "load.compound_part" } part
                ? part.AccessWidth > 0
                    ? part.AccessWidth
                    : part.Type switch
                    {
                        TypeConstraint.Float { Width: var fb and (32 or 64) } => fb / 8,
                        TypeConstraint.Integer { Width: > 1 and var ib } when ib % 8 == 0 => ib / 8,
                        _ => null
                    }
            : value is SemanticExpression.Field wide && WideAccessEvidence.Read(wide.Evidence) is { Width: var read }
                ? read
            : value.Type switch
            {
                TypeConstraint.ManagedReference or TypeConstraint.NativePointer => 8,
                TypeConstraint.Integer { Width: > 1 and var bits } when bits % 8 == 0 => bits / 8,
                _ => null
            };

    /// <summary>一条 <c>str s</c> / <c>str w</c>，盖不住紧挨着的 <c>ldp</c>。</summary>
    private static bool IsNarrowScalar(SemanticExpression value) =>
        value.Type is TypeConstraint.Float { Width: <= 32 }
            or TypeConstraint.Integer { Width: <= 32 };

    private static SemanticExpression FloatLaneOfAggregate(
        SemanticExpression stored,
        TypeConstraint loaded)
    {
        if (loaded is TypeConstraint.Float { Width: <= 32 }
            && IsInteriorAggregate(stored)
            && stored.Type is not TypeConstraint.Float { Width: <= 32 })
        {
            return ExtractFloatLane(stored, 0);
        }

        return stored;
    }

    /// <summary>各分量是同一个值的值类型构造（寄存器广播溅到帧上，<c>fmov v0.4s, #3.0; str q0</c>）。</summary>
    private static bool IsSplat(SemanticExpression stored) =>
        stored is SemanticExpression.NewObject { Type: TypeConstraint.ManagedValue, Arguments: [var head, _, ..] arguments }
        && arguments.All(argument => SemanticDefinitions.StructurallyEqual(argument, head));

    private static bool IsGprValue(SemanticExpression expression) =>
        expression.Type is TypeConstraint.Integer
            or TypeConstraint.NativePointer
            or TypeConstraint.ManagedReference;

    private static bool IsSimdRegister(SemanticExpression expression) =>
        expression.Type is TypeConstraint.Unknown
            or TypeConstraint.Float { Width: >= 64 };

    private static bool IsQuadSlotValue(SemanticExpression expression) =>
        expression.Type is TypeConstraint.Float { Width: >= 128 }
        || expression.Type is TypeConstraint.ManagedValue
        {
            Type.Name: "Quaternion" or "Vector3" or "Vector4" or "Color"
        };

    /// <summary>
    /// 两路 float 的 <c>stp s,s</c> 来自 Vector2 这种字段对。NEON 积留下的
    /// 标量残差也会 <c>stp</c> 进同一帧，但不能当成两颗四元数读回来。
    /// </summary>
    private static bool IsFieldComponent(SemanticExpression expression) =>
        expression is SemanticExpression.Field { Type: TypeConstraint.Float };

    /// <summary>
    /// Vector2/3/4、Quaternion 的一个 float 分量：字段，或 <c>load.compound_part</c> 取 lane。
    /// </summary>
    private static bool IsVectorComponent(SemanticExpression expression)
    {
        if (expression is SemanticExpression.Field { Type: TypeConstraint.Float } field
            && IsVectorName(field.Key.DeclaringType.Name))
        {
            return true;
        }

        var current = expression;
        for (var depth = 0; depth < 4; depth++)
        {
            if (current is not SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.compound_part",
                    Arguments: [var host, ..]
                })
            {
                return false;
            }

            if (host.Type is TypeConstraint.ManagedValue { Type.Name: { } name }
                && IsVectorName(name))
            {
                return true;
            }

            // 字段折叠之后是 compound_part(right.y, 0)：底座已经是分量，仍是这一路 float。
            if (host is SemanticExpression.Field { Type: TypeConstraint.Float } hostField
                && IsVectorName(hostField.Key.DeclaringType.Name))
            {
                return true;
            }

            // lane 再套一层 part：compound_part(compound_part(right, 1), 0) 仍是 .y。
            current = host;
        }

        return false;
    }

    private static bool IsVectorName(string? name) =>
        name is "Vector2" or "Vector3" or "Vector4" or "Quaternion";

    private static readonly Dictionary<(int Local, long Offset), SemanticExpression> NoSameBlockSlots = [];

    private static IReadOnlyDictionary<(int Local, long Offset), SemanticExpression> SameBlockSlots(
        bool viaValueLocal,
        IReadOnlyDictionary<(int Local, long Offset), SemanticExpression> slots) =>
        viaValueLocal ? NoSameBlockSlots : slots;

    private SemanticExpression? TryReload(
        SemanticExpression expression,
        IReadOnlyDictionary<(int Local, long Offset), SemanticExpression> slots,
        IReadOnlyDictionary<(int Local, long Offset), SemanticExpression> unique,
        HashSet<(int Local, long Offset)> consumedUnique,
        HashSet<(int Local, long Offset)> usedSameBlock,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, ImmutableArray<SemanticExpression>> assignments,
        HashSet<int>? visitingLocals = null,
        int depth = 0)
    {
        if (depth >= 16)
        {
            return null;
        }

        // 不同块里的定义不能互相替换。返回路径上的 q 和循环里的 q 共用一个局部编号时，
        // 拿循环那次赋值去改返回块的 store，拷贝就接到了上一颗值上。
        if (expression is SemanticExpression.Local versioned
            && !definitions.ContainsKey(versioned.Id)
            && assignments.TryGetValue(versioned.Id, out var versions)
            && versions.Length > 1)
        {
            return null;
        }

        // 局部的定义就是 ldp 的第二路。直接顺着定义走时，类型未知的 part
        // 会被按 16 字节折进位移，跳过紧挨着的 4 字节槽。先按 part 本身解析，
        // 从窄到宽试 4/8/16，和这条定义的赋值用同一条路径。
        if (expression is SemanticExpression.Local aliased
            && definitions.TryGetValue(aliased.Id, out var aliasedDefinition)
            && aliasedDefinition is SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.compound_part",
                Type: not (TypeConstraint.Float { Width: 32 } or TypeConstraint.Integer { Width: 32 })
            }
            && (visitingLocals ??= []).Add(aliased.Id))
        {
            try
            {
                if (TryReload(
                        aliasedDefinition,
                        slots,
                        unique,
                        consumedUnique,
                        usedSameBlock,
                        definitions,
                        assignments,
                        visitingLocals,
                        depth + 1) is { } aliasedLane)
                {
                    return aliasedLane;
                }
            }
            finally
            {
                visitingLocals.Remove(aliased.Id);
            }
        }

        if (expression is SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.compound_part",
                Arguments.Length: 2
            } part
            && TryConstant(part.Arguments[1], out var index)
            && index >= 0)
        {
            if (part.Arguments[0] is SemanticExpression.Local token
                && t_tokenLanes is { } spanned
                && spanned.TryGetValue(token.Id, out var bytes))
            {
                var laneBytes = part.AccessWidth > 0
                    ? part.AccessWidth
                    : part.Type switch
                    {
                        TypeConstraint.Float { Width: 32 } or TypeConstraint.Integer { Width: 32 } => 4,
                        TypeConstraint.Float { Width: 64 } or TypeConstraint.Integer { Width: 64 } => 8,
                        TypeConstraint.Integer { Width: 16 } => 2,
                        TypeConstraint.Integer { Width: 8 } => 1,
                        _ => 0
                    };
                if (laneBytes > 0 && bytes.TryGetValue(index * laneBytes, out var spannedLane))
                {
                    return spannedLane;
                }
            }

            // 多定义局部（尤其是循环 phi：入口读栈槽、回边更新为新值）不能只凭其中一条赋值就前递整颗表达式，
            // 必须全部来路都解出同一个值才可替换（与 IsReloadOfSlot 同一健全性约束）。
            var partOrigins = Origins(part.Arguments[0], definitions, assignments).ToList();
            if (partOrigins.Count == 1)
            {
                if (TryLoadLocation(partOrigins[0], definitions, out var partSlot, out var partOffset, out var viaValueLocal)
                    && TryTakeLane(
                        (partSlot, partOffset),
                        index,
                        part.Type,
                        SameBlockSlots(viaValueLocal, slots),
                        unique,
                        consumedUnique,
                        usedSameBlock,
                        out var lane,
                        part.AccessWidth))
                {
                    return lane;
                }
            }
            else if (partOrigins.Count > 1)
            {
                var tempConsumed = new HashSet<(int Local, long Offset)>();
                var tempUsed = new HashSet<(int Local, long Offset)>();
                SemanticExpression? agreedLane = null;
                var directOrigins = new List<SemanticExpression>();
                var allAgreed = true;
                foreach (var origin in partOrigins)
                {
                    if (!TryLoadLocation(origin, definitions, out var partSlot, out var partOffset, out var viaValueLocal)
                        || !TryTakeLane(
                            (partSlot, partOffset),
                            index,
                            part.Type,
                            SameBlockSlots(viaValueLocal, slots),
                            unique,
                            tempConsumed,
                            tempUsed,
                            out var lane,
                            part.AccessWidth))
                    {
                        directOrigins.Add(origin);
                        continue;
                    }

                    if (agreedLane is null)
                    {
                        agreedLane = lane;
                    }
                    else if (!SameSpillValue(agreedLane, lane))
                    {
                        allAgreed = false;
                        break;
                    }
                }

                if (allAgreed
                    && agreedLane is not null
                    && directOrigins.All(direct => MatchesForwardedLane(direct, agreedLane, index, definitions)))
                {
                    consumedUnique.UnionWith(tempConsumed);
                    usedSameBlock.UnionWith(tempUsed);
                    return agreedLane;
                }
            }

            // compound_part(sp, i)：底座就是帧指针，没有中间的 load.compound。
            // 下标 0 以前先对底座做 TryReload，帧分配不是 load，整句被丢掉；
            // 下标 1 才能走到按槽取 lane。两边都要认 (sp, 0) 上溅进去的 SIMD。
            if (part.Arguments[0] is SemanticExpression.Local frame
                && TryTakeLane(
                    (frame.Id, 0),
                    index,
                    part.Type,
                    slots,
                    unique,
                    consumedUnique,
                    usedSameBlock,
                    out var fromFrame))
            {
                return fromFrame;
            }

            if (index == 0)
            {
                return TryReload(
                    part.Arguments[0],
                    slots,
                    unique,
                    consumedUnique,
                    usedSameBlock,
                    definitions,
                    assignments);
            }
        }

        // 宽读跨越多槽并已登记进 t_tokenLanes（如 `ldp d11, d10, [sp]` 读取相邻 cos/sin）时，
        // 绝不能把整颗 load.compound 令牌退化成偏移 0 的单个标量，否则 `load.compound_part(token, 1)` 会孤立成 `load.compound_part(cos, 1)`。
        if (expression is SemanticExpression.Local spannedToken
            && t_tokenLanes is { } knownSpanned
            && knownSpanned.ContainsKey(spannedToken.Id))
        {
            return null;
        }

        var exprOrigins = Origins(expression, definitions, assignments).ToList();
        if (exprOrigins.Count == 1)
        {
            return TryResolveOriginReload(
                exprOrigins[0],
                expression.Type,
                slots,
                unique,
                consumedUnique,
                usedSameBlock,
                definitions);
        }

        if (exprOrigins.Count > 1)
        {
            // 多定义局部：所有来路必须一致（全部重读到同一个值，或未读栈的分支直接赋值了同一个值）。
            var tempConsumed = new HashSet<(int Local, long Offset)>();
            var tempUsed = new HashSet<(int Local, long Offset)>();
            SemanticExpression? agreed = null;
            var anyReloaded = false;
            var directOrigins = new List<SemanticExpression>();
            foreach (var origin in exprOrigins)
            {
                var resolved = TryResolveOriginReload(
                    origin,
                    expression.Type,
                    slots,
                    unique,
                    tempConsumed,
                    tempUsed,
                    definitions);
                if (resolved is null)
                {
                    directOrigins.Add(origin);
                    continue;
                }

                anyReloaded = true;
                if (agreed is null)
                {
                    agreed = resolved;
                }
                else if (!SameSpillValue(agreed, resolved))
                {
                    return null;
                }
            }

            if (anyReloaded
                && agreed is not null
                && directOrigins.All(direct => SameOriginValue(direct, agreed, definitions)))
            {
                consumedUnique.UnionWith(tempConsumed);
                usedSameBlock.UnionWith(tempUsed);
                return agreed;
            }
        }

        return null;
    }

    private static bool MatchesForwardedLane(
        SemanticExpression direct,
        SemanticExpression agreedLane,
        long index,
        IReadOnlyDictionary<int, SemanticExpression> definitions) =>
        SameOriginValue(direct, agreedLane, definitions)
        || agreedLane is SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.compound_part",
                Arguments: [var agreedBase, var laneArg]
            }
            && TryConstant(laneArg, out var laneIndex)
            && laneIndex == index
            && SameOriginValue(direct, agreedBase, definitions);

    private static bool SameOriginValue(
        SemanticExpression direct,
        SemanticExpression forwarded,
        IReadOnlyDictionary<int, SemanticExpression> definitions) =>
        SameSpillValue(direct, forwarded)
        || forwarded is SemanticExpression.Local forwardedLocal
            && definitions.TryGetValue(forwardedLocal.Id, out var forwardedDef)
            && (SameSpillValue(direct, forwardedDef)
                || SameSlotRead(direct, forwardedDef, definitions))
        || direct is SemanticExpression.Local directLocal
            && definitions.TryGetValue(directLocal.Id, out var directDef)
            && (SameSpillValue(directDef, forwarded)
                || SameSlotRead(directDef, forwarded, definitions));

    private static bool SameSlotRead(
        SemanticExpression left,
        SemanticExpression right,
        IReadOnlyDictionary<int, SemanticExpression> definitions) =>
        TryLoadLocation(left, definitions, out var leftSlot, out var leftOffset)
        && TryLoadLocation(right, definitions, out var rightSlot, out var rightOffset)
        && leftSlot == rightSlot
        && leftOffset == rightOffset;

    private SemanticExpression? TryResolveOriginReload(
        SemanticExpression origin,
        TypeConstraint expressionType,
        IReadOnlyDictionary<(int Local, long Offset), SemanticExpression> slots,
        IReadOnlyDictionary<(int Local, long Offset), SemanticExpression> unique,
        HashSet<(int Local, long Offset)> consumedUnique,
        HashSet<(int Local, long Offset)> usedSameBlock,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (IsWholeReadOfPiecewiseLocal(origin, definitions, out var wholeType, out var wholeSize)
            && TryLoadLocation(origin, definitions, out var pieceSlot, out var pieceOffset, out var pieceVia)
            && PeekSlot((pieceSlot, pieceOffset), SameBlockSlots(pieceVia, slots), unique, out var piece)
            && !IsWholeValueOf(piece, wholeType)
            && (StoredWidth(pieceSlot, pieceOffset) ?? ScalarRegisterWidth(piece.Type)) is { } pieceWidth
            && pieceWidth < wholeSize)
        {
            return null;
        }

        if (TryLoadLocation(origin, definitions, out var slotId, out var offset, out var viaValueLocal)
            && PeekSlot(
                (slotId, offset),
                SameBlockSlots(viaValueLocal, slots),
                unique,
                out var peeked)
            && IsWideCompoundLoad(origin, definitions)
            && (KnownWidth(peeked) is { } peekedWidth && peekedWidth < CompoundLoadWidth(origin, definitions)
                || IsNarrowScalar(peeked)
                    && (HasNeighborSpill((slotId, offset), 4, SameBlockSlots(viaValueLocal, slots), unique)
                        || HasNeighborSpill((slotId, offset), 8, SameBlockSlots(viaValueLocal, slots), unique)
                        || WrittenWithin((slotId, offset), CompoundLoadWidth(origin, definitions)))
                || SpansAnotherSpill(
                    peeked,
                    (slotId, offset),
                    CompoundLoadWidth(origin, definitions),
                    SameBlockSlots(viaValueLocal, slots),
                    unique)))
        {
            // ldp 是 8 字节。低地址那条 str s 只有 4 字节，紧挨着还有一路
            // （center.z 旁边的 up.z）。把整次 ldp 收成低地址的标量，高地址就丢了。
            // 旁边没有另一路时，这一槽就是整颗 lane（q 寄存器里的 splat），仍然可以收。
            return null;
        }

        // 普通读同理，读宽取自指令本身：`ldr x1, [sp]` 读 8 字节，[sp] 上只写过 4 字节的 id、[sp+4] 还写过 score
        // （TournamentPlayer 两个 int 拼成一颗 x 寄存器再 `stp x1, x21` 写进元素）。SSA 把这颗 x1 定成 i32 时，
        // 按类型看只读 4 字节，收成 id 那次写，score 就丢了。读宽里还有别的写才挡；类型说不清的单次写不挡。
        // 来的是定义为这次读的局部时（`ldr x9, [sp, #0x88]` 再 `str x9` 转手），读宽同样取自那条指令：sa BaseScriptState 的
        // Ray 整颗拷贝把 direction 的 y、z 装进一颗 x9，以前只收了 y 那次写，z 的那一路成了 y。
        if (DefiningRead(origin, definitions) is { AccessWidth: > 4 and var readWidth } wideRead
            && IsLoad(wideRead.Name)
            && TryLoadLocation(origin, definitions, out slotId, out offset, out viaValueLocal)
            && PeekSlot((slotId, offset), SameBlockSlots(viaValueLocal, slots), unique, out var lowWrite)
            && SpansAnotherSpill(lowWrite, (slotId, offset), readWidth, SameBlockSlots(viaValueLocal, slots), unique))
        {
            return null;
        }

        // 读比槽里那颗值类型值窄、又比一格寄存器窄（`stp w1, w0` 溅出两颗 4 字节 Range 之后 `ldrsh x8, [sp, #108]` 只读头 2 字节）：
        // 读到的是它开头那个同宽的字段；对不上字段就不前递。得在取走槽之前判，取了不用会把那次写当用掉删掉。
        // 整格（8 字节）的读是寄存器 lane（按引用传 24 字节 SoundId 前 `ldp` 搬它的副本）：按宽读收窄的约定仍是那颗值，照下面整颗前递。
        if (TryLoadLocation(origin, definitions, out slotId, out offset, out viaValueLocal)
            && DefiningRead(origin, definitions) is { AccessWidth: > 0 and < RegisterLanes.LaneBytes and var narrowWidth } narrowRead
            && IsLoad(narrowRead.Name)
            && PeekSlot((slotId, offset), SameBlockSlots(viaValueLocal, slots), unique, out var wider)
            && wider.Type is TypeConstraint.ManagedValue { Type: var widerType }
            && t_lookup?.UnboxedInstanceSize(widerType) is int widerBytes
            && narrowWidth < widerBytes)
        {
            if (LeadingField(wider, widerType, narrowWidth) is { } narrowed
                && TryTakeSlot((slotId, offset), SameBlockSlots(viaValueLocal, slots), unique, consumedUnique, usedSameBlock, out _))
            {
                return narrowed;
            }

            return null;
        }

        // 槽里是只被整颗写过的值类型局部（见 WholeStoredLocals），这次宽读比它窄：读到的是它开头一截，不前递，留给帧变量恢复按字节接
        // （Newtonsoft JsonWriter.WriteValue：24 字节 Nullable<DateTimeOffset> 构造后整颗写回，`ldr q0` + `ldr x8` 两段拷去实参区）。
        if (TryLoadLocation(origin, definitions, out slotId, out offset, out viaValueLocal)
            && IsWideCompoundLoad(origin, definitions)
            && PeekSlot((slotId, offset), SameBlockSlots(viaValueLocal, slots), unique, out var wholeHeld)
            && wholeHeld is SemanticExpression.Local { Type: TypeConstraint.ManagedValue { Type: var heldType } } heldLocal
            && t_wholeStoredLocals?.Contains(heldLocal.Id) == true
            && t_lookup?.UnboxedInstanceSize(heldType) is int heldBytes
            && CompoundLoadWidth(origin, definitions) < heldBytes)
        {
            return null;
        }

        if (TryLoadLocation(origin, definitions, out slotId, out offset, out viaValueLocal)
            && TryTakeSlot(
                (slotId, offset),
                SameBlockSlots(viaValueLocal, slots),
                unique,
                consumedUnique,
                usedSameBlock,
                out var value))
        {
            // ldr q / ldur q 是 16 字节。目的寄存器若刚当过 s0，SSA 会把它定成 f32，
            // 使用点看到的是那个 f32 局部，但不能因此收成 lane 0——后面紧挨着的两个 int 还在这颗值外面。
            return IsWideCompoundLoad(origin, definitions)
                ? value
                : FloatLaneOfAggregate(value, expressionType);
        }

        // 槽内 lane 只认 4 字节的标量读（`ldr s`）：q / d / ldp 的宽读（`load.compound`）落在别的写的后半截，
        // 读的是另外一段内存（sret 结果、另一颗溢出），不是那颗值里的一条 float。
        if (TryLoadLocation(origin, definitions, out slotId, out offset, out viaValueLocal)
            && !IsWideCompoundLoad(origin, definitions)
            && TryTakeInterior(
                slotId,
                offset,
                expressionType,
                SameBlockSlots(viaValueLocal, slots),
                unique,
                consumedUnique,
                usedSameBlock,
                out var interior))
        {
            return interior;
        }

        return null;
    }

    /// <summary>
    /// <c>ldr s, [sp, #off+4]</c> 是溅进去的 HFA / xy 对的下一个 float lane，
    /// 不是另一槽。按 4 字节往回找到那次写入再取 lane。
    /// </summary>
    private bool TryTakeInterior(
        int local,
        long offset,
        TypeConstraint loaded,
        IReadOnlyDictionary<(int Local, long Offset), SemanticExpression> slots,
        IReadOnlyDictionary<(int Local, long Offset), SemanticExpression> unique,
        HashSet<(int Local, long Offset)> consumedUnique,
        HashSet<(int Local, long Offset)> usedSameBlock,
        out SemanticExpression value)
    {
        value = default!;
        if (loaded is not (TypeConstraint.Float { Width: <= 32 } or TypeConstraint.Unknown))
        {
            return false;
        }

        if (t_writtenOffsets is { } allWritten && allWritten.Contains((local, offset)))
        {
            return false;
        }

        for (var delta = 4L; delta <= 12L; delta += 4L)
        {
            if (offset < delta)
            {
                break;
            }

            if (WrittenWithin((local, offset - delta), delta + 4)
                || !TryTakeSlot(
                    (local, offset - delta),
                    slots,
                    unique,
                    consumedUnique,
                    usedSameBlock,
                    out var stored)
                || !IsInteriorAggregate(stored)
                || KnownWidth(stored) is { } storedWidth && storedWidth < delta + 4)
            {
                continue;
            }

            value = ExtractFloatLane(stored, delta / 4L);
            return true;
        }

        return false;
    }

    private static bool IsInteriorAggregate(SemanticExpression stored) =>
        IsPackedSimdValue(stored)
        || stored.Type is TypeConstraint.ManagedValue
        {
            Type.Name: "Vector2" or "Vector3" or "Vector4" or "Quaternion"
        };

    private static bool TryLoadLocation(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out int local,
        out long offset) =>
        TryLoadLocation(expression, definitions, out local, out offset, out _);

    private static bool TryLoadLocation(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out int local,
        out long offset,
        out bool viaValueLocal)
    {
        local = 0;
        offset = 0;
        viaValueLocal = false;
        var current = expression;
        var extra = 0L;
        var peeled = false;
        for (var depth = 0; depth < 8; depth++)
        {
            if (current is SemanticExpression.Local named
                && definitions.TryGetValue(named.Id, out var definition))
            {
                if (!IsFrameAllocation(named, definitions))
                {
                    viaValueLocal = true;
                }

                current = definition;
                continue;
            }

            // ldp 拆成 compound_part(load.compound(sp), 0/1)：下标 0 总是同一槽；
            // 下标 1 在不是 float32 lane 时、或底座就是 load.compound 时，是相邻那颗寄存器。
            if (current is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.compound_part",
                    Arguments.Length: 2
                } part
                && TryConstant(part.Arguments[1], out var index)
                && index >= 0)
            {
                var pairSplit = index == 0
                    || part.Type is not TypeConstraint.Float { Width: 32 }
                    || IsPairedCompoundLoad(part.Arguments[0], definitions);
                if (pairSplit)
                {
                // lane 宽记在指令上（`ldp x0, x8` 每路 8 字节）就按它走：类型未知时按类型猜的 16 字节（q）跳过紧挨着的那格，落到后面
                // 另一颗值的槽上（g2 Extensions.ToBigInteger 里 tmp 的第二格读成了循环末尾写回 sp+16 的累加结果，那次写还被当成用掉删了）。
                var stride = part.AccessWidth > 0 ? part.AccessWidth : PairLaneStride(part.Type);
                extra += index * stride;
                    current = part.Arguments[0];
                    peeled = true;
                    continue;
                }
            }

            break;
        }

        if (peeled && current is SemanticExpression.Local frame)
        {
            local = frame.Id;
            offset = extra;
            return true;
        }

        if (current is not SemanticExpression.RuntimeIntrinsic intrinsic
            || !IsLoad(intrinsic.Name)
            || intrinsic.Arguments.Length < 1
            || intrinsic.Arguments[0] is not SemanticExpression.Local slot)
        {
            return false;
        }

        // `addr = sp + 272; load.unknown(addr)` 和 `load.unknown(sp, 272)` 是同一槽。
        // 清理代码把地址先算进寄存器，再按那枚指针把溅出去的引用读回来。
        if (definitions.TryGetValue(slot.Id, out var address)
            && TryFramePlus(address, definitions, out var frameLocal, out var displaced))
        {
            local = frameLocal;
            offset = displaced + extra;
            if (intrinsic.Arguments.Length >= 2)
            {
                if (!TryConstant(intrinsic.Arguments[1], out var more))
                {
                    return false;
                }

                offset += more;
            }

            return true;
        }

        if (intrinsic.Arguments.Length >= 2 && !TryConstant(intrinsic.Arguments[1], out offset))
        {
            return false;
        }

        local = slot.Id;
        offset += extra;
        return true;
    }

    private static bool TryFramePlus(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out int local,
        out long offset)
    {
        local = 0;
        offset = 0;
        SemanticExpression left;
        SemanticExpression right;
        switch (expression)
        {
            case SemanticExpression.Binary { Operator: "+", Left: var binaryLeft, Right: var binaryRight }:
                left = binaryLeft;
                right = binaryRight;
                break;
            case SemanticExpression.RuntimeIntrinsic
            {
                Name: "ptr.add" or "arm64.add",
                Arguments: [var addLeft, var addRight]
            }:
                left = addLeft;
                right = addRight;
                break;
            default:
                return false;
        }

        if (left is SemanticExpression.Local frame
            && TryConstant(right, out offset)
            && IsFrameBase(frame, definitions))
        {
            local = frame.Id;
            return true;
        }

        if (right is SemanticExpression.Local other
            && TryConstant(left, out offset)
            && IsFrameBase(other, definitions))
        {
            local = other.Id;
            return true;
        }

        return false;
    }

    private static bool IsFrameBase(
        SemanticExpression.Local local,
        IReadOnlyDictionary<int, SemanticExpression> definitions) =>
        string.Equals(local.PreferredName, "sp", StringComparison.Ordinal)
        || IsFrameAllocation(local, definitions);

    private static bool IsPairedCompoundLoad(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var current = expression;
        for (var depth = 0; depth < 4; depth++)
        {
            if (current is SemanticExpression.Local named
                && definitions.TryGetValue(named.Id, out var definition))
            {
                current = definition;
                continue;
            }

            break;
        }

        return current is SemanticExpression.RuntimeIntrinsic { Name: "load.compound" };
    }

    /// <summary>
    /// <c>load.compound_part</c> 的下标有两种含义，用被溅进去的值的宽度区分：
    /// SIMD 寄存器（d/q）上的 <c>v6.s[1]</c> 是那一颗寄存器里的 float lane；
    /// <c>stp</c> 两路 float / 两颗四元数的下标 1 才是相邻那一槽。
    /// </summary>
    private static bool TryTakeLane(
        (int Local, long Offset) slot,
        long index,
        TypeConstraint partType,
        IReadOnlyDictionary<(int Local, long Offset), SemanticExpression> slots,
        IReadOnlyDictionary<(int Local, long Offset), SemanticExpression> unique,
        HashSet<(int Local, long Offset)> consumedUnique,
        HashSet<(int Local, long Offset)> usedSameBlock,
        out SemanticExpression value,
        int laneWidth = 0)
    {
        SemanticExpression? stored = null;
        var hasStored = TryTakeSlot(slot, slots, unique, consumedUnique, usedSameBlock, out stored);
        if (hasStored
            && partType is TypeConstraint.Float { Width: 32 }
            && IsPackedSimdValue(stored))
        {
            value = ExtractFloatLane(stored, index);
            return true;
        }

        if (index == 0)
        {
            // 读的是一条 4 字节的 float lane（`fdiv v0.4s` 拆开后的第 0 路），槽里却是一颗广播（`str q0` 溅出的 `new Vector4(3f, …)`）：
            // 读到的是那个标量，和 1–3 路一样按 lane 取（槽里是 d/q 寄存器值时上面已经这样取）。
            // 只认各分量相同的广播：lane 宽没记时 v 寄存器上的 f32 只是首 lane 的标注，槽里是一颗普通的值类型（g2 RopeVisual.BuildTubeMesh 的
            // worldToLocalMatrix）时这一路可能是整颗寄存器，取成 m00 之后后面按 lane 读写成 `m00.y`。
            value = hasStored && laneWidth is 0 or 4 && partType is TypeConstraint.Float { Width: 32 } && IsSplat(stored!)
                ? ExtractFloatLane(stored!, 0)
                : stored!;
            return hasStored;
        }

        // lane 宽度记在指令上（ldp w 每路 4 字节）：寄存器在 SSA 里的类型（w9 也叫 x9、定成 i64）不算数。
        if (laneWidth > 0)
        {
            return TryTakeSlot(
                (slot.Local, slot.Offset + index * laneWidth),
                slots,
                unique,
                consumedUnique,
                usedSameBlock,
                out value);
        }

        if (hasStored
            && TryPairStride(stored!, stored!, out var stride)
            && stride > 0
            && TryTakeSlot(
                (slot.Local, slot.Offset + index * stride),
                slots,
                unique,
                consumedUnique,
                usedSameBlock,
                out value))
        {
            return true;
        }

        foreach (var width in PairLaneWidths(partType))
        {
            if (TryTakeSlot(
                (slot.Local, slot.Offset + index * width),
                slots,
                unique,
                consumedUnique,
                usedSameBlock,
                out value))
            {
                return true;
            }
        }

        value = default!;
        return false;
    }

    /// <summary>
    /// <c>ldp w</c> 第二路只隔 4 字节。<c>ldp x</c> / <c>ldp d</c> 隔 8，<c>ldp q</c> 隔 16。
    /// 类型未知时三种都试；已经是 32 位整数就只认 4，避免把旁边那颗 q 溅出当成这一路。
    /// </summary>
    private static long PairLaneStride(TypeConstraint partType) =>
        partType switch
        {
            // ldp s 第二路只隔 4 字节。以前漏了 f32，未知类型的 16 字节步长会跳到更远的槽。
            TypeConstraint.Float { Width: 32 } or TypeConstraint.Integer { Width: 32 } => 4L,
            TypeConstraint.Float { Width: 64 } => 8L,
            TypeConstraint.Integer { Width: var bits } when bits is 8 or 16 or 64 => bits / 8L,
            TypeConstraint.ManagedReference or TypeConstraint.ManagedByRef or TypeConstraint.NativePointer => 8L,
            _ => 16L
        };

    private static long[] PairLaneWidths(TypeConstraint partType) =>
        partType switch
        {
            TypeConstraint.Integer { Width: 32 } or TypeConstraint.Float { Width: 32 } => [4L],
            TypeConstraint.Integer { Width: 64 }
                or TypeConstraint.Float { Width: 64 }
                or TypeConstraint.ManagedReference
                or TypeConstraint.ManagedByRef
                or TypeConstraint.NativePointer => [8L],
            _ => [4L, 8L, 16L]
        };

    /// <summary>
    /// 溅进槽里的是不是一颗打包的 SIMD 值（d/q 寄存器、compound 载入）。类型未知本身不够：
    /// <c>str x20, [sp]</c> 存的 x20 也是 Unknown，它只有 8 字节，<c>ldr x0, [sp, #8]</c> 读的是下一格，
    /// 不是它的第 2 个 lane。通用寄存器（x/w）里的值、8 字节的标量载入一律不算。
    /// </summary>
    private static bool IsPackedSimdValue(SemanticExpression expression) =>
        (expression.Type is TypeConstraint.Unknown or TypeConstraint.Float { Width: >= 64 })
        && !IsGeneralRegisterValue(expression);

    private static bool IsGeneralRegisterValue(SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.Local { PreferredName: { Length: >= 2 } name } =>
                name[0] is 'x' or 'w' && char.IsDigit(name[1]),
            SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" } => true,
            _ => false
        };

    private static SemanticExpression ExtractFloatLane(SemanticExpression value, long index)
    {
        if (index == 0 && value.Type is TypeConstraint.Float { Width: 32 })
        {
            return value;
        }

        var evidence = value.Evidence;
        var lane = new SemanticExpression.Constant(
            index,
            new TypeConstraint.Integer(32, Signedness.Signed, evidence),
            evidence);
        return new SemanticExpression.RuntimeIntrinsic(
            "load.compound_part",
            [value, lane],
            new TypeConstraint.Float(32, evidence),
            evidence);
    }

    /// <summary>
    /// 大值类型按 AAPCS64 用指针传参：实参寄存器里是帧地址，槽里是刚从
    /// <c>arr[i, j]</c> 拆出来的几段。源码是那颗元素，不是 <c>default</c>。
    /// 只认值类型形参；<c>ref</c> 仍要地址。对不上同一颗元素就不换。
    /// </summary>
    private ImmutableArray<SemanticExpression> RewriteCallArguments(
        SemanticExpression.Call call,
        IReadOnlyDictionary<(int Local, long Offset), SemanticExpression> slots,
        IReadOnlyDictionary<(int Local, long Offset), SemanticExpression> unique,
        HashSet<(int Local, long Offset)> consumedUnique,
        HashSet<(int Local, long Offset)> usedSameBlock,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, ImmutableArray<SemanticExpression>> assignments,
        ref int folded)
    {
        if (call.Arguments.IsDefaultOrEmpty)
        {
            return call.Arguments;
        }

        var builder = call.Arguments.ToBuilder();
        for (var index = 0; index < builder.Count; index++)
        {
            if (AcceptsValueType(call, index)
                && builder[index] is SemanticExpression.Local local
                && TryAssembledElement(local.Id, slots, definitions, usedSameBlock, out var element))
            {
                folded++;
                builder[index] = element;
                continue;
            }

            // 栈指针交给按值的结构体形参：AAPCS64 把超过 16 字节的值类型按副本地址传（ObscuredFloat 的 `op_Implicit(sp)`，副本在 [sp]），
            // 这里的 sp 就是 [sp] 那一格里的值。别处的裸栈指针是帧地址（Rewrite 里排除），只有这个位置换。
            if (AcceptsValueType(call, index)
                && builder[index] is SemanticExpression.Local { PreferredName: "sp" or "wsp" or "fp" or "x29" } stack
                && !KeepsAddress(stack, definitions)
                && !IsLowPieceOfPiecewiseLocal(stack, slots, unique)
                && TryTakeSlot((stack.Id, 0), slots, unique, consumedUnique, usedSameBlock, out var copied))
            {
                folded++;
                builder[index] = copied;
                continue;
            }

            builder[index] = Rewrite(
                builder[index],
                slots,
                unique,
                consumedUnique,
                usedSameBlock,
                definitions,
                assignments,
                address: false,
                ref folded);
        }

        return builder.ToImmutable();
    }

    private static bool AcceptsValueType(SemanticExpression.Call call, int index)
    {
        if (!call.ParameterTypes.IsDefaultOrEmpty
            && index < call.ParameterTypes.Length)
        {
            return call.ParameterTypes[index] is TypeConstraint.ManagedValue;
        }

        return call.DisplayName is "op_Implicit" or "op_Explicit" && call.Arguments.Length == 1;
    }

    private static bool TryAssembledElement(
        int local,
        IReadOnlyDictionary<(int Local, long Offset), SemanticExpression> slots,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        HashSet<(int Local, long Offset)> usedSameBlock,
        out SemanticExpression.ArrayElement element)
    {
        element = null!;
        SemanticExpression.ArrayElement? found = null;
        var matched = new List<(int Local, long Offset)>();
        var sawBase = false;
        foreach (var (slot, value) in slots)
        {
            if (slot.Local != local || ElementHost(value, definitions) is not { } host)
            {
                continue;
            }

            if (found is null)
            {
                found = host;
            }
            else if (!found.Equals(host))
            {
                return false;
            }

            matched.Add(slot);
            if (slot.Offset == 0)
            {
                sawBase = true;
            }
        }

        if (found is null || !sawBase)
        {
            return false;
        }

        foreach (var slot in matched)
        {
            usedSameBlock.Add(slot);
        }

        element = found;
        return true;
    }

    private static SemanticExpression.ArrayElement? ElementHost(
        SemanticExpression value,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var seen = new HashSet<int>();
        var current = value;
        for (var depth = 0; depth < 8; depth++)
        {
            if (current is SemanticExpression.Local local
                && seen.Add(local.Id)
                && definitions.TryGetValue(local.Id, out var defined))
            {
                current = defined;
                continue;
            }

            current = SemanticDefinitions.Deref(current, definitions);
            switch (current)
            {
                case SemanticExpression.ArrayElement { Type: TypeConstraint.ManagedValue } element:
                    return element;
                case SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.compound" or "load.compound_part",
                    Arguments: [var host, ..]
                }:
                    current = host;
                    continue;
                default:
                    return null;
            }
        }

        return null;
    }

    private static bool HasNeighborSpill(
        (int Local, long Offset) slot,
        long delta,
        IReadOnlyDictionary<(int Local, long Offset), SemanticExpression> slots,
        IReadOnlyDictionary<(int Local, long Offset), SemanticExpression> unique)
    {
        var neighbor = (slot.Local, slot.Offset + delta);
        if (slots.ContainsKey(neighbor))
        {
            return true;
        }

        // 过滤后的 unique 表会把占位写藏起来。邻槽只要被写过，ldp 就不能只收低地址。
        return unique is AvailableUniqueSpills available
            ? available.Occupies(neighbor)
            : unique.ContainsKey(neighbor);
    }

    private static bool PeekSlot(
        (int Local, long Offset) slot,
        IReadOnlyDictionary<(int Local, long Offset), SemanticExpression> slots,
        IReadOnlyDictionary<(int Local, long Offset), SemanticExpression> unique,
        out SemanticExpression value)
    {
        if (slots.TryGetValue(slot, out value!) && !IsZeroOrPlaceholder(value))
        {
            return true;
        }

        if (unique.TryGetValue(slot, out value!) && !IsZeroOrPlaceholder(value))
        {
            return true;
        }

        value = default!;
        return false;
    }

    private static bool TryTakeSlot(
        (int Local, long Offset) slot,
        IReadOnlyDictionary<(int Local, long Offset), SemanticExpression> slots,
        IReadOnlyDictionary<(int Local, long Offset), SemanticExpression> unique,
        HashSet<(int Local, long Offset)> consumedUnique,
        HashSet<(int Local, long Offset)> usedSameBlock,
        out SemanticExpression value)
    {
        if (slots.TryGetValue(slot, out value!))
        {
            if (!IsZeroOrPlaceholder(value))
            {
                usedSameBlock.Add(slot);
            }

            return !IsZeroOrPlaceholder(value);
        }

        if (!unique.TryGetValue(slot, out value!))
        {
            return false;
        }

        if (IsZeroOrPlaceholder(value))
        {
            return false;
        }

        consumedUnique.Add(slot);
        return true;
    }

    private static bool IsLoad(string name) =>
        name is "load.unknown" or "load.compound";

    /// <summary>经单赋值局部一路找到的那条指令（不剥 compound_part 的 lane）。</summary>
    /// <summary>值类型值开头、宽 <paramref name="width"/> 字节的那个字段（读宽对上字段宽才算）。</summary>
    private SemanticExpression.Field? LeadingField(SemanticExpression value, TypeKey type, int width) =>
        t_lookup?.ValueTypeInstanceFields(type) is { } fields
        && fields.Where(field => field.Offset == 0).ToList() is [var leading]
        && leading.Type switch
        {
            TypeConstraint.Integer { Width: 1 } => 1,
            TypeConstraint.Integer { Width: 8 or 16 or 32 or 64 } integer => integer.Width / 8,
            TypeConstraint.Float { Width: 32 or 64 } floating => floating.Width / 8,
            TypeConstraint.Enum { Underlying.Width: 8 or 16 or 32 or 64 } enumeration => enumeration.Underlying.Width / 8,
            TypeConstraint.ManagedReference or TypeConstraint.NativePointer => 8,
            _ => 0
        } == width
            ? new SemanticExpression.Field(leading.Key, value, false, leading.Type, value.Evidence)
            : null;

    private static SemanticExpression.RuntimeIntrinsic? DefiningRead(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var current = expression;
        for (var depth = 0;
             depth < 8 && current is SemanticExpression.Local local && definitions.TryGetValue(local.Id, out var definition);
             depth++)
        {
            current = definition;
        }

        return current as SemanticExpression.RuntimeIntrinsic;
    }

    /// <summary>
    /// <c>sp + 8</c> 仍是地址计算，不能把 <c>sp</c> 换成打进去的值。
    /// </summary>
    private static bool IsAddressOffset(
        SemanticExpression.Binary binary,
        IReadOnlyDictionary<(int Local, long Offset), SemanticExpression> slots) =>
        binary.Operator is "+" or "-"
        && (binary.Left is SemanticExpression.Local left && HasSlot(slots, left.Id)
            || binary.Right is SemanticExpression.Local right && HasSlot(slots, right.Id))
        && (binary.Left is SemanticExpression.Constant || binary.Right is SemanticExpression.Constant);

    private static bool HasSlot(
        IReadOnlyDictionary<(int Local, long Offset), SemanticExpression> slots,
        int local) =>
        slots.Keys.Any(slot => slot.Local == local);

    private static bool KeepsAddress(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions) =>
        expression is SemanticExpression.Local
        {
            Type: TypeConstraint.NativePointer
                or TypeConstraint.ManagedReference
                or TypeConstraint.ManagedByRef
        }
        || expression is SemanticExpression.Local frame
            && IsFrameAllocation(frame, definitions);

    /// <summary>
    /// post-index 的 <c>str xt, [xn], #imm</c> 降成
    /// <c>store_writeback(xn, imm)</c>。xn 是地址，不是刚写进去的值。
    /// </summary>
    private static bool IsPointerArithmetic(string name) =>
        name is "ptr.add" or "ptr.subtract" or "ptr.offset"
            or "arm64.store_writeback" or "arm64.address_writeback";

    private static bool SameSpillValue(SemanticExpression left, SemanticExpression right) =>
        FloatToIntSentinel.SameValue(left, right)
        || left is SemanticExpression.Local first
            && right is SemanticExpression.Local second
            && first.Id == second.Id;

    /// <summary>
    /// 值是从这个槽读回来的：第二次 <c>stp</c> 的源是中间那次 <c>ldp</c>。
    /// 槽里的程序值仍是第一次溅进去的那份（<paramref name="held"/>）。
    ///
    /// 语义 IR 不是 SSA：同一颗 SIMD 寄存器在未就绪路径上是 <c>ldp</c> 拆出的
    /// <c>compound_part</c>，在已就绪路径上是 sret 槽上的原值，两个赋值共用一个局部。
    /// 单一定义表会丢掉它，于是按每一次赋值看：每一处都得是这个槽的 reload，或者就是槽里那颗值。
    /// 只要有一处是别的（TextCore GenerateTextMesh：x22 一处是 <c>&amp;textInfo.textElementInfo</c>、一处是这一格的读回），
    /// 这次写就可能写进新值——以前「有一处是读回」就算，指针那次写被当成重溅，后面的读全接成了先前溅在同一格的 float（静默错码）。
    /// </summary>
    private static bool IsReloadOfSlot(
        SemanticExpression value,
        (int Local, long Offset) slot,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, ImmutableArray<SemanticExpression>> assignments,
        SemanticExpression? held,
        IReadOnlyDictionary<int, SemanticExpression>? assignedInBlock)
    {
        // 同一块里这次写之前就赋过：到达这次写的只有那一处。块里没赋过的才按这个局部的每一次赋值看。
        IEnumerable<SemanticExpression> origins = value is SemanticExpression.Local { Id: var id }
            && assignedInBlock is not null
            && assignedInBlock.TryGetValue(id, out var reaching)
                ? [reaching]
                : Origins(value, definitions, assignments);
        var reload = false;
        foreach (var origin in origins)
        {
            if (TryLoadLocation(origin, definitions, out var local, out var offset)
                && local == slot.Local
                && offset == slot.Offset)
            {
                reload = true;
            }
            else if (held is null || !SameSpillValue(origin, held))
            {
                return false;
            }
        }

        return reload;
    }

    /// <summary>
    /// 局部若有多个赋值（同一寄存器在不同路径上的定义），单一定义表没有它。
    /// 这时按「每一次赋值」去认 reload / 栈槽，而不是把整个局部当成未知。
    /// </summary>
    private static IEnumerable<SemanticExpression> Origins(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, ImmutableArray<SemanticExpression>> assignments)
    {
        if (expression is SemanticExpression.Local local
            && !definitions.ContainsKey(local.Id)
            && assignments.TryGetValue(local.Id, out var values)
            && values.Length > 0)
        {
            foreach (var value in values)
            {
                yield return value;
            }

            yield break;
        }

        yield return expression;
    }

    private static bool IsZeroOrPlaceholder(SemanticExpression expression) =>
        expression is SemanticExpression.Unknown
        || expression is SemanticExpression.Constant { Value: null or 0 or 0L or 0UL or 0f or 0d };

    private static bool TryConstant(SemanticExpression expression, out long value) =>
        SemanticConstants.TryInt64(expression, out value);

    /// <summary>
    /// 被 by-ref 交出去之后又读回来的栈局部。只挡住从交出位移起的后缀，
    /// 同一帧更低地址上的 callee-saved 溅写仍可 forward。
    /// </summary>
    /// <summary>
    /// 被调用方可能改写过的帧槽。按引用交出去的地址挡住从那个位移起的整个后缀（被调方
    /// 写多少不知道）；sret 结果槽只挡住 <c>[槽起点, 槽起点 + sizeof(T))</c>——被调方按 ABI
    /// 只写返回值那一段，同帧更高处的拷贝临时不受影响。
    /// </summary>
    private sealed class EscapedFrameSlots(
        HashSet<int> locals,
        Dictionary<int, long> suffixFrom,
        List<(int Local, long Start, long End)> ranges,
        List<(int Local, long Start, long End)>? stored = null)
    {
        /// <summary>地址被存进内存的那段：之后任何时候都可能经那根指针被读，上面的写都不是死写。</summary>
        public bool StoredAway((int Local, long Offset) slot) =>
            stored?.Any(range => range.Local == slot.Local && slot.Offset >= range.Start && slot.Offset < range.End) == true;

        public bool Blocks((int Local, long Offset) slot)
        {
            if (locals.Contains(slot.Local) && slot.Offset >= suffixFrom.GetValueOrDefault(slot.Local))
            {
                return true;
            }

            foreach (var (local, start, end) in ranges)
            {
                if (local == slot.Local && slot.Offset >= start && slot.Offset < end)
                {
                    return true;
                }
            }

            return false;
        }
    }
}
