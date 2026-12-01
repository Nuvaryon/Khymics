using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public sealed record InterfaceSlotPhiSplittingResult(SemanticMethod Method, int Split);

/// <summary>
/// clang 把几次带身份实参的运行时调用的尾巴合成一份（尾合并）：各臂只给身份实参赋值再汇合，汇合后只做一次。身份实参成了 φ，
/// C# 里写不出「对一个 φ 的类型拆箱、调一个 φ 的接口方法」，这次调用只能留成残留：
/// · 接口派发慢路径 <c>GetInterfaceInvokeDataFromVTable(obj, itf, slot)</c> 与随后经 VirtualInvokeData 的间接调用：
///   g3 WebRequest.OnAsyncOperationComplete 的 OnSuccess / OnError（槽号 0 / 1）；Newtonsoft DictionaryWrapper.Count 的三次 Count
///   （非泛型 ICollection 槽 1，IReadOnlyCollection&lt;T&gt; 与 ICollection&lt;T&gt; 槽 0，后两条先在上一层汇合）；Mirror SyncList.OnDeserializeDelta 经 invoker 的 Insert / set_Item。
/// · 分配、装箱、拆箱、类型检查的类实参：Newtonsoft EnumUtils.ToUInt64 的 <c>(char)value</c> 与 <c>(ushort)value</c> 都是 2 字节零扩展，
///   clang 让两臂各载入自己的类再汇合，element_class 检查、UnBox、读值只留一份。
///
/// 反过来做（尾复制）：对 helper 的每个局部实参，沿段内的拷贝链往上找到汇合块处的根局部，按汇合块的各前驱求它的到达值
/// （穿过拷贝、按路径）：各路都是 metadata 句柄（接口槽号是整数常量）且不全相同，就把汇合块到 helper 之后那一段按前驱各复制一份，
/// 前驱改跳到自己那一份，根局部在这一份里的唯一值（纯句柄 / 常量）代进去；一层不够，下一轮在那一份上再往上拆。
/// 段：汇合块往下到 helper 所在块，每块只从上一块跳来（条件分支的另一支出段也行：类型检查失败去抛异常的那条），段里对根局部只做拷贝；
/// helper 往下，接口派发延伸到第一次间接调用，别的延伸到读了段内结果的那几块（拆箱之后的读值）。
/// 汇合块的前驱不在段里，段里没有落地点，段内的边只有顺着往下那一条，每份不超过 <see cref="MaxRegionStatements"/> 条语句；
/// 方法里有认不出的间接分支（前驱不全）时不动。
/// 复制是精确的：每条路径上执行的语句和先后都不变，代进去的只是这条路径上根局部本来就有的值（句柄 / 常量，里面的局部都只赋值一次）。
/// 段里定义、只在段里读、每次读之前段里已经赋过的局部各份换新号；段外还读的局部保留原号（IR 不是 SSA：各份照原样赋同一个局部，
/// 段后读到的仍是这条路径上的那一次）。原来那一段没了来路，由可达性清掉；中间的块若还有别的来路（快路径、另一路尾合并进来的调用），原样留给它们。
/// </summary>
public static class InterfaceSlotPhiSplitting
{
    /// <summary>一份复制里最多这么多条语句：只复制派发 / 拆箱的尾巴，不复制大段代码。</summary>
    private const int MaxRegionStatements = 32;

    /// <summary>一个方法最多拆这么多处汇合。</summary>
    private const int MaxRounds = 12;

    public static InterfaceSlotPhiSplittingResult Apply(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        var current = method;
        var split = 0;
        while (split < MaxRounds && SplitOne(current) is { } next)
        {
            current = SemanticReachability.KeepReachable(next, new Dictionary<int, SemanticBlock>());
            split++;
        }

        return new InterfaceSlotPhiSplittingResult(current, split);
    }

    private static SemanticMethod? SplitOne(SemanticMethod method)
    {
        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var ids = blocks.Keys.ToHashSet();
        var jumps = new Dictionary<int, IReadOnlyList<int>>();
        foreach (var block in method.Blocks)
        {
            if (SemanticJumpTables.Targets(block, SemanticReachability.CurrentRegistry, ids) is not { } targets)
            {
                return null;
            }

            jumps[block.Id] = targets;
        }

        var predecessors = SemanticFlow.Predecessors(method, extra: block => jumps[block.Id]);
        var landingPads = method.Blocks
            .Where(block => !block.ExceptionSuccessors.IsDefaultOrEmpty)
            .SelectMany(block => block.ExceptionSuccessors)
            .ToHashSet();
        var single = SingleDefinitions(method);
        foreach (var slowBlock in method.Blocks)
        {
            if (landingPads.Contains(slowBlock.Id))
            {
                continue;
            }

            for (var helperIndex = 0; helperIndex < slowBlock.Statements.Length; helperIndex++)
            {
                if (Identity(slowBlock.Statements[helperIndex]) is not { Count: > 0 } identity)
                {
                    continue;
                }

                // 间接调用的目标：各臂各自取得的本机函数指针（icall 解析调用的结果、缓存槽的读）也算身份，见 Values。
                var indirectTarget = slowBlock.Statements[helperIndex] is SemanticStatement.Assign { Value: SemanticExpression.RuntimeIntrinsic { Name: "call.indirect" } }
                    or SemanticStatement.Expression { Value: SemanticExpression.RuntimeIntrinsic { Name: "call.indirect" } };
                foreach (var (argument, isSlot, isInterface) in identity)
                {
                    if (Line(slowBlock, helperIndex, argument, blocks, predecessors, landingPads) is not var (line, root))
                    {
                        continue;
                    }

                    var entries = predecessors[line[0].Id];
                    if (entries.Count < 2
                        || entries.Any(entry => blocks[entry].Statements.LastOrDefault() is not (SemanticStatement.Branch or SemanticStatement.ConditionalBranch)))
                    {
                        continue;
                    }

                    // 按前驱分开确实有用：每路的值都认得出，合起来不唯一，至少一路比合起来少。
                    var reaching = entries
                        .Select(entry => Values(root, isSlot, entry, blocks[entry].Statements.Length, blocks, predecessors, landingPads, single, 0, indirectTarget && !isSlot))
                        .ToList();
                    if (reaching.Any(values => values is null)
                        || reaching.SelectMany(values => values!.Keys).Distinct(StringComparer.Ordinal).Count() is var union && union < 2
                        || reaching.All(values => values!.Count == union)
                        || BoxedValueVariesWithinAnEntry(line, helperIndex, entries, blocks, predecessors)
                        || Region(line, slowBlock, helperIndex, isInterface, blocks, landingPads) is not { } region
                        || entries.Any(entry => region.Any(block => block.Id == entry)))
                    {
                        continue;
                    }

                    // 代进去的只能是纯值（句柄 / 槽号常数）：查找的结果是一次调用，代过去就多调一次。
                    var fixedValues = reaching
                        .Select(values => values!.Count == 1 && values.Values.First() is var only
                            && (HandleKey(only) is not null || SlotKey(only) is not null)
                            && SemanticExpressionWalk.All(only).OfType<SemanticExpression.Local>().All(local => single.ContainsKey(local.Id))
                                ? only
                                : null)
                        .ToList();
                    return Duplicate(method, blocks, region, entries, root, fixedValues);
                }
            }
        }

        return null;
    }

    /// <summary>
    /// 带身份实参的运行时调用：接口派发慢路径的接口与槽号；分配、装箱、拆箱、类型检查的局部实参（是不是句柄由到达值判，对象实参自然不算）。
    /// </summary>
    private static List<(SemanticExpression.Local Argument, bool IsSlot, bool IsInterface)>? Identity(SemanticStatement statement)
    {
        var helper = statement switch
        {
            SemanticStatement.Assign { Value: SemanticExpression.RuntimeIntrinsic intrinsic } => intrinsic,
            SemanticStatement.Expression { Value: SemanticExpression.RuntimeIntrinsic intrinsic } => intrinsic,
            _ => null
        };
        switch (helper)
        {
            case { Operation: RuntimeOperation.Interface, Arguments: [_, var itf, var slot] }:
                var identity = new List<(SemanticExpression.Local, bool, bool)>();
                if (itf is SemanticExpression.Local itfLocal)
                {
                    identity.Add((itfLocal, false, true));
                }

                if (slot is SemanticExpression.Local slotLocal)
                {
                    identity.Add((slotLocal, true, true));
                }

                return identity;
            case
            {
                Operation: RuntimeOperation.ObjectNew or RuntimeOperation.ArrayNew or RuntimeOperation.Box or RuntimeOperation.Unbox
                    or RuntimeOperation.IsInst or RuntimeOperation.CastClass,
                Arguments: var arguments
            }:
                return [.. arguments.OfType<SemanticExpression.Local>().Select(local => (local, false, false))];
            case { Name: "call.indirect", Operation: null, Arguments: [.., var target] }:
                // 间接调用的目标由哪几个局部算出（invoker 协议 `blr MethodInfo->invoker_method` 读的 x1）：各臂的 MethodInfo 不同，
                // 尾合并后目标就是 φ（Spine OrderedDictionary.set_Item 的 `values[index] = value` 与 `Add(key, value)`）。
                // 只看目标：实参里的 φ 句柄是数据（`F(c ? typeof(A) : typeof(B))`），调用本身是确定的，不拆。
                return [.. SemanticExpressionWalk.All(target).OfType<SemanticExpression.Local>()
                    .DistinctBy(local => local.Id)
                    .Select(local => (local, false, false))];
            default:
                return null;
        }
    }

    /// <summary>
    /// 从 helper 往上的直线段，与 <paramref name="argument"/> 在段首处的根局部：段内只经过它的拷贝（<c>x1 = x8</c>）；段内给它赋了别的值，
    /// 身份就在段里定了，返回 null。每块只从上一块跳来（条件分支的另一支出段也行），段首是第一个有多个前驱的块。
    /// </summary>
    private static (List<SemanticBlock> Line, int Root)? Line(
        SemanticBlock slowBlock,
        int helperIndex,
        SemanticExpression.Local argument,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, List<int>> predecessors,
        IReadOnlySet<int> landingPads)
    {
        var root = argument.Id;
        if (!FollowCopies(slowBlock.Statements, helperIndex, ref root))
        {
            return null;
        }

        var line = new List<SemanticBlock> { slowBlock };
        var top = slowBlock;
        while (predecessors.TryGetValue(top.Id, out var from)
            && from is [var only]
            && blocks.TryGetValue(only, out var above)
            && !landingPads.Contains(above.Id)
            && line.All(block => block.Id != above.Id)
            && above.Statements.LastOrDefault() switch
            {
                SemanticStatement.Branch { TargetBlock: var target } => target == top.Id,
                SemanticStatement.ConditionalBranch branch => branch.TrueBlock == top.Id || branch.FalseBlock == top.Id,
                _ => false
            })
        {
            if (!FollowCopies(above.Statements, above.Statements.Length, ref root))
            {
                return null;
            }

            line.Insert(0, above);
            top = above;
        }

        return landingPads.Contains(top.Id) ? null : (line, root);
    }

    /// <summary>从 <paramref name="end"/> 往前，把 <paramref name="root"/> 换成它拷自的局部；碰到给它赋别的值返回 false。</summary>
    private static bool FollowCopies(ImmutableArray<SemanticStatement> statements, int end, ref int root)
    {
        for (var index = end - 1; index >= 0; index--)
        {
            if (statements[index] is SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var target }, Value: var value }
                && target == root)
            {
                if (value is not SemanticExpression.Local source)
                {
                    return false;
                }

                root = source.Id;
            }
        }

        return true;
    }

    /// <summary>
    /// <paramref name="local"/> 在（块, 位置）处每条路径上的值：最近一次赋值是拷贝就从那次赋值处接着找被拷的局部；按 metadata 句柄名
    /// （槽号按整数常量）分组。有一路认不出、经过落地点、或走到入口都没赋过，返回 null。
    /// </summary>
    private static Dictionary<string, SemanticExpression>? Values(
        int local,
        bool isSlot,
        int blockId,
        int end,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, List<int>> predecessors,
        IReadOnlySet<int> landingPads,
        IReadOnlyDictionary<int, SemanticExpression> single,
        int depth,
        bool callSites = false)
    {
        if (depth > 8)
        {
            return null;
        }

        var values = new Dictionary<string, SemanticExpression>(StringComparer.Ordinal);
        var visited = new HashSet<int>();
        var pending = new Stack<(int Block, int End)>();
        pending.Push((blockId, end));
        while (pending.Count > 0)
        {
            var (id, limit) = pending.Pop();
            var statements = blocks[id].Statements;
            var assigned = false;
            for (var index = limit - 1; index >= 0; index--)
            {
                if (statements[index] is not SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var target }, Value: var value }
                    || target != local)
                {
                    continue;
                }

                assigned = true;
                if (value is SemanticExpression.Local source)
                {
                    if (Values(source.Id, isSlot, id, index, blocks, predecessors, landingPads, single, depth + 1, callSites) is not { } copied)
                    {
                        return null;
                    }

                    foreach (var (key, copiedValue) in copied)
                    {
                        values.TryAdd(key, copiedValue);
                    }
                }
                else if ((isSlot ? SlotKey(value) : HandleKey(value)) is { } key)
                {
                    values.TryAdd(key, value);
                }
                else if (!isSlot
                    && value is SemanticExpression.RuntimeIntrinsic lookup
                    && MethodInfoCallFolding.IsGenericVirtualLookup(lookup, single))
                {
                    // 泛型虚派发查出来的 MethodInfo（GetGenericVirtualMethod(vtable[M->slot].method, M)）：每一处查找各算一种身份——
                    // 几条臂各查一次再汇合，blr 只剩一次（MoreMountains GetReferenceHolder 五个 case 的 GetFeedbackOfType<T>）。
                    // 复制开之后每份只到达一处查找，派发按单赋值认得出。
                    values.TryAdd($"lookup@{id}:{index}", value);
                }
                else if (callSites
                    && value is SemanticExpression.RuntimeIntrinsic { Name: var produced }
                    && (produced.StartsWith(RuntimeStructureFolding.InternalCallPrefix, StringComparison.Ordinal) || produced == "call.unknown"))
                {
                    // 间接调用的目标在各臂各自取得：extern 方法（icall）的本机函数指针是解析调用的结果或缓存槽的读，签名相同的几个 extern 方法
                    // 的尾巴被并成一次 `blr`（UnityEngine Event.KeyboardEvent 里几十处 `evt.keyCode = …` / `evt.modifiers = …`）。每一处取得算一种身份；
                    // 不代入（解析调用代过去就多调一次），复制开之后每份的目标只有一个到达定义，icall 就认得出。
                    values.TryAdd(produced == "call.unknown" ? $"site@{id}:{index}" : produced, value);
                }
                else
                {
                    return null;
                }

                break;
            }

            if (assigned)
            {
                continue;
            }

            if (landingPads.Contains(id) || !predecessors.TryGetValue(id, out var from) || from.Count == 0)
            {
                return null;
            }

            foreach (var predecessor in from)
            {
                if (visited.Add(predecessor))
                {
                    pending.Push((predecessor, blocks[predecessor].Statements.Length));
                }
            }
        }

        return values;
    }

    /// <summary>
    /// 装箱的值在某条来路上仍是 φ（Newtonsoft JValue.Operation：四个十进制 case 各把结果写进 sp+8 再汇进同一条来路；IsoDateTimeConverter.ReadJson
    /// 各臂写进不同的格、地址也是 φ；JPath.TryParseValue 几个 case 把 false / true 写进 sp 再汇合）：按来路拆开的那一份里那一格仍装着好几条臂的值，
    /// 帧格成了几种类型共用（定成 BigInteger 再拿去装 Double），或读回被前递到更早的清零上（`new DateTimeOffset(dt)` 成了 `default(DateTimeOffset)`，静默错码），
    /// switch 也跟着散了。这种交给装箱折叠按臂连值带类一起分（ValueBoxFolding）。每条来路上值都唯一的照拆（ReflectionUtils.GetDefaultValue：
    /// 七个整数 case 共用一段 `store 0`，各来路只到达一处写）。
    /// 判据按值的到达定义：地址按每条来路上最近的那次赋值解成帧格，不止一格就是 φ；从来路往上找那一格最近的写（存储，或把那一格的地址交出去的调用——就地构造），
    /// 不止一处就是 φ。汇合之后、装箱之前段里自己写了那一格的，值在汇合后才定。说不清（走得太远）时按 φ 算，不拆。
    /// </summary>
    private static bool BoxedValueVariesWithinAnEntry(
        IReadOnlyList<SemanticBlock> line,
        int helperIndex,
        IReadOnlyList<int> entries,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, List<int>> predecessors)
    {
        var statement = line[^1].Statements[helperIndex];
        var helper = statement switch
        {
            SemanticStatement.Assign { Value: SemanticExpression.RuntimeIntrinsic intrinsic } => intrinsic,
            SemanticStatement.Expression { Value: SemanticExpression.RuntimeIntrinsic intrinsic } => intrinsic,
            _ => null
        };
        if (helper is not { Operation: RuntimeOperation.Box, Arguments: [_, var address, ..] })
        {
            return false;
        }

        foreach (var entry in entries)
        {
            var cells = address is SemanticExpression.Local { Id: var addressLocal }
                ? AddressCells(addressLocal, entry, blocks, predecessors)
                : FrameCell(address, null) is { } direct ? [direct] : null;
            if (cells is not { Count: 1 })
            {
                return cells is not { Count: 0 };
            }

            var cell = cells.First();
            var inLine = line.SelectMany((block, at) => at == line.Count - 1 ? block.Statements.Take(helperIndex) : block.Statements)
                .Any(written => WritesCell(written, cell));
            if (!inLine && ReachingWrites(cell, entry, blocks, predecessors) is not { Count: <= 1 })
            {
                return true;
            }
        }

        return false;
    }

    /// <summary>
    /// 地址局部在 <paramref name="entry"/> 末尾的值落在哪几格：每条路径上最近的赋值（拷贝接着追被拷的局部）；赋的不是「基址 + 常量」
    /// （帧基址 sp 自己在入口的定义）或走到入口都没赋过，局部本身就是基址、位移 0。走得太远说不清时为 null。
    /// </summary>
    private static HashSet<(int Base, long Offset)>? AddressCells(
        int local,
        int entry,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, List<int>> predecessors)
    {
        var cells = new HashSet<(int, long)>();
        var visited = new HashSet<(int Block, int Local)>();
        var pending = new Stack<(int Block, int End, int Local)>();
        if (!blocks.TryGetValue(entry, out var first))
        {
            return null;
        }

        pending.Push((entry, first.Statements.Length, local));
        while (pending.TryPop(out var item))
        {
            if (!visited.Add((item.Block, item.Local)))
            {
                continue;
            }

            if (visited.Count > 256 || !blocks.TryGetValue(item.Block, out var block))
            {
                return null;
            }

            var found = false;
            for (var index = item.End - 1; index >= 0; index--)
            {
                if (block.Statements[index] is SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var target }, Value: var value }
                    && target == item.Local)
                {
                    found = true;
                    if (value is SemanticExpression.Local source)
                    {
                        pending.Push((item.Block, index, source.Id));
                    }
                    else
                    {
                        cells.Add(FrameCell(value, null) ?? (item.Local, 0));
                    }

                    break;
                }
            }

            if (found)
            {
                continue;
            }

            if (!predecessors.TryGetValue(item.Block, out var from) || from.Count == 0)
            {
                cells.Add((item.Local, 0));
                continue;
            }

            foreach (var predecessor in from)
            {
                if (blocks.TryGetValue(predecessor, out var above))
                {
                    pending.Push((predecessor, above.Statements.Length, item.Local));
                }
            }
        }

        return cells;
    }

    /// <summary>从 <paramref name="entry"/> 末尾往上，每条路径上写 <paramref name="cell"/> 的最近一句（块, 下标）；走得太远说不清时为 null。</summary>
    private static HashSet<(int Block, int Index)>? ReachingWrites(
        (int Base, long Offset) cell,
        int entry,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, List<int>> predecessors)
    {
        var writes = new HashSet<(int, int)>();
        var visited = new HashSet<int>();
        var pending = new Stack<int>();
        pending.Push(entry);
        while (pending.TryPop(out var id))
        {
            if (!visited.Add(id))
            {
                continue;
            }

            if (visited.Count > 256 || !blocks.TryGetValue(id, out var block))
            {
                return null;
            }

            var found = false;
            for (var index = block.Statements.Length - 1; index >= 0 && !found; index--)
            {
                if (WritesCell(block.Statements[index], cell))
                {
                    writes.Add((id, index));
                    found = true;
                }
            }

            if (!found && predecessors.TryGetValue(id, out var from))
            {
                foreach (var predecessor in from)
                {
                    pending.Push(predecessor);
                }
            }
        }

        return writes;
    }

    /// <summary>写这一格：存到它的存储，或把它的地址交出去的调用（就地构造写的是 this 指向的那一格）。</summary>
    private static bool WritesCell(SemanticStatement statement, (int Base, long Offset) cell) =>
        statement is SemanticStatement.StoreIntrinsic store && StoredCell(store) == cell
        || SemanticExpressionWalk.Roots(statement).SelectMany(SemanticExpressionWalk.All).Any(node => node switch
        {
            SemanticExpression.Call call => (call.Receiver is { } receiver ? [receiver] : Array.Empty<SemanticExpression>())
                .Concat(call.Arguments)
                .Any(argument => FrameCell(argument, null) == cell),
            SemanticExpression.RuntimeIntrinsic { Name: var name, Operation: not RuntimeOperation.Box } intrinsic
                when name.StartsWith("call.", StringComparison.Ordinal) => intrinsic.Arguments.Any(argument => FrameCell(argument, null) == cell),
            _ => false
        });

    /// <summary>存储写到的帧格：末尾是常量位移时前一个是基址，否则末尾就是基址、位移 0（<c>store.unknown(v, sp)</c>）。</summary>
    private static (int Base, long Offset)? StoredCell(SemanticStatement.StoreIntrinsic store) =>
        store.Arguments switch
        {
            [_, .., var storeBase, var storeOffset] when SemanticConstants.TryInt64(storeOffset, out _) => FrameCell(storeBase, storeOffset),
            [_, .., var storeBase] => FrameCell(storeBase, null),
            _ => null
        };

    /// <summary>帧格：基址局部与常量位移（<c>8 + sp</c>，或存储的 base / offset 两个实参）。</summary>
    private static (int Base, long Offset)? FrameCell(SemanticExpression address, SemanticExpression? offset)
    {
        var displacement = 0L;
        if (offset is not null && !SemanticConstants.TryInt64(offset, out displacement))
        {
            return null;
        }

        return address switch
        {
            SemanticExpression.Local local => (local.Id, displacement),
            SemanticExpression.Binary { Operator: "+", Left: SemanticExpression.Local left, Right: var right }
                when SemanticConstants.TryInt64(right, out var added) => (left.Id, displacement + added),
            SemanticExpression.Binary { Operator: "+", Left: var left, Right: SemanticExpression.Local right }
                when SemanticConstants.TryInt64(left, out var added) => (right.Id, displacement + added),
            _ => null
        };
    }

    private static string? SlotKey(SemanticExpression value) =>
        SemanticConstants.TryInt64(value, out var slot) ? slot.ToString(System.Globalization.CultureInfo.InvariantCulture) : null;

    /// <summary>
    /// metadata 句柄（接口 / 类的 klass、方法的 MethodInfo……）：<c>metadata.*</c>，或对它零位移的搬运读（与虚分派认接口实参同一套）。
    /// 分组键是句柄的完整身份：名字里只有定义，同一个定义的不同实例（<c>List&lt;TKey&gt;.set_Item</c> 与 <c>List&lt;TValue&gt;.set_Item</c>）
    /// 靠 usage 实例与类型区分——按名字分组会把两路并成「唯一值」，代进去的是其中一路的句柄。
    /// </summary>
    private static string? HandleKey(SemanticExpression value)
    {
        for (var depth = 0; depth < 8; depth++)
        {
            switch (value)
            {
                case SemanticExpression.RuntimeIntrinsic { Name: var name } handle when name.StartsWith("metadata.", StringComparison.Ordinal):
                    return $"{name}|{(handle.UsageMethod is { } usage ? MethodIdentity(usage) : string.Empty)}|{OwnInstance(name, handle.Type)}";
                case SemanticExpression.RuntimeIntrinsic { Name: var moved, Arguments: [var source, .. var rest] }
                    when moved.StartsWith("load.", StringComparison.Ordinal)
                        && rest.All(offset => SemanticConstants.TryInt64(offset, out var displacement) && displacement == 0):
                    value = source;
                    continue;
                default:
                    return null;
            }
        }

        return null;
    }

    private static string MethodIdentity(MethodKey method) =>
        $"{KeyIdentity(method.DeclaringType)}::{method}<{string.Join(",", method.Arguments.Select(KeyIdentity))}>";

    /// <summary>
    /// 类型 usage 说的实例写在它的类型格里（<c>metadata.type:…List`1</c> 的 <c>ref List&lt;int&gt;</c>）。只认格里就是这个句柄自己的类型（全名对得上）：
    /// 局部定型的趟会把别的类型写到表达式上，那不是句柄的身份。方法 usage 的实例在 UsageMethod 上，不看类型格。
    /// </summary>
    private static string OwnInstance(string name, TypeConstraint type) => type switch
    {
        TypeConstraint.ManagedReference { Type: { IsConstructed: true } key } when name.EndsWith(":" + key.FullName, StringComparison.Ordinal) => KeyIdentity(key),
        TypeConstraint.ManagedValue { Type: { IsConstructed: true } key } when name.EndsWith(":" + key.FullName, StringComparison.Ordinal) => KeyIdentity(key),
        _ => string.Empty
    };

    private static string KeyIdentity(TypeKey key) =>
        key.Arguments.Length == 0 ? key.ToString() : $"{key}<{string.Join(",", key.Arguments.Select(KeyIdentity))}>";

    /// <summary>
    /// 要复制的那一段：直线段（汇合块到 helper 所在块），再往下——接口派发到第一次间接调用所在的块（含），别的到读了段内结果的那几块。
    /// 段里不重复经过同一块、语句不超过上限；段内的边只有顺着往下那一条（每块在段里的后继只能是下一块，最后一块不跳回段里）。
    /// </summary>
    private static List<SemanticBlock>? Region(
        List<SemanticBlock> line,
        SemanticBlock slowBlock,
        int helperIndex,
        bool isInterface,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlySet<int> landingPads)
    {
        var below = isInterface
            ? Chain(slowBlock, helperIndex, blocks, landingPads)
            : DataChain(line, slowBlock, blocks, landingPads);
        if (below is null)
        {
            return null;
        }

        var region = line.Concat(below.Skip(1)).ToList();
        var ids = region.Select(block => block.Id).ToHashSet();
        if (ids.Count != region.Count || region.Sum(block => block.Statements.Length) > MaxRegionStatements)
        {
            return null;
        }

        for (var index = 0; index < region.Count; index++)
        {
            foreach (var successor in SemanticReachability.Successors(region[index]))
            {
                if (ids.Contains(successor) && (index + 1 >= region.Count || successor != region[index + 1].Id))
                {
                    return null;
                }
            }
        }

        return region;
    }

    /// <summary>从慢路径块沿无条件跳转走到第一次间接调用所在的块（含）；中途没有落地点、不回到已走过的块。</summary>
    private static List<SemanticBlock>? Chain(
        SemanticBlock start,
        int helperIndex,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlySet<int> landingPads)
    {
        var chain = new List<SemanticBlock>();
        var current = start;
        var statements = 0;
        while (statements <= MaxRegionStatements)
        {
            if (chain.Any(block => block.Id == current.Id)
                || current.Id != start.Id && landingPads.Contains(current.Id))
            {
                return null;
            }

            chain.Add(current);
            statements += current.Statements.Length;
            var from = current.Id == start.Id ? helperIndex + 1 : 0;
            if (current.Statements.Skip(from).Any(IsIndirectCall))
            {
                return chain;
            }

            if (current.Statements is not [.., SemanticStatement.Branch { TargetBlock: var next }]
                || !blocks.TryGetValue(next, out var following))
            {
                return null;
            }

            current = following;
        }

        return null;
    }

    /// <summary>
    /// helper 所在块往下沿无条件跳转，经过只是跳转的块、或读了段内定义的局部的块（拆箱之后的读值）；碰到别的就停。末尾只是跳转的块不要。
    /// </summary>
    private static List<SemanticBlock> DataChain(
        List<SemanticBlock> line,
        SemanticBlock start,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlySet<int> landingPads)
    {
        var defined = line.SelectMany(block => block.Statements).Select(Target).OfType<SemanticExpression.Local>().Select(local => local.Id).ToHashSet();
        var chain = new List<SemanticBlock> { start };
        var statements = line.Sum(block => block.Statements.Length);
        var current = start;
        while (current.Statements is [.., SemanticStatement.Branch { TargetBlock: var next }]
            && blocks.TryGetValue(next, out var following)
            && !landingPads.Contains(following.Id)
            && line.All(block => block.Id != following.Id)
            && chain.All(block => block.Id != following.Id)
            && statements + following.Statements.Length <= MaxRegionStatements
            && (following.Statements is [SemanticStatement.Branch]
                || following.Statements.Any(statement => Reads(statement, Target(statement)).Any(defined.Contains))))
        {
            chain.Add(following);
            statements += following.Statements.Length;
            defined.UnionWith(following.Statements.Select(Target).OfType<SemanticExpression.Local>().Select(local => local.Id));
            current = following;
        }

        while (chain.Count > 1 && chain[^1].Statements is [SemanticStatement.Branch])
        {
            chain.RemoveAt(chain.Count - 1);
        }

        return chain;
    }

    /// <summary>按汇合块的每个前驱各复制一份这一段，前驱改跳到自己那一份；根局部在这一份里的唯一值代进去（它与段里拷自它的局部、被重新赋值之前的读）。</summary>
    private static SemanticMethod Duplicate(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyList<SemanticBlock> region,
        IReadOnlyList<int> entries,
        int root,
        IReadOnlyList<SemanticExpression?> fixedValues)
    {
        var internals = InternalLocals(method, region);
        var nextBlock = blocks.Keys.Max() + 1;
        var nextLocal = method.Blocks
            .SelectMany(block => block.Statements)
            .SelectMany(SemanticExpressionWalk.Roots)
            .SelectMany(SemanticExpressionWalk.All)
            .OfType<SemanticExpression.Local>()
            .Select(local => local.Id)
            .DefaultIfEmpty(0)
            .Max() + 1;
        var head = region[0].Id;
        var rewritten = new Dictionary<int, SemanticBlock>();
        var added = new List<SemanticBlock>();
        for (var entryIndex = 0; entryIndex < entries.Count; entryIndex++)
        {
            var entry = entries[entryIndex];
            var fixedValue = fixedValues[entryIndex];
            // 这一份里装着根局部那个值的局部：根本身，以及段里拷自它们的（拷贝链上的 x0 = x8）。被赋别的值之后就不再是。
            var aliases = fixedValue is null ? [] : new HashSet<int> { root };
            var blockIds = region.ToDictionary(block => block.Id, _ => nextBlock++);
            var locals = internals.ToDictionary(id => id, _ => nextLocal++);
            foreach (var block in region)
            {
                var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
                foreach (var statement in block.Statements)
                {
                    var mapped = aliases.Count > 0
                        ? SemanticExpressionMap.MapReads(
                            statement,
                            expression => expression is SemanticExpression.Local { Id: var id } && aliases.Contains(id) ? fixedValue! : expression)
                        : statement;
                    if (Target(statement) is { Id: var assigned })
                    {
                        if (statement is SemanticStatement.Assign { Value: SemanticExpression.Local { Id: var copied } } && aliases.Contains(copied))
                        {
                            aliases.Add(assigned);
                        }
                        else
                        {
                            aliases.Remove(assigned);
                        }
                    }

                    statements.Add(Retarget(
                        SemanticExpressionMap.Map(
                            mapped,
                            expression => expression is SemanticExpression.Local local && locals.TryGetValue(local.Id, out var renamed)
                                ? local with { Id = renamed }
                                : expression),
                        blockIds));
                }

                added.Add(new SemanticBlock(blockIds[block.Id], statements.MoveToImmutable(), block.ExceptionSuccessors));
            }

            var source = rewritten.GetValueOrDefault(entry, blocks[entry]);
            rewritten[entry] = new SemanticBlock(
                source.Id,
                source.Statements.SetItem(source.Statements.Length - 1, Retarget(source.Statements[^1], new Dictionary<int, int> { [head] = blockIds[head] })),
                source.ExceptionSuccessors);
        }

        var result = new SemanticMethod(method.Method, method.IsStatic, method.ReturnType, method.Parameters)
        {
            EntryBlockId = method.EntryBlockId
        };
        foreach (var block in method.Blocks)
        {
            result.AddBlock(rewritten.GetValueOrDefault(block.Id, block));
        }

        foreach (var block in added)
        {
            result.AddBlock(block);
        }

        foreach (var diagnostic in method.Diagnostics.Items)
        {
            result.Diagnostics.Add(diagnostic);
        }

        return result;
    }

    /// <summary>段里定义、只在段里读、段里每次读之前（按段内先后）已经赋过的局部：各份换新号，段外看不见。</summary>
    private static HashSet<int> InternalLocals(SemanticMethod method, IReadOnlyList<SemanticBlock> region)
    {
        var ids = region.Select(block => block.Id).ToHashSet();
        var defined = new HashSet<int>();
        var excluded = new HashSet<int>();
        foreach (var statement in region.SelectMany(block => block.Statements))
        {
            var target = Target(statement);
            excluded.UnionWith(Reads(statement, target).Where(id => !defined.Contains(id)));
            if (target is not null)
            {
                defined.Add(target.Id);
            }
        }

        foreach (var statement in method.Blocks.Where(block => !ids.Contains(block.Id)).SelectMany(block => block.Statements))
        {
            excluded.UnionWith(Reads(statement, Target(statement)));
        }

        defined.ExceptWith(excluded);
        return defined;
    }

    private static SemanticExpression.Local? Target(SemanticStatement statement) =>
        statement is SemanticStatement.Assign { Target: SemanticExpression.Local target } ? target : null;

    private static IEnumerable<int> Reads(SemanticStatement statement, SemanticExpression.Local? target) =>
        SemanticExpressionWalk.Roots(statement)
            .SelectMany(SemanticExpressionWalk.All)
            .OfType<SemanticExpression.Local>()
            .Where(local => !ReferenceEquals(local, target))
            .Select(local => local.Id);

    private static Dictionary<int, SemanticExpression> SingleDefinitions(SemanticMethod method)
    {
        var counts = new Dictionary<int, int>();
        var values = new Dictionary<int, SemanticExpression>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local local, Value: var value })
            {
                counts[local.Id] = counts.GetValueOrDefault(local.Id) + 1;
                values[local.Id] = value;
            }
        }

        return values.Where(pair => counts[pair.Key] == 1).ToDictionary(pair => pair.Key, pair => pair.Value);
    }

    private static bool IsIndirectCall(SemanticStatement statement) =>
        SemanticExpressionWalk.Roots(statement)
            .SelectMany(SemanticExpressionWalk.All)
            .Any(expression => expression is SemanticExpression.RuntimeIntrinsic { Name: "call.indirect" });

    private static SemanticStatement Retarget(SemanticStatement statement, IReadOnlyDictionary<int, int> blockIds) =>
        statement switch
        {
            SemanticStatement.Branch branch when blockIds.TryGetValue(branch.TargetBlock, out var target) =>
                branch with { TargetBlock = target },
            SemanticStatement.ConditionalBranch branch =>
                branch with
                {
                    TrueBlock = blockIds.GetValueOrDefault(branch.TrueBlock, branch.TrueBlock),
                    FalseBlock = blockIds.GetValueOrDefault(branch.FalseBlock, branch.FalseBlock)
                },
            _ => statement
        };
}
