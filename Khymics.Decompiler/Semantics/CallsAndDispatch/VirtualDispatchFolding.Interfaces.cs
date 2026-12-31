using System.Collections.Immutable;
using System.Runtime.CompilerServices;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Metadata;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Structuring;

namespace Khymics.Decompiler.Semantics;

public sealed partial class VirtualDispatchFolding
{

    /// <summary>
    /// 派发区域（读 klass 到 blr 之间）跳过时，入口块读 klass 之后的那一段里哪些语句得留下（按原来的次序，放到跳转之前）；留不住返回 null，这次不折。
    ///
    /// 能丢的只有派发协议自己的东西：没有副作用、折完之后又没人读的计算（klass、interfaceOffsets、槽号、vtable 项），和协议自己的查找调用
    /// （<see cref="IsDispatchLookup"/>）。区域里别的都是代码——编译器把什么都可能排进这一段：
    /// <list type="bullet">
    /// <item>实参的定义（clang 常把 <c>mov x20, "x"</c> 排在 klass 读后面），不留的话实参成了没赋过值的局部；</item>
    /// <item>后面还要读的值（<c>ldp q9, q1, [sp, #208]</c> 把一颗矩阵的两列读进 callee-saved 寄存器，调用之后才用：Cinemachine
    /// GetScreenSpaceGroupBoundingBox 里这几句连同整段一起丢了，矩阵的八个分量成了「未定义局部值」）——以前只留实参的定义；</item>
    /// <item>有副作用的语句（同臂的用户调用、未知调用）：以前结果不是实参的调用连同这一段一起丢了，是实参的整次不折。照原样留着。</item>
    /// </list>
    /// 「后面还读不读」按折完之后算：读它的语句自己在被跳过的那一段里的不算；blr 那一句只算折出来的调用用到的（目标指针、隐藏 MethodInfo 是协议）；
    /// 读它的是一句没有副作用的局部赋值、那颗局部折完之后又没人读的（从查找结果里取方法指针的那几句）也不算。
    /// 区域深处（不一定走到）的块里只能有协议：那里有代码、或者定义了后面要读的值，就不折。
    /// </summary>
    private static ImmutableArray<SemanticStatement>? ArgumentDefinitionsAfterKlassLoad(
        SemanticMethod method,
        SemanticBlock klassBlock,
        int klassLoadIndex,
        IReadOnlySet<int> region,
        int callBlock,
        int callIndex,
        int receiverKey,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, SemanticExpression> singleAssignments,
        IReadOnlyDictionary<int, ImmutableArray<SemanticExpression>>? assignments,
        IEnumerable<SemanticExpression> arguments)
    {
        var readers = ReadersOf(method);
        var callLocals = arguments.SelectMany(SemanticExpressionWalk.All).OfType<SemanticExpression.Local>().Select(local => local.Id).ToHashSet();
        var liveness = new Dictionary<int, bool>();
        bool Skipped(int block, int index) => region.Contains(block) && (block != klassBlock.Id || index >= klassLoadIndex);
        bool Live(int local)
        {
            if (liveness.TryGetValue(local, out var known))
            {
                return known;
            }

            // 环上的（互相只读对方的几颗局部）按没人读算。
            liveness[local] = false;
            foreach (var (block, index) in readers.Of(local))
            {
                if (Skipped(block, index))
                {
                    continue;
                }

                if (block == callBlock && index == callIndex)
                {
                    if (callLocals.Contains(local))
                    {
                        return liveness[local] = true;
                    }

                    continue;
                }

                if (blocks.TryGetValue(block, out var owner)
                    && owner.Statements[index] is SemanticStatement.Assign { Target: SemanticExpression.Local copied, Value: var read }
                    && AsyncStateMachineGraph.IsSideEffectFree(read)
                    && (copied.Id == local || !Live(copied.Id)))
                {
                    continue;
                }

                return liveness[local] = true;
            }

            return false;
        }

        bool Lookup(SemanticExpression value) => IsDispatchLookup(value, receiverKey, singleAssignments, assignments);
        string? owner = s_traceKept ? method.Method.ToString() : null;

        // 区域内必定执行的割点块（从 klassBlock 到 callBlock 的每条路径都必经、且块内没有跳出区域或早退的边）：
        // Clang 常把后续调用的 GOT 元数据加载 / 字符串常量排进泛接口查找的汇合块（如 B67），
        // 这些块和 klassBlock 一样必然执行，其中后面还要读的值照常保留并按原序放在跳转之前即可。
        var mustExecute = CollectMustExecuteRegionBlocks(klassBlock.Id, callBlock, region, blocks);
        var mustExecuteSet = mustExecute.ToHashSet();

        foreach (var id in region)
        {
            if (id == klassBlock.Id || id == callBlock || mustExecuteSet.Contains(id) || !blocks.TryGetValue(id, out var block))
            {
                continue;
            }

            foreach (var statement in block.Statements)
            {
                var protocol = statement switch
                {
                    SemanticStatement.Branch or SemanticStatement.ConditionalBranch => true,
                    SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value } =>
                        (AsyncStateMachineGraph.IsSideEffectFree(value) || Lookup(value)) && !Live(target.Id),
                    SemanticStatement.Expression { Value: var value } => Lookup(value),
                    _ => false
                };
                if (!protocol)
                {
                    if (owner is not null)
                    {
                        Console.Error.WriteLine($"[dispatch-keep] 不折 {owner} B{id}: {Shorten(SemanticDump.Statement(statement))}");
                    }

                    return null;
                }
            }
        }

        var needed = new HashSet<int>(callLocals);
        var kept = new List<SemanticStatement>();

        // 从靠近 callBlock 的必经割点块逆序扫回 klassBlock：kept.Insert(0, ...) 保证最终语句仍保持
        // klassBlock -> mustExecute[0] -> ... -> mustExecute[^1] -> callBlock 的精确执行次序。
        bool ScanBlockBackwards(SemanticBlock scanBlock, int startIndex)
        {
            for (var index = scanBlock.Statements.Length - 1; index >= startIndex; index--)
            {
                var statement = scanBlock.Statements[index];
                switch (statement)
                {
                    case SemanticStatement.Branch or SemanticStatement.ConditionalBranch:
                        continue;
                    case SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value }:
                    {
                        var argument = needed.Contains(target.Id);
                        var wanted = argument || Live(target.Id);
                        if (Lookup(value))
                        {
                            if (wanted)
                            {
                                return false;
                            }

                            continue;
                        }

                        if (!wanted && AsyncStateMachineGraph.IsSideEffectFree(value))
                        {
                            continue;
                        }

                        if (owner is not null && !(argument && AsyncStateMachineGraph.IsSideEffectFree(value)))
                        {
                            Console.Error.WriteLine($"[dispatch-keep] 留下 {owner} B{scanBlock.Id}:{index}: {Shorten(SemanticDump.Statement(statement))}");
                        }

                        kept.Insert(0, statement);
                        needed.Remove(target.Id);
                        needed.UnionWith(SemanticExpressionWalk.All(value).OfType<SemanticExpression.Local>().Select(local => local.Id));
                        continue;
                    }

                    case SemanticStatement.Expression { Value: var value } when Lookup(value):
                        continue;
                    default:
                        if (owner is not null)
                        {
                            Console.Error.WriteLine($"[dispatch-keep] 留下 {owner} B{scanBlock.Id}:{index}: {Shorten(SemanticDump.Statement(statement))}");
                        }

                        kept.Insert(0, statement);
                        needed.UnionWith(SemanticExpressionWalk.All(statement).OfType<SemanticExpression.Local>().Select(local => local.Id));
                        continue;
                }
            }

            return true;
        }

        for (var i = mustExecute.Count - 1; i >= 0; i--)
        {
            if (!ScanBlockBackwards(blocks[mustExecute[i]], 0))
            {
                return null;
            }
        }

        if (!ScanBlockBackwards(klassBlock, klassLoadIndex))
        {
            return null;
        }

        foreach (var id in region)
        {
            if (id != klassBlock.Id && id != callBlock && !mustExecuteSet.Contains(id) && blocks.TryGetValue(id, out var block)
                && block.Statements.Any(statement => statement is SemanticStatement.Assign { Target: SemanticExpression.Local target } && needed.Contains(target.Id)))
            {
                return null;
            }
        }

        return [.. kept];

        static string Shorten(string text) => text.Length > 160 ? text[..160] : text;
    }

    /// <summary>
    /// 找出派发区域内所有从 <paramref name="klassId"/> 到 <paramref name="callId"/> 必经且按严格线性顺序排列的内部割点块：
    /// 区域内任意不经过该块的路径均无法从 klassId 到达 callId，且该块所有后继均留在区域（含 callId）内。
    /// </summary>
    private static List<int> CollectMustExecuteRegionBlocks(
        int klassId,
        int callId,
        IReadOnlySet<int> region,
        IReadOnlyDictionary<int, SemanticBlock> blocks)
    {
        if (klassId == callId || !blocks.ContainsKey(klassId))
        {
            return [];
        }

        // 先确认整块区域从 klassId 出发除了 callId 之外没有外逃边。
        bool CanReach(int start, int target, int forbidden)
        {
            if (start == forbidden)
            {
                return false;
            }

            var seen = new HashSet<int> { start };
            var queue = new Queue<int>();
            queue.Enqueue(start);
            while (queue.Count > 0)
            {
                var current = queue.Dequeue();
                if (current == target)
                {
                    return true;
                }

                if (!region.Contains(current) || current == callId || !blocks.TryGetValue(current, out var currentBlock))
                {
                    continue;
                }

                foreach (var next in SemanticReachability.Successors(currentBlock))
                {
                    if (next == forbidden)
                    {
                        continue;
                    }

                    if ((next == target || region.Contains(next)) && seen.Add(next))
                    {
                        queue.Enqueue(next);
                    }
                }
            }

            return false;
        }

        if (!CanReach(klassId, callId, forbidden: -1))
        {
            return [];
        }

        var cutVertices = new List<int>();
        foreach (var id in region)
        {
            if (id == klassId || id == callId || !blocks.TryGetValue(id, out var candidate))
            {
                continue;
            }

            // 异常边或跳出区域的边说明不是纯内部必经块。
            if (!candidate.ExceptionSuccessors.IsDefaultOrEmpty
                || SemanticReachability.Successors(candidate).Any(next => next != callId && !region.Contains(next)))
            {
                continue;
            }

            if (CanReach(klassId, id, forbidden: callId)
                && CanReach(id, callId, forbidden: klassId)
                && !CanReach(klassId, callId, forbidden: id))
            {
                cutVertices.Add(id);
            }
        }

        if (cutVertices.Count <= 1)
        {
            return cutVertices;
        }

        // 所有割点严格构成 klassId -> c1 -> c2 -> ... -> callId 的全序：按从 klassId 出发到达顺序排列。
        cutVertices.Sort((a, b) =>
        {
            if (a == b)
            {
                return 0;
            }

            return CanReach(klassId, a, forbidden: b) ? -1 : 1;
        });
        return cutVertices;
    }

    /// <summary>IL2CPP_TRACE_DISPATCHKEEP=1：跳过派发区域时留下的语句（实参的纯定义以外的：后面还要读的值、有副作用的代码），和因为区域深处有代码而不折的。</summary>
    private static readonly bool s_traceKept = Environment.GetEnvironmentVariable("IL2CPP_TRACE_DISPATCHKEEP") == "1";

    /// <summary>
    /// 派发协议自己的查找调用：接口槽查询（全程序 helper 识别绑成 Interface / Virtual 的；没绑的看实参——(对象, 接口 klass, 槽号) 或 (槽号, 对象, 接口 klass)），
    /// 和泛型虚方法的 <c>mi = 查找(项, M)</c>（第二个实参是泛型方法 usage）。别的调用是代码，不是协议：
    /// 以前「三个以上实参的未知调用」一律算查询，<c>memcpy(dst, src, n)</c> 也是这个样子。
    /// </summary>
    private static bool IsDispatchLookup(
        SemanticExpression value,
        int receiverKey,
        IReadOnlyDictionary<int, SemanticExpression> singleAssignments,
        IReadOnlyDictionary<int, ImmutableArray<SemanticExpression>>? assignments)
    {
        if (value is not SemanticExpression.RuntimeIntrinsic { Name: "call.unknown" } call)
        {
            return false;
        }

        if (call.Operation is { } bound)
        {
            return bound is RuntimeOperation.Interface or RuntimeOperation.Virtual or RuntimeOperation.GenericVirtualMethodLookup;
        }

        return MatchInterfaceResolve(call, receiverKey, singleAssignments, assignments) is not null
            || call.Arguments.Length >= 2 && IsGenericMethodUsage(call.Arguments[1], singleAssignments);
    }

    private static bool IsGenericMethodUsage(SemanticExpression value, IReadOnlyDictionary<int, SemanticExpression> singleAssignments)
    {
        for (var depth = 0; depth < 8 && value is SemanticExpression.Local local && singleAssignments.TryGetValue(local.Id, out var defined); depth++)
        {
            value = defined;
        }

        return value is SemanticExpression.RuntimeIntrinsic { Name: var name } && name.StartsWith("metadata.method:", StringComparison.Ordinal);
    }

    /// <summary>局部 → 读它的语句（块号、语句位置）。赋值目标本身不算读，目标的接收者 / 下标算。</summary>
    private sealed class LocalReaders
    {
        private static readonly IReadOnlyList<(int Block, int Index)> None = [];
        private readonly Dictionary<int, List<(int Block, int Index)>> _readers = [];

        public LocalReaders(SemanticMethod method)
        {
            foreach (var block in method.Blocks)
            {
                for (var index = 0; index < block.Statements.Length; index++)
                {
                    var statement = block.Statements[index];
                    var target = statement is SemanticStatement.Assign { Target: SemanticExpression.Local written } ? written : null;
                    foreach (var local in SemanticExpressionWalk.All(statement).OfType<SemanticExpression.Local>())
                    {
                        if (ReferenceEquals(local, target))
                        {
                            continue;
                        }

                        if (!_readers.TryGetValue(local.Id, out var sites))
                        {
                            _readers[local.Id] = sites = [];
                        }

                        if (sites.Count == 0 || sites[^1] != (block.Id, index))
                        {
                            sites.Add((block.Id, index));
                        }
                    }
                }
            }
        }

        public IReadOnlyList<(int Block, int Index)> Of(int local) => _readers.TryGetValue(local, out var sites) ? sites : None;
    }

    private sealed class MethodGraphCache
    {
        public readonly Lock Gate = new();
        public LocalReaders? Readers;
        public int BlocksCount = -1;
        public IReadOnlyDictionary<int, IReadOnlyList<int>>? Predecessors;
        public Dictionary<int, SemanticBlock>? Blocks;
    }

    private static readonly ConditionalWeakTable<SemanticMethod, MethodGraphCache> s_methodGraphCache = new();

    private static LocalReaders ReadersOf(SemanticMethod method)
    {
        var entry = s_methodGraphCache.GetOrCreateValue(method);
        lock (entry.Gate)
        {
            return entry.Readers ??= new LocalReaders(method);
        }
    }

    private FoldPlan? TryPlanInterfaceDispatch(
        SemanticMethod method,
        SemanticBlock callBlock,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, IReadOnlyList<int>> predecessors,
        IReadOnlyDictionary<int, SemanticExpression> singleAssignments,
        IReadOnlyDictionary<int, ImmutableArray<SemanticExpression>> assignments,
        IVirtualDispatchResolver resolver,
        IAbiLayoutClassifier? abi)
    {
        // 1) 本块里的 call.indirect（blr）：拿到 receiver。
        if (FindIndirectCall(callBlock) is not { } indirect)
        {
            return null;
        }

        var (callIndex, indirectCall) = indirect;
        if (indirectCall.Arguments.Length < 2
            || ReceiverKey(indirectCall.Arguments[0]) is not { } receiverKey
            || TargetsResolvedMethodInfo(indirectCall, singleAssignments))
        {
            return null;
        }

        var receiver = indirectCall.Arguments[0];

        // 慢路径经常被 try 拆开：resolve 在一个 catch 边块，blr 在另一个。
        // 那时没有完整的 klass-load 区域，但 VirtualInvokeData 的赋值链仍是确凿事实。
        if (TryPlanSlowPathByInvokeData(
                method,
                callBlock,
                callIndex,
                indirectCall,
                receiver,
                receiverKey,
                singleAssignments,
                assignments,
                resolver,
                abi) is { } slowPath)
        {
            return slowPath;
        }

        // 2) 分发子图入口必须先定：同一接收者上连续几次接口调用时，方法里会有好几段
        // klass load + resolve。按块表顺序拿第一段，会把后面几次的区域拉得太宽。
        // 从本 call.indirect 沿前驱找最近的那次 klass load，才是这一次派发的入口。
        // 若 LLVM GVN-PRE 将 `klass = obj->klass` 提升到了更早的无关分支之前（例如先做 `is T1` / `is T2` 再走接口派发），
        // 从 klass 块正向收集会碰到无关用户分支而放弃；此时回退到最近的 `klass->interface_offsets_count` 读取块作为入口。
        SemanticBlock? klassBlock = null;
        int klassLoadIndex = -1;
        HashSet<int>? region = null;
        if (FindClosestKlassLoad(callBlock.Id, receiverKey, blocks, predecessors) is { } directKlassBlock
            && FindKlassLoadIndex(directKlassBlock, receiverKey) is { } directKlassIndex
            && CollectRegion(directKlassBlock.Id, directKlassIndex, callBlock.Id, receiverKey, receiver, blocks, singleAssignments, assignments) is { } directRegion)
        {
            klassBlock = directKlassBlock;
            klassLoadIndex = directKlassIndex;
            region = directRegion;
        }
        else if (resolver.DispatchLayout is { InterfaceOffsetsCount: > 0 } dispatchLayout
            && FindClosestInterfaceCountLoad(callBlock.Id, receiverKey, dispatchLayout, blocks, predecessors, singleAssignments) is { } hoistedCount
            && CollectRegion(hoistedCount.Block.Id, hoistedCount.StatementIndex, callBlock.Id, receiverKey, receiver, blocks, singleAssignments, assignments) is { } hoistedRegion)
        {
            klassBlock = hoistedCount.Block;
            klassLoadIndex = hoistedCount.StatementIndex;
            region = hoistedRegion;
        }

        if (klassBlock is null || klassLoadIndex < 0 || region is null)
        {
            return null;
        }

        // 3) 定派发目标：只在这一段子图里找。整方法搜会把三次 `IGrabbable` 调用的
        // resolve 混在一起，旧逻辑直接放弃。
        var scoped = ScopedBlocks(region, callBlock.Id, blocks);
        if (!TryFindInterfaceResolve(scoped, receiverKey, singleAssignments, assignments, out var resolve))
        {
            return null;
        }
        var target = resolve is not null
            ? new DispatchTarget(
                receiver,
                resolve.InterfaceFullName,
                resolve.Slot,
                ImmutableArray<SemanticExpression>.Empty,
                resolve.Closed)
            : FindFastPathTarget(
                scoped, receiver, receiverKey, resolver, singleAssignments, assignments);
        if (target is null)
        {
            return null;
        }

        // 4) metadata 定名，并据签名从内联调用里切出真正的用户参数。il2cpp 调用的实参
        // 顺序是 [receiver, 用户参数…, 隐藏 MethodInfo*, methodPtr]；只剩 receiver 是零参
        // 的特例。实参个数与签名对不上（不该出现的槽位被填了值）就不折叠，免得写错参数。
        if (resolver.ResolveInterfaceMethod(
                target.InterfaceFullName,
                target.Slot,
                method.Method.DeclaringType) is not { } resolved)
        {
            return null;
        }

        var info = Inflate(resolved, target.Closed);
        var extras = CollectFramePassedAggregates(method, callBlock, callIndex, singleAssignments, abi);
        if (TryExtractUserArguments(indirectCall, info, singleAssignments, abi, extras) is not { } userArguments)
        {
            return null;
        }

        target = target with { UserArguments = userArguments };

        // 5) 区域中间不能有外来边——否则跳过前缀会丢掉那些入口。
        // klass 块自己可以有多个前驱：foreach 的 continue 会回到「读 klass + 派发」
        // 那一块，那正好是下一次 MoveNext，不是另一段被共享的分发。
        // 改写策略是把 klass 块收成「前缀 + goto call」，并不去改入口边。
        if (HasSideEntry(klassBlock.Id, region, predecessors))
        {
            return null;
        }

        // 6) klass 块留下前缀，其后改跳到 call 块；slot 循环因此不可达。
        if (ArgumentDefinitionsAfterKlassLoad(
                method, klassBlock, klassLoadIndex, region, callBlock.Id, callIndex, receiverKey, blocks, singleAssignments, assignments,
                [receiver, .. target.UserArguments]) is not { } kept)
        {
            return null;
        }

        var prefix = klassBlock.Statements.Take(klassLoadIndex).Concat(kept).ToImmutableArray();
        var skipEvidence = klassBlock.Statements[klassLoadIndex].Evidence;
        var rewrittenKlass = new SemanticBlock(
            klassBlock.Id,
            prefix.Add(new SemanticStatement.Branch(callBlock.Id, skipEvidence)),
            klassBlock.ExceptionSuccessors);

        // 7) 重写 call 块：把 call.indirect 换成接口调用，其余副作用语句原样保留。
        var call = new SemanticExpression.Call(
            info.Method,
            info.Name,
            receiver,
            target.UserArguments,
            CallDispatch.Interface,
            info.ReturnType ?? indirectCall.Type,
            indirectCall.Evidence,
            info.ParameterTypes,
            StructureReturn: IndirectResultAbi.Admit(info.ReturnType, indirectCall.StructureReturn, abi));
        var originalStatement = callBlock.Statements[callIndex];
        var newCallBlock = ReplaceStatement(
            callBlock,
            callIndex,
            ReplaceIndirectCall(originalStatement, call));

        return new FoldPlan(new Dictionary<int, SemanticBlock>
        {
            [klassBlock.Id] = rewrittenKlass,
            [callBlock.Id] = newCallBlock
        });
    }

    /// <summary>
    /// il2cpp 的接口慢路径：<c>il2cpp_codegen_get_interface_invoke_data(slot, obj, iface)</c>
    /// 返回 <c>VirtualInvokeData { methodPtr, method }</c>，随后 <c>ldp</c> 拆成两个寄存器
    /// 再 <c>blr</c>。源码就是一次接口调用。try/catch 把这块拆开时，不能再要求完整的
    /// klass-load 区域——invoke data 的赋值链本身已经够当事实。
    /// </summary>
    private FoldPlan? TryPlanSlowPathByInvokeData(
        SemanticMethod method,
        SemanticBlock callBlock,
        int callIndex,
        SemanticExpression.RuntimeIntrinsic indirectCall,
        SemanticExpression receiver,
        int receiverKey,
        IReadOnlyDictionary<int, SemanticExpression> singleAssignments,
        IReadOnlyDictionary<int, ImmutableArray<SemanticExpression>> assignments,
        IVirtualDispatchResolver resolver,
        IAbiLayoutClassifier? abi)
    {
        _ = receiver;
        if (!TryTraceInterfaceResolveFromCall(
                indirectCall,
                receiverKey,
                singleAssignments,
                assignments,
                resolver.DispatchLayout,
                out var interfaceName,
                out var slot,
                out var closed))
        {
            return null;
        }

        var info = resolver.ResolveInterfaceMethod(
            interfaceName,
            slot,
            method.Method.DeclaringType) is { } resolved
            ? Inflate(resolved, closed)
            : null;
        var extras = CollectFramePassedAggregates(method, callBlock, callIndex, singleAssignments, abi);
        if (info is null
            || TryExtractUserArguments(indirectCall, info, singleAssignments, abi, extras) is null)
        {
            return null;
        }

        // 先把同一 (接收者, 接口, 槽) 的各次 blr 改成具名调用，再删簿记。簿记（槽查询、读 VirtualInvokeData 的那几句）
        // 只在它的值不再有别人读时才删：clang 把几次接口调用的 `ldp; blr` 并成一份时，共享块里那次调用的方法指针
        // 是几臂汇合的局部，同槽那几臂的定义也「追得到这个槽」。按追到的槽整方法删，汇合局部只剩别的槽那一臂的定义，
        // 下一轮共享调用就整个绑成那一臂的重载（StartAnimation：BackgroundPositionX/Y 两臂被绑成 FontDefinition 的 Start）。
        var statementsOf = method.Blocks.ToDictionary(block => block.Id, block => block.Statements.ToBuilder());
        var calls = new HashSet<(int Block, int Index)>();
        var candidates = new HashSet<(int Block, int Index)>();
        foreach (var block in method.Blocks)
        {
            var statements = statementsOf[block.Id];
            for (var index = 0; index < statements.Count; index++)
            {
                if (FindNestedIndirectCall(statements[index]) is { } site
                    && ReceiverKey(site.Arguments[0]) == receiverKey
                    && TryTraceInterfaceResolveFromCall(
                        site,
                        receiverKey,
                        singleAssignments,
                        assignments,
                        resolver.DispatchLayout,
                        out var siteName,
                        out var siteSlot,
                        out var siteClosed)
                    && siteName == interfaceName
                    && siteSlot == slot
                    && siteClosed == closed
                    && TryExtractUserArguments(
                        site,
                        info,
                        singleAssignments,
                        abi,
                        CollectFramePassedAggregates(method, block, index, singleAssignments, abi)) is { } siteArgs)
                {
                    var siteCall = new SemanticExpression.Call(
                        info.Method,
                        info.Name,
                        site.Arguments[0],
                        siteArgs,
                        CallDispatch.Interface,
                        info.ReturnType ?? site.Type,
                        site.Evidence,
                        info.ParameterTypes,
                        StructureReturn: IndirectResultAbi.Admit(info.ReturnType, site.StructureReturn, abi));
                    statements[index] = ReplaceIndirectCall(statements[index], siteCall);
                    calls.Add((block.Id, index));
                    continue;
                }

                if (IsInvokeDataBookkeeping(
                    statements[index],
                    receiverKey,
                    interfaceName,
                    slot,
                    closed,
                    singleAssignments,
                    assignments,
                    resolver.DispatchLayout))
                {
                    candidates.Add((block.Id, index));
                }
            }
        }

        var removed = DeadBookkeeping(method, statementsOf, candidates);
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            if (!calls.Any(item => item.Block == block.Id) && !removed.Any(item => item.Block == block.Id))
            {
                continue;
            }

            var statements = statementsOf[block.Id];
            for (var index = statements.Count - 1; index >= 0; index--)
            {
                if (removed.Contains((block.Id, index)))
                {
                    statements.RemoveAt(index);
                }
            }

            rewritten[block.Id] = new SemanticBlock(
                block.Id,
                statements.ToImmutable(),
                block.ExceptionSuccessors);
        }

        return rewritten.Count == 0 ? null : new FoldPlan(rewritten);
    }

    /// <summary>
    /// 候选簿记里真正没人要的那些：给局部 L 赋值的候选，L 的每个读者都是要删的候选、或帧上的写（出参区里的隐藏 MethodInfo：
    /// 调用改成具名之后它没人读，帧上死写删除随后收走）时才删；有一个别的读者（没改写的调用、别处的运算）就留着，
    /// 它读的那些候选也跟着留下。按不动点算：先当全都要删，留下一个就把它读的局部的定义重新放回。
    /// </summary>
    private static HashSet<(int Block, int Index)> DeadBookkeeping(
        SemanticMethod method,
        IReadOnlyDictionary<int, ImmutableArray<SemanticStatement>.Builder> statementsOf,
        HashSet<(int Block, int Index)> candidates)
    {
        if (candidates.Count == 0)
        {
            return candidates;
        }

        var definitions = SemanticDefinitions.Collect(method);
        // 簿记局部的纯拷贝也是簿记：快 / 慢路径汇合处 `D = 慢路径结果`，再 `load.compound(D)` 取 VirtualInvokeData。拷贝留下的话
        // 槽查询还有读者、跟着留下，结果却再也没人当 invoke data 读——同一趟随后的 invoker 折叠按「结果不当基址用」把它认成一次接口调用，
        // 循环里的 MoveNext 调了两次（trench LTDescr.<setColor>b__96_0：`enumerator.MoveNext(); if (enumerator.MoveNext())`，静默错码）。
        candidates = [.. candidates];
        for (var grown = true; grown;)
        {
            grown = false;
            var bookkept = candidates
                .Select(position => statementsOf[position.Block][position.Index])
                .OfType<SemanticStatement.Assign>()
                .Select(assign => assign.Target)
                .OfType<SemanticExpression.Local>()
                .Select(local => local.Id)
                .ToHashSet();
            foreach (var (blockId, statements) in statementsOf)
            {
                for (var index = 0; index < statements.Count; index++)
                {
                    if (statements[index] is SemanticStatement.Assign { Target: SemanticExpression.Local, Value: SemanticExpression.Local { Id: var source } }
                        && bookkept.Contains(source)
                        && candidates.Add((blockId, index)))
                    {
                        grown = true;
                    }
                }
            }
        }

        var readers = new Dictionary<int, List<(int Block, int Index)>>();
        var targets = new Dictionary<(int Block, int Index), int>();
        foreach (var (blockId, statements) in statementsOf)
        {
            for (var index = 0; index < statements.Count; index++)
            {
                var statement = statements[index];
                var target = (statement as SemanticStatement.Assign)?.Target as SemanticExpression.Local;
                if (target is not null && candidates.Contains((blockId, index)))
                {
                    targets[(blockId, index)] = target.Id;
                }

                foreach (var local in SemanticExpressionWalk.All(statement).OfType<SemanticExpression.Local>())
                {
                    if (ReferenceEquals(local, target))
                    {
                        continue;
                    }

                    if (!readers.TryGetValue(local.Id, out var list))
                    {
                        list = [];
                        readers[local.Id] = list;
                    }

                    list.Add((blockId, index));
                }
            }
        }

        var removable = new HashSet<(int Block, int Index)>(candidates.Where(targets.ContainsKey));
        var changed = true;
        while (changed)
        {
            changed = false;
            foreach (var candidate in removable.ToArray())
            {
                var local = targets[candidate];
                var kept = readers.GetValueOrDefault(local)?.Any(reader =>
                    !removable.Contains(reader)
                    && !(statementsOf[reader.Block][reader.Index] is SemanticStatement.StoreIntrinsic store
                        && IsFrameStore(store, definitions))) ?? false;
                if (kept)
                {
                    removable.Remove(candidate);
                    changed = true;
                }
            }
        }

        return removable;
    }

    private static bool IsFrameStore(SemanticStatement.StoreIntrinsic store, IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (store.Arguments.Length < 2)
        {
            return false;
        }

        var addressCount = store.Arguments.Length >= 3 && SemanticConstants.TryInt64(store.Arguments[^1], out _) ? 2 : 1;
        var address = Analyst.AddressForm.Zero;
        foreach (var part in store.Arguments[^addressCount..])
        {
            address = address.Plus(Analyst.AddressForm.Of(part, definitions));
        }

        return address.IsFrame;
    }

    private static bool TryTraceInterfaceResolveFromCall(
        SemanticExpression.RuntimeIntrinsic call,
        int receiverKey,
        IReadOnlyDictionary<int, SemanticExpression> singleAssignments,
        IReadOnlyDictionary<int, ImmutableArray<SemanticExpression>> assignments,
        InterfaceDispatchFacts? layout,
        out string interfaceName,
        out int slot,
        out TypeKey? closed)
    {
        interfaceName = "";
        slot = 0;
        closed = null;
        if (call.Arguments.IsDefaultOrEmpty)
        {
            return false;
        }

        for (var index = call.Arguments.Length - 1; index >= 1; index--)
        {
            if (TryTraceInterfaceResolve(
                    call.Arguments[index],
                    receiverKey,
                    singleAssignments,
                    assignments,
                    layout,
                    out interfaceName,
                    out slot,
                    out closed))
            {
                return true;
            }
        }

        return false;
    }

    private static bool TryTraceInterfaceResolve(
        SemanticExpression expression,
        int receiverKey,
        IReadOnlyDictionary<int, SemanticExpression> singleAssignments,
        IReadOnlyDictionary<int, ImmutableArray<SemanticExpression>> assignments,
        InterfaceDispatchFacts? layout,
        out string interfaceName,
        out int slot,
        out TypeKey? closed,
        HashSet<int>? visiting = null)
    {
        interfaceName = "";
        slot = 0;
        closed = null;
        visiting ??= [];
        var current = expression;
        for (var depth = 0; depth < 12 && current is not null; depth++)
        {
            switch (current)
            {
                case SemanticExpression.Local local:
                    if (!visiting.Add(local.Id))
                    {
                        return false;
                    }

                    if (singleAssignments.TryGetValue(local.Id, out var definition))
                    {
                        current = definition;
                        continue;
                    }

                    if (assignments.TryGetValue(local.Id, out var values) && values.Length == 1)
                    {
                        current = values[0];
                        continue;
                    }

                    if (assignments.TryGetValue(local.Id, out values)
                        && values.Length > 1
                        && TryCommonResolve(
                            values,
                            receiverKey,
                            singleAssignments,
                            assignments,
                            visiting,
                            layout) is { } shared)
                    {
                        interfaceName = shared.Name;
                        slot = shared.Slot;
                        closed = shared.Closed;
                        return true;
                    }

                    return false;
                case SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.compound_part" or "load.compound",
                    Arguments.Length: >= 1
                } load:
                    current = load.Arguments[0];
                    continue;
                case SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.unknown",
                    Arguments.Length: 1 or 2
                } scalarLoad when scalarLoad.Arguments.Length == 1
                    || (SmallConstant(Unwrap(scalarLoad.Arguments[1], singleAssignments)) is { } disp
                        && (disp == 0 || disp == InvokeDataMethodOffset(layout))):
                    current = scalarLoad.Arguments[0];
                    continue;
                case SemanticExpression.RuntimeIntrinsic
                {
                    Name: "call.unknown" or "il2cpp.interface",
                    Arguments.Length: >= 3
                } call
                    when MatchInterfaceResolve(
                        call,
                        receiverKey,
                        singleAssignments,
                        assignments) is { } matched:
                    interfaceName = matched.Name;
                    slot = matched.Slot;
                    closed = matched.Closed;
                    return true;
                default:
                    return false;
            }
        }

        return false;
    }

    private static bool IsInvokeDataBookkeeping(
        SemanticStatement statement,
        int receiverKey,
        string interfaceName,
        int slot,
        TypeKey? closed,
        IReadOnlyDictionary<int, SemanticExpression> singleAssignments,
        IReadOnlyDictionary<int, ImmutableArray<SemanticExpression>> assignments,
        InterfaceDispatchFacts? layout)
    {
        if (statement is not SemanticStatement.Assign { Value: var value })
        {
            return false;
        }

        if (value is SemanticExpression.RuntimeIntrinsic
            {
                Name: "call.unknown" or "il2cpp.interface",
                Arguments.Length: >= 3
            } resolve
            && MatchInterfaceResolve(resolve, receiverKey, singleAssignments, assignments)
                is { } matched
            && matched.Name == interfaceName
            && matched.Slot == slot
            && matched.Closed == closed)
        {
            return true;
        }

        return value is SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.compound" or "load.compound_part" or "load.unknown",
                Arguments.Length: >= 1
            }
            && TryTraceInterfaceResolve(
                value,
                receiverKey,
                singleAssignments,
                assignments,
                layout,
                out var tracedName,
                out var tracedSlot,
                out var tracedClosed)
            && tracedName == interfaceName
            && tracedSlot == slot
            && tracedClosed == closed;
    }

    /// <summary>
    /// blr 的目标是一个已解析 MethodInfo 里的 methodPointer（最后一个实参是 <c>load(metadata.method:M)</c>）：共享泛型经方法 RGCTX
    /// 直调 M（Dreamteck <c>Swap&lt;T&gt;(list, …)</c>），不是派发。接收者上方刚做过一次 interfaceOffsets 搜索时，按接收者往回找会把
    /// 那次搜索认成这一次调用的，整段改写成 <c>list.get_Count()</c>、真正的 Count 调用连同循环计数一起被跳过。
    /// </summary>
    private static bool TargetsResolvedMethodInfo(
        SemanticExpression.RuntimeIntrinsic indirectCall,
        IReadOnlyDictionary<int, SemanticExpression> singleAssignments)
    {
        // 目标是从隐藏实参读的（mi->virtualMethodPointer(…, mi)）：vtable 派发的目标和隐藏实参是 VirtualInvokeData 的两格，从来不互相读。
        if (IsLoadedFromHidden(indirectCall, singleAssignments) is not null)
        {
            return true;
        }

        if (Through(indirectCall.Arguments[^1]) is not SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" } load
            || load.Arguments.Length is 0 or > 2
            || load.Arguments.Length == 2 && !(SemanticConstants.TryInt64(load.Arguments[1], out var offset) && offset == 0))
        {
            return false;
        }

        return Through(load.Arguments[0]) is SemanticExpression.RuntimeIntrinsic { Name: var name }
            && name.StartsWith("metadata.method:", StringComparison.Ordinal);

        SemanticExpression Through(SemanticExpression expression)
        {
            for (var depth = 0; depth < 4 && expression is SemanticExpression.Local local && singleAssignments.TryGetValue(local.Id, out var value); depth++)
            {
                expression = value;
            }

            return expression;
        }
    }

    private static (int Index, SemanticExpression.RuntimeIntrinsic Call)? FindIndirectCall(
        SemanticBlock block)
    {
        for (var index = 0; index < block.Statements.Length; index++)
        {
            if (FindNestedIndirectCall(block.Statements[index]) is { } call)
            {
                return (index, call);
            }
        }

        return null;
    }

    private static SemanticExpression.RuntimeIntrinsic? FindNestedIndirectCall(
        SemanticStatement statement) =>
        statement switch
        {
            SemanticStatement.Assign { Value: var value } => FindNestedIndirectCall(value),
            SemanticStatement.Expression { Value: var value } => FindNestedIndirectCall(value),
            SemanticStatement.Return { Value: var value } => FindNestedIndirectCall(value),
            SemanticStatement.Throw { Value: var value } => FindNestedIndirectCall(value),
            SemanticStatement.ConditionalBranch { Condition: var condition } =>
                FindNestedIndirectCall(condition),
            _ => null
        };

    private static SemanticExpression.RuntimeIntrinsic? FindNestedIndirectCall(
        SemanticExpression? expression)
    {
        switch (expression)
        {
            case SemanticExpression.RuntimeIntrinsic { Name: "call.indirect" } call:
                return call;
            case SemanticExpression.RuntimeIntrinsic { Name: "abi.return_cast" or "from_pointer" or "to_pointer", Arguments: [var inner] }:
                return FindNestedIndirectCall(inner);
            case SemanticExpression.Unary unary:
                return FindNestedIndirectCall(unary.Operand);
            case SemanticExpression.Binary binary:
                return FindNestedIndirectCall(binary.Left) ?? FindNestedIndirectCall(binary.Right);
            case SemanticExpression.Call outerCall:
                if (FindNestedIndirectCall(outerCall.Receiver) is { } fromRecv)
                {
                    return fromRecv;
                }

                foreach (var arg in outerCall.Arguments)
                {
                    if (FindNestedIndirectCall(arg) is { } fromArg)
                    {
                        return fromArg;
                    }
                }

                return null;
            case SemanticExpression.NewObject created:
                foreach (var arg in created.Arguments)
                {
                    if (FindNestedIndirectCall(arg) is { } fromArg)
                    {
                        return fromArg;
                    }
                }

                return null;
            default:
                return null;
        }
    }

    private static SemanticBlock ReplaceStatement(
        SemanticBlock block,
        int index,
        SemanticStatement replacement)
    {
        var statements = block.Statements.ToBuilder();
        statements[index] = replacement;
        return new SemanticBlock(block.Id, statements.ToImmutable(), block.ExceptionSuccessors);
    }

    private static SemanticStatement ReplaceIndirectCall(
        SemanticStatement original,
        SemanticExpression call) =>
        original switch
        {
            SemanticStatement.Assign assign => assign with
            {
                Value = ReplaceIndirectCall(assign.Value, call)
            },
            SemanticStatement.Expression expression => expression with
            {
                Value = ReplaceIndirectCall(expression.Value, call)
            },
            SemanticStatement.Return { Value: { } value } returned =>
                returned with { Value = ReplaceIndirectCall(value, call) },
            SemanticStatement.Throw thrown => thrown with
            {
                Value = ReplaceIndirectCall(thrown.Value, call)
            },
            SemanticStatement.ConditionalBranch branch => branch with
            {
                Condition = ReplaceIndirectCall(branch.Condition, call)
            },
            _ => original
        };

    private static SemanticExpression ReplaceIndirectCall(
        SemanticExpression expression,
        SemanticExpression call)
    {
        var replaced = false;
        return ReplaceFirst(expression, call, ref replaced);

        static SemanticExpression ReplaceFirst(SemanticExpression node, SemanticExpression replacement, ref bool done)
        {
            if (done)
            {
                return node;
            }

            switch (node)
            {
                case SemanticExpression.RuntimeIntrinsic { Name: "call.indirect" }:
                    done = true;
                    return replacement;
                case SemanticExpression.RuntimeIntrinsic { Name: "abi.return_cast" or "from_pointer" or "to_pointer", Arguments: [var inner] } wrapped:
                {
                    var nextInner = ReplaceFirst(inner, replacement, ref done);
                    return ReferenceEquals(nextInner, inner) ? wrapped : wrapped with { Arguments = [nextInner] };
                }
                case SemanticExpression.Unary unary:
                {
                    var nextOp = ReplaceFirst(unary.Operand, replacement, ref done);
                    return ReferenceEquals(nextOp, unary.Operand) ? unary : unary with { Operand = nextOp };
                }
                case SemanticExpression.Binary binary:
                {
                    var nextLeft = ReplaceFirst(binary.Left, replacement, ref done);
                    var nextRight = ReplaceFirst(binary.Right, replacement, ref done);
                    return ReferenceEquals(nextLeft, binary.Left) && ReferenceEquals(nextRight, binary.Right)
                        ? binary
                        : binary with { Left = nextLeft, Right = nextRight };
                }
                case SemanticExpression.Call outerCall:
                {
                    var nextRecv = outerCall.Receiver is { } r ? ReplaceFirst(r, replacement, ref done) : null;
                    ImmutableArray<SemanticExpression>.Builder? argsBuilder = null;
                    for (var i = 0; i < outerCall.Arguments.Length && !done; i++)
                    {
                        var nextArg = ReplaceFirst(outerCall.Arguments[i], replacement, ref done);
                        if (!ReferenceEquals(nextArg, outerCall.Arguments[i]))
                        {
                            argsBuilder = outerCall.Arguments.ToBuilder();
                            argsBuilder[i] = nextArg;
                        }
                    }

                    return ReferenceEquals(nextRecv, outerCall.Receiver) && argsBuilder is null
                        ? outerCall
                        : outerCall with
                        {
                            Receiver = nextRecv,
                            Arguments = argsBuilder is null ? outerCall.Arguments : argsBuilder.ToImmutable()
                        };
                }
                case SemanticExpression.NewObject created:
                {
                    ImmutableArray<SemanticExpression>.Builder? argsBuilder = null;
                    for (var i = 0; i < created.Arguments.Length && !done; i++)
                    {
                        var nextArg = ReplaceFirst(created.Arguments[i], replacement, ref done);
                        if (!ReferenceEquals(nextArg, created.Arguments[i]))
                        {
                            argsBuilder = created.Arguments.ToBuilder();
                            argsBuilder[i] = nextArg;
                        }
                    }

                    return argsBuilder is null ? created : created with { Arguments = argsBuilder.ToImmutable() };
                }
                default:
                    return node;
            }
        }
    }

    private static (string Name, int Slot, TypeKey? Closed)? MatchInterfaceResolve(
        SemanticExpression.RuntimeIntrinsic call,
        int receiverKey,
        IReadOnlyDictionary<int, SemanticExpression> singleAssignments,
        IReadOnlyDictionary<int, ImmutableArray<SemanticExpression>>? assignments)
    {
        if (call.Arguments.Length < 3 || call.CallsResolvedMethod)
        {
            return null;
        }

        // lowering 实参顺序随 ABI 猜测变化：有的是 (obj, iface, slot)，
        // 源码 helper 是 get_interface_invoke_data(slot, obj, iface)。
        if (ReceiverKey(call.Arguments[0]) == receiverKey
            && InterfaceOf(call.Arguments[1], singleAssignments, assignments) is { } named
            && SmallConstant(Unwrap(call.Arguments[2], singleAssignments)) is { } slot)
        {
            return (named.Name, slot, named.Closed);
        }

        if (SmallConstant(Unwrap(call.Arguments[0], singleAssignments)) is { } abiSlot
            && ReceiverKey(call.Arguments[1]) == receiverKey
            && InterfaceOf(call.Arguments[2], singleAssignments, assignments) is { } abiNamed)
        {
            return (abiNamed.Name, abiSlot, abiNamed.Closed);
        }

        return null;
    }

    private static (string Name, int Slot, TypeKey? Closed)? TryCommonResolve(
        ImmutableArray<SemanticExpression> values,
        int receiverKey,
        IReadOnlyDictionary<int, SemanticExpression> singleAssignments,
        IReadOnlyDictionary<int, ImmutableArray<SemanticExpression>> assignments,
        HashSet<int> visiting,
        InterfaceDispatchFacts? layout)
    {
        string? name = null;
        int? slot = null;
        TypeKey? closed = null;
        foreach (var value in values)
        {
            // 快/慢路径钻石：慢臂是 get_interface_invoke_data(slot, obj, iface)，
            // 快臂是 klass + (pair.offset + slot) + vtable。两臂汇合到同一份
            // VirtualInvokeData* 再 ldp; blr。2020–6000 都是这套 interfaceOffsets
            // 布局，不是某个脚本的形状。一臂给出接口名、各臂槽号相同即可定名。
            if (TryTraceInterfaceResolve(
                    value,
                    receiverKey,
                    singleAssignments,
                    assignments,
                    layout,
                    out var foundName,
                    out var foundSlot,
                    out var foundClosed,
                    visiting))
            {
                if (string.IsNullOrEmpty(foundName))
                {
                    return null;
                }

                if (name is null)
                {
                    name = foundName;
                    closed = foundClosed;
                }
                else if (foundName != name || foundClosed != closed)
                {
                    return null;
                }

                if (slot is null)
                {
                    slot = foundSlot;
                }
                else if (foundSlot != slot)
                {
                    return null;
                }

                continue;
            }

            if (layout is { } facts
                && TryFastPathSlot(value, facts, singleAssignments) is { } fastSlot)
            {
                if (slot is null)
                {
                    slot = fastSlot;
                    continue;
                }

                if (fastSlot != slot)
                {
                    return null;
                }

                continue;
            }

            return null;
        }

        return name is { Length: > 0 } && slot is { } agreed ? (name, agreed, closed) : null;
    }

    /// <summary>
    /// 快路径 methodPtr：<c>vtable + (klass + (pair.offset + slot))</c>，或
    /// <c>(pair.offset + slot) &lt;&lt; 4</c> / <c>klass + Vtable + slot×16</c>。
    /// 整数加法里 slot 常和画像 vtable 基址出现在同一棵和式上，不能把 312 当成槽。
    /// </summary>
    private static int? TryFastPathSlot(
        SemanticExpression expression,
        InterfaceDispatchFacts layout,
        IReadOnlyDictionary<int, SemanticExpression> singleAssignments) =>
        FindInterfaceSlotAddend(expression, layout, singleAssignments, 0)
        ?? FindRelativeSlotInSum(expression, layout, singleAssignments)
        ?? FindVtableSlotConstant(expression, layout, singleAssignments, 0);

    private sealed record InterfaceResolve(string InterfaceFullName, int Slot, TypeKey? Closed = null);

    // 没有慢路径时可由快路径独立定名。慢路径仍有多个到达值时不能用某一臂替代整个区域。
    private static bool TryFindInterfaceResolve(
        IEnumerable<SemanticBlock> blocks,
        int receiverId,
        IReadOnlyDictionary<int, SemanticExpression> singleAssignments,
        IReadOnlyDictionary<int, ImmutableArray<SemanticExpression>> assignments,
        out InterfaceResolve? found)
    {
        found = null;
        foreach (var statement in blocks.SelectMany(block => block.Statements))
        {
            var value = statement switch
            {
                SemanticStatement.Assign assign => assign.Value,
                SemanticStatement.Expression expression => expression.Value,
                SemanticStatement.Return returned => returned.Value,
                _ => null
            };
            if (value is not SemanticExpression.RuntimeIntrinsic { Name: "call.unknown" } call)
            {
                continue;
            }

            if (MatchInterfaceResolve(call, receiverId, singleAssignments, assignments) is not { } matched)
            {
                if (call.Operation == RuntimeOperation.Interface) return false;
                continue;
            }

            if (found is not null
                && (found.InterfaceFullName != matched.Name || found.Slot != matched.Slot
                    || found.Closed != matched.Closed))
            {
                return false;
            }

            found ??= new InterfaceResolve(matched.Name, matched.Slot, matched.Closed);
        }

        return true;
    }

    private static string? InterfaceNameOf(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> singleAssignments,
        IReadOnlyDictionary<int, ImmutableArray<SemanticExpression>>? assignments = null) =>
        InterfaceOf(expression, singleAssignments, assignments)?.Name;

    /// <summary>
    /// 接口 klass 的定义全名，以及它是哪个封闭实例：IMT 比较的 klass 来自 metadata usage / RGCTX，
    /// usage 的类型键带着实参（<c>IEnumerator&lt;KeyValuePair&lt;string, string&gt;&gt;</c>）。不是构造类型、
    /// <c>Closed</c> 为 null。不同实例不能合并为一个开放定义。
    /// </summary>
    private static (string Name, TypeKey? Closed)? InterfaceOf(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> singleAssignments,
        IReadOnlyDictionary<int, ImmutableArray<SemanticExpression>>? assignments = null)
    {
        var current = expression;
        for (var depth = 0; depth < 8 && current is not null; depth++)
        {
            switch (current)
            {
                // 同一接口 klass 局部在方法里可能被赋多次（每次派发都写一次 typeof），
                // 不能要求整方法单赋值；只要每次写的都是同一个 metadata.type 就仍确凿。
                case SemanticExpression.Local local
                    when UniqueAssignedInterface(local.Id, singleAssignments, assignments)
                        is { } repeated:
                    return repeated;
                case SemanticExpression.Local local
                    when singleAssignments.TryGetValue(local.Id, out var definition):
                    current = definition;
                    continue;
                case SemanticExpression.RuntimeIntrinsic intrinsic
                    when Metadata.FactDbVirtualDispatchResolver.TryParseTypeUsageName(intrinsic.Name, out _, out var fullName):
                    var openFullName = Metadata.FactDbVirtualDispatchResolver.StripGenericArguments(fullName);
                    if (JointSolver.BoxingFacts.MetadataIdentity(intrinsic) is not { } identity) return null;
                    return string.IsNullOrWhiteSpace(openFullName)
                        ? null
                        : (openFullName, identity.IsConstructed ? identity : null);
                case SemanticExpression.Unary { Operator: "cast" or "copy" or "from_pointer" or "to_pointer" } castWrap:
                    current = castWrap.Operand;
                    continue;
                case SemanticExpression.RuntimeIntrinsic { Name: var moved, Arguments: [var source, .. var rest] }
                    when moved.StartsWith("load.", StringComparison.Ordinal)
                        && rest.All(offset => SemanticConstants.TryInt64(offset, out var value) && value == 0):
                    // metadata usage 有时先经一次 load.compound 之类的搬运才成为 klass 指针。带位移的读（klass->rgctx_data[k]）不是搬运：
                    // 穿过去就把拥有 RGCTX 的类当成接口了，按接口槽解出来的是别的方法。
                    current = source;
                    continue;
                default:
                    return null;
            }
        }

        return null;
    }

    private static (string Name, TypeKey? Closed)? UniqueAssignedInterface(
        int localId,
        IReadOnlyDictionary<int, SemanticExpression> singleAssignments,
        IReadOnlyDictionary<int, ImmutableArray<SemanticExpression>>? assignments)
    {
        if (assignments is null
            || !assignments.TryGetValue(localId, out var values)
            || values.Length < 2)
        {
            return null;
        }

        (string Name, TypeKey? Closed)? found = null;
        foreach (var value in values)
        {
            if (value is SemanticExpression.Local { Id: var id } && id == localId)
            {
                return null;
            }

            if (InterfaceOf(value, singleAssignments) is not { } named)
            {
                return null;
            }

            if (found is not { } seen)
            {
                found = named;
            }
            else if (seen != named)
            {
                return null;
            }
        }

        return found;
    }

    /// <summary>
    /// 按接口定义名 + 槽解出的方法，签名里还是定义上的类型形参（<c>IEnumerator`1.get_Current</c> 返回 <c>T</c>）。
    /// 比较的接口 klass 是封闭实例时按它代换返回 / 形参类型（ECMA-335 II.9.4：实例上的成员签名是定义签名按实参代换）。
    /// 返回类型决定结果占哪几颗寄存器（AAPCS64：9–16 字节的非 HFA 值类型走 x0:x1，HFA 走 v0..v3），实参类型决定实参占几颗；
    /// 留着 <c>T</c> 时 x1 被当成调用破坏的垃圾。代换不了的部分保留原签名。
    /// </summary>
    private DispatchMethodInfo Inflate(DispatchMethodInfo info, TypeKey? closed)
    {
        if (closed is not { } instance
            || t_instanceFields is not IMethodReturnTypeLookup signatures)
        {
            return info;
        }

        if (!TypeKey.SameDefinition(instance, info.Method.DeclaringType))
        {
            if (info.Method.DeclaringType.Arity <= 0
                || signatures.ClosedSupertype(instance, info.Method.DeclaringType.Definition) is not { } inherited)
            {
                return info;
            }

            instance = inherited;
        }

        var method = info.Method with { DeclaringType = instance };
        var returnType = info.ReturnsVoid ? null : signatures.MethodReturnType(method);
        return info with
        {
            Method = method,
            ReturnType = returnType ?? info.ReturnType,
            ParameterTypes = signatures.MethodParameterTypes(method) is { } parameters && parameters.Length == info.ParameterCount
                ? parameters
                : info.ParameterTypes
        };
    }

    /// <summary>只被赋值一次（或每条路径解引用后都赋同一个结构等价表达式）的局部才能安全代回其定义式。</summary>
    private static Dictionary<int, SemanticExpression> SingleAssignments(SemanticMethod method)
    {
        var all = new Dictionary<int, List<SemanticExpression>>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local local } assign)
            {
                if (!all.TryGetValue(local.Id, out var list))
                {
                    all[local.Id] = list = [];
                }

                list.Add(assign.Value);
            }
        }

        var values = new Dictionary<int, SemanticExpression>();
        foreach (var (id, list) in all)
        {
            if (list.Count == 1)
            {
                values[id] = list[0];
            }
        }

        // 多路径（如各臂各自读取同一 metadata.method usage 后汇合进同一局部）：
        // 若所有赋值经单赋值表解引用后结构等价，取代表式入表。方法显示名不含重载和构造实例。
        for (var round = 0; round < 3; round++)
        {
            var added = false;
            foreach (var (id, list) in all)
            {
                if (list.Count < 2 || values.ContainsKey(id))
                {
                    continue;
                }

                var first = SemanticDefinitions.Deref(list[0], values);
                var agree = true;
                for (var index = 1; index < list.Count; index++)
                {
                    var other = SemanticDefinitions.Deref(list[index], values);
                    if (!SemanticDefinitions.StructurallyEqual(first, other))
                    {
                        agree = false;
                        break;
                    }
                }

                if (agree)
                {
                    values[id] = first;
                    added = true;
                }
            }

            if (!added)
            {
                break;
            }
        }

        return values;
    }

    /// <summary>
    /// φ 汇合的虚调用：每条入口路径各自读 klass / vtable 槽，写进同一组局部，
    /// 汇合块里只剩一句 <c>call.indirect</c>。多赋值局部不在
    /// <see cref="SingleAssignments"/> 里，链就断了。所有赋值解引用后同构
    /// （同字段、同偏移、同槽）时，取哪条路径结论都一样，可以放进解引用表。
    /// 只用于判定；折叠输出保留原局部，不内联任何一条路径的值。
    /// </summary>
    private static void AddAgreedMultiAssignments(
        SemanticMethod method,
        Dictionary<int, SemanticExpression> assignments,
        InterfaceDispatchFacts? dispatchLayout = null)
    {
        var all = AllAssignments(method);
        for (var round = 0; round < 3; round++)
        {
            var changed = false;
            foreach (var (id, values) in all)
            {
                if (values.Length < 2 || assignments.ContainsKey(id))
                {
                    continue;
                }

                var agree = true;
                for (var index = 1; index < values.Length && agree; index++)
                {
                    agree = SameResolved(values[0], values[index], assignments, depth: 0);
                }

                if (agree)
                {
                    assignments[id] = values[0];
                    changed = true;
                    continue;
                }

                // Unity 2022.3+ / 6000 懒虚表槽汇合：一臂是快路径 `&klass(obj)->vtable[slot]`，其余臂是
                // `il2cpp_codegen_get_virtual_invoke_data(slot, obj)`（或配对 2 参查询），代数收敛为规范快路径槽地址。
                if (dispatchLayout is { Vtable: > 0, InterfaceOffsetPairSize: > 0 } vLayout)
                {
                    SemanticExpression? fastArm = null;
                    SemanticExpression? fastReceiver = null;
                    var fastSlot = -1;
                    foreach (var arm in values)
                    {
                        if (TryEntryAddressVtableSlot(arm, vLayout, assignments, out var r, out var s))
                        {
                            fastArm = arm;
                            fastReceiver = r;
                            fastSlot = s;
                            break;
                        }
                    }

                    if (fastArm is not null
                        && fastReceiver is not null
                        && values.All(arm => MatchesSlowVirtualInvokeDataArm(arm, fastReceiver, fastSlot, vLayout, assignments)))
                    {
                        assignments[id] = fastArm;
                        changed = true;
                        continue;
                    }

                    // 已下沉 `load.compound` / `load.unknown` 到各分支的情形：`[load.compound(il2cpp.virtual(obj, slot)), load.compound(klass + vtableOff)]`
                    if (TryArmLoadedSlot(values[0], vLayout, assignments, out var loadedRecv0, out var loadedSlot0, depth: 0)
                        && values.Skip(1).All(arm =>
                            TryArmLoadedSlot(arm, vLayout, assignments, out var rNext, out var sNext, depth: 0)
                            && sNext == loadedSlot0
                            && SameReceiver(rNext, loadedRecv0, assignments)))
                    {
                        var preferred = values.FirstOrDefault(arm =>
                            !SemanticExpressionWalk.All(arm).Any(n => IsLazyVtableLookupCall(n))) ?? values[0];
                        assignments[id] = preferred;
                        changed = true;
                    }
                }
            }

            if (!changed)
            {
                break;
            }
        }

        // 结构不完全相同、但每条路径都是同一种返回类型的调用（两边都是
        // node.get_Item(...)）时，汇合局部仍按这个类型查 vtable。
        // 代表值只给解引用用；折叠输出要换成汇合局部，不能拿某一侧的版本。
        foreach (var (id, values) in all)
        {
            if (values.Length < 2 || assignments.ContainsKey(id))
            {
                continue;
            }

            TypeKey? agreedType = null;
            var sameType = true;
            foreach (var value in values)
            {
                if (TypeKeyOf(Unwrap(value, assignments)) is not { } typed
                    || (agreedType is { } seen && !TypeKey.SameDefinition(seen, typed)))
                {
                    sameType = false;
                    break;
                }

                agreedType = typed;
            }

            if (sameType && agreedType is not null)
            {
                assignments[id] = values[0];
            }
        }
    }

    /// <summary>
    /// <c>phi = a; phi = b</c> 这种汇合拷贝。a/b 只被这一个 φ 接住时，
    /// 记下来：vtable 从 a 读出来，调用点上的 this 其实是 phi。
    /// </summary>
    private static Dictionary<int, SemanticExpression.Local> CollectJoinedLocals(SemanticMethod method)
    {
        var claims = new Dictionary<int, SemanticExpression.Local>();
        var ambiguous = new HashSet<int>();
        var copies = new Dictionary<int, int>();
        var pending = new List<(SemanticExpression.Local Phi, SemanticExpression.Local Source)>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is not SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local phi,
                    Value: SemanticExpression.Local source
                })
            {
                continue;
            }

            copies[phi.Id] = copies.GetValueOrDefault(phi.Id) + 1;
            pending.Add((phi, source));
        }

        foreach (var (phi, source) in pending)
        {
            if (copies.GetValueOrDefault(phi.Id) < 2 || ambiguous.Contains(source.Id))
            {
                continue;
            }

            if (claims.TryGetValue(source.Id, out var existing) && existing.Id != phi.Id)
            {
                claims.Remove(source.Id);
                ambiguous.Add(source.Id);
                continue;
            }

            claims[source.Id] = phi;
        }

        return claims;
    }

    /// <summary>
    /// vtable 从某一侧的对象读出，汇合块里的实参是 φ。输出用 φ，不用只在一侧活着的版本。
    /// </summary>
    private static SemanticExpression PreferJoinedReceiver(
        SemanticExpression receiver,
        ImmutableArray<SemanticExpression> arguments,
        IReadOnlyDictionary<int, SemanticExpression.Local> joinedLocals)
    {
        if (receiver is SemanticExpression.Local local
            && joinedLocals.TryGetValue(local.Id, out var phi)
            && arguments.Any(argument => argument is SemanticExpression.Local candidate && candidate.Id == phi.Id))
        {
            return phi;
        }

        return receiver;
    }

    private static bool SameResolved(
        SemanticExpression left,
        SemanticExpression right,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        int depth)
    {
        if (depth > 6)
        {
            return false;
        }

        // 同一颗局部就是同一个值；先展开再比的话，定义是数组元素读这类下面没列的形状时会判成不同
        // （actor-controller BodyShape.Deserialize：各臂都从 `property = array[i]` 的类上读同一个 vtable 槽）。
        if (left is SemanticExpression.Local { Id: var leftId } && right is SemanticExpression.Local { Id: var rightId } && leftId == rightId)
        {
            return true;
        }

        left = Unwrap(left, assignments);
        right = Unwrap(right, assignments);
        return (left, right) switch
        {
            (SemanticExpression.Local a, SemanticExpression.Local b) =>
                a.Id == b.Id
                || (assignments.TryGetValue(a.Id, out var leftDef)
                    && assignments.TryGetValue(b.Id, out var rightDef)
                    && SameResolved(leftDef, rightDef, assignments, depth + 1)),
            (SemanticExpression.Call a, SemanticExpression.Call b) =>
                string.Equals(a.DisplayName, b.DisplayName, StringComparison.Ordinal)
                && (a.Method, b.Method) switch
                {
                    (null, null) => true,
                    ({ } leftMethod, { } rightMethod) =>
                        string.Equals(leftMethod.Name, rightMethod.Name, StringComparison.Ordinal)
                        && TypeKey.SameDefinition(leftMethod.DeclaringType, rightMethod.DeclaringType),
                    _ => false
                }
                && (a.Receiver, b.Receiver) switch
                {
                    (null, null) => true,
                    ({ } leftReceiver, { } rightReceiver) =>
                        SameResolved(leftReceiver, rightReceiver, assignments, depth + 1),
                    _ => false
                }
                && a.Arguments.Length == b.Arguments.Length
                && a.Arguments
                    .Zip(b.Arguments, (leftArg, rightArg) =>
                        SameResolved(leftArg, rightArg, assignments, depth + 1))
                    .All(same => same),
            (SemanticExpression.Parameter a, SemanticExpression.Parameter b) =>
                a.Index == b.Index,
            (SemanticExpression.Constant a, SemanticExpression.Constant b) =>
                Equals(a.Value, b.Value),
            (SemanticExpression.Field a, SemanticExpression.Field b) =>
                FieldKey.TokenCompatibleEquals(a.Key, b.Key)
                && a.IsStatic == b.IsStatic
                && (a.Receiver, b.Receiver) switch
                {
                    (null, null) => true,
                    ({ } ar, { } br) => SameResolved(ar, br, assignments, depth + 1),
                    _ => false
                },
            (SemanticExpression.RuntimeIntrinsic a, SemanticExpression.RuntimeIntrinsic b) =>
                string.Equals(a.Name, b.Name, StringComparison.Ordinal)
                && a.Arguments.Length == b.Arguments.Length
                && a.Arguments
                    .Zip(b.Arguments, (x, y) => SameResolved(x, y, assignments, depth + 1))
                    .All(same => same),
            (SemanticExpression.ArrayElement a, SemanticExpression.ArrayElement b) =>
                SameResolved(a.Array, b.Array, assignments, depth + 1)
                && SameResolved(a.Index, b.Index, assignments, depth + 1)
                && (a.Second, b.Second) switch
                {
                    (null, null) => true,
                    ({ } leftSecond, { } rightSecond) => SameResolved(leftSecond, rightSecond, assignments, depth + 1),
                    _ => false
                },
            _ => false
        };
    }

    private static Dictionary<int, ImmutableArray<SemanticExpression>> AllAssignments(
        SemanticMethod method)
    {
        var values = new Dictionary<int, ImmutableArray<SemanticExpression>.Builder>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local local } assign)
            {
                if (!values.TryGetValue(local.Id, out var builder))
                {
                    builder = ImmutableArray.CreateBuilder<SemanticExpression>();
                    values[local.Id] = builder;
                }

                builder.Add(assign.Value);
            }
        }

        return values.ToDictionary(
            entry => entry.Key,
            entry => entry.Value.ToImmutable());
    }

    /// <summary>
    /// 快路径接口派发：methodPtr 的地址是 <c>klass + Vtable + baseSlot×16 + 8</c>（pair 宽 16，
    /// method_ptr 在 pair 内偏移 0、MethodInfo* 在 8）。它把「vtable 槽位」以编译期常量形式
    /// 暴露出来——这就是快路径能确证 slot 的事实来源。接口类型则取方法里那条 metadata.type。
    /// 两个事实都缺一个就返回 null，绝不拿半成品去折叠。
    /// </summary>
    private static DispatchTarget? FindFastPathTarget(
        IReadOnlyList<SemanticBlock> blocks,
        SemanticExpression receiver,
        int receiverKey,
        IVirtualDispatchResolver resolver,
        IReadOnlyDictionary<int, SemanticExpression> singleAssignments,
        IReadOnlyDictionary<int, ImmutableArray<SemanticExpression>> assignments)
    {
        if (resolver.DispatchLayout is not { } layout)
        {
            return null;
        }

        // 快路径的必要条件：这一段子图里确实存在 receiver->klass、klass->interface_offsets_count、
        // 以及 interfaceOffsets 这一组布局访问。缺任何一个，这个「快路径」就不成立。
        if (!HasLayoutAccess(blocks, receiverKey, 0, layout.InterfaceOffsetsCount, singleAssignments)
            || !HasLayoutAccess(blocks, receiverKey, 0, layout.InterfaceOffsets, singleAssignments))
        {
            return null;
        }

        if (FindFastPathInterface(blocks, singleAssignments, assignments) is not { } named)
        {
            return null;
        }

        // 遍历 interfaceOffsets 的快路径里，匹配接口后取 pair.offset（vtable 基槽），
        // methodPtr = vtable[baseSlot + methodSlot]。绝对槽位藏在 call.indirect 的 methodPtr
        // 地址里；没有 metadata.type 旁的 slot 佐证时，就照「布局基址 + 槽宽」反推。
        // 这一步只做识别：真正的实参切分仍交给上游按签名做。
        var slot = FindFastPathSlot(blocks, layout, singleAssignments);
        return slot is { } s
            ? new DispatchTarget(receiver, named.Name, s, ImmutableArray<SemanticExpression>.Empty, named.Closed)
            : null;
    }

    /// <summary>方法里是否出现 receiver→(klass)→(klass+fieldOffset) 这一级布局访问。</summary>
    private static bool HasLayoutAccess(
        IEnumerable<SemanticBlock> blocks,
        int receiverId,
        long klassOffset,
        long fieldOffset,
        IReadOnlyDictionary<int, SemanticExpression> singleAssignments)
    {
        foreach (var statement in blocks.SelectMany(block => block.Statements))
        {
            var value = statement switch
            {
                SemanticStatement.Assign assign => assign.Value,
                SemanticStatement.Expression expression => expression.Value,
                SemanticStatement.Return returned => returned.Value,
                _ => null
            };
            if (ContainsLayoutLoad(
                    value, receiverId, klassOffset, fieldOffset, singleAssignments, 0))
            {
                return true;
            }
        }

        return false;
    }

    /// <summary>
    /// codegen 常把 <c>interfaceOffsets</c> 嵌进 <c>8 + load.unknown(klass, off)</c>
    /// （指针先落到 pair 的 offset 字段，比较类型时再 <c>ldr [ptr, #-8]</c>）。
    /// 只看语句顶层的 load 会漏掉 2022 的 foreach 快路径。
    /// </summary>
    private static bool ContainsLayoutLoad(
        SemanticExpression? expression,
        int receiverId,
        long klassOffset,
        long fieldOffset,
        IReadOnlyDictionary<int, SemanticExpression> singleAssignments,
        int depth)
    {
        if (expression is null || depth > 10)
        {
            return false;
        }

        switch (expression)
        {
            case SemanticExpression.Local local
                when singleAssignments.TryGetValue(local.Id, out var definition):
                return ContainsLayoutLoad(
                    definition, receiverId, klassOffset, fieldOffset, singleAssignments, depth + 1);
            case SemanticExpression.Binary binary:
                return ContainsLayoutLoad(
                           binary.Left,
                           receiverId,
                           klassOffset,
                           fieldOffset,
                           singleAssignments,
                           depth + 1)
                    || ContainsLayoutLoad(
                           binary.Right,
                           receiverId,
                           klassOffset,
                           fieldOffset,
                           singleAssignments,
                           depth + 1);
            case SemanticExpression.RuntimeIntrinsic { Name: "load.unknown", Arguments.Length: >= 2 } load
                when SmallConstant(load.Arguments[^1]) == fieldOffset:
            {
                var basis = load.Arguments.Length == 2 ? load.Arguments[0] : load.Arguments[^2];
                return ResolvesToReceiverKlass(basis, receiverId, klassOffset, singleAssignments);
            }
            case SemanticExpression.RuntimeIntrinsic intrinsic:
                foreach (var argument in intrinsic.Arguments)
                {
                    if (ContainsLayoutLoad(
                            argument,
                            receiverId,
                            klassOffset,
                            fieldOffset,
                            singleAssignments,
                            depth + 1))
                    {
                        return true;
                    }
                }

                return false;
            default:
                return false;
        }
    }

    /// <summary>这个表达式沿单赋值链是否能解回「receiver 或 receiver->klass」。</summary>
    private static bool ResolvesToReceiverKlass(
        SemanticExpression expression,
        int receiverId,
        long klassOffset,
        IReadOnlyDictionary<int, SemanticExpression> singleAssignments)
    {
        var current = expression;
        for (var depth = 0; depth < 8 && current is not null; depth++)
        {
            switch (current)
            {
                case SemanticExpression.Local local:
                    if (ReceiverKey(local) == receiverId)
                    {
                        return true;
                    }

                    if (singleAssignments.TryGetValue(local.Id, out var definition))
                    {
                        current = definition;
                        continue;
                    }

                    return false;
                case SemanticExpression.Parameter parameter
                    when ReceiverKey(parameter) == receiverId:
                    return true;
                case SemanticExpression.RuntimeIntrinsic { Name: "load.unknown", Arguments.Length: >= 1 } load:
                    // receiver->klass：load.unknown(receiver) 或 load.unknown(receiver, klassOffset)。
                    var first = load.Arguments[0];
                    if (ReceiverKey(first) == receiverId)
                    {
                        return true;
                    }

                    current = first;
                    continue;
                default:
                    return false;
            }
        }

        return false;
    }

    /// <summary>快路径里接口类型靠那条独立的 metadata.type 给出（它同时是 receiver 之外的佐证）。</summary>
    private static (string Name, TypeKey? Closed)? FindFastPathInterface(
        IEnumerable<SemanticBlock> blocks,
        IReadOnlyDictionary<int, SemanticExpression> singleAssignments,
        IReadOnlyDictionary<int, ImmutableArray<SemanticExpression>> assignments)
    {
        (string Name, TypeKey? Closed)? found = null;
        foreach (var statement in blocks.SelectMany(block => block.Statements))
        {
            var value = statement switch
            {
                SemanticStatement.Assign assign => assign.Value,
                SemanticStatement.Expression expression => expression.Value,
                SemanticStatement.ConditionalBranch branch => branch.Condition,
                _ => null
            };
            if (value is null)
            {
                continue;
            }

            foreach (var candidate in FastPathInterfaceCandidates(value))
            {
                if (InterfaceOf(candidate, singleAssignments, assignments) is { } named
                    && !IsDelegateFullName(named.Name))
                {
                    if (found is { } seen && seen != named)
                    {
                        return null;
                    }

                    found = named;
                }
            }
        }

        return found;

        static IEnumerable<SemanticExpression> FastPathInterfaceCandidates(SemanticExpression root)
        {
            yield return root;
            var current = root;
            while (current is SemanticExpression.Unary { Operator: "!" or "cast" or "copy" } u)
            {
                current = u.Operand;
                yield return current;
            }

            if (current is SemanticExpression.Binary { Operator: "==" or "!=", Left: var left, Right: var right })
            {
                for (SemanticExpression? l = left; l is not null; l = l is SemanticExpression.Unary { Operator: "!" or "cast" or "copy" } ul ? ul.Operand : null)
                {
                    yield return l;
                }

                for (SemanticExpression? r = right; r is not null; r = r is SemanticExpression.Unary { Operator: "!" or "cast" or "copy" } ur ? ur.Operand : null)
                {
                    yield return r;
                }
            }
        }
    }

    /// <summary>
    /// 快路径的 slot 来自 methodPtr 的地址常量：<c>klass + Vtable + (baseSlot+slot)×16 + 8</c>。
    /// 在 <c>arm64.add</c>/<c>ptr.add</c> 或 load 的地址里找符合布局基址的常量，反推出槽号。
    /// 反推不出（地址被拆成多步、或不含布局基址）就返回 null。
    /// </summary>
    private static int? FindFastPathSlot(
        IEnumerable<SemanticBlock> blocks,
        InterfaceDispatchFacts layout,
        IReadOnlyDictionary<int, SemanticExpression> singleAssignments)
    {
        int? agreed = null;
        foreach (var statement in blocks.SelectMany(block => block.Statements))
        {
            var value = statement switch
            {
                SemanticStatement.Assign assign => assign.Value,
                SemanticStatement.Expression expression => expression.Value,
                SemanticStatement.Return returned => returned.Value,
                _ => null
            };
            if (value is null)
            {
                continue;
            }

            if (TryFastPathSlot(value, layout, singleAssignments) is { } slot)
            {
                if (agreed is not null && agreed != slot) return null;
                agreed = slot;
            }
        }

        return agreed;
    }

    private static int? FindVtableSlotConstant(
        SemanticExpression? expression,
        InterfaceDispatchFacts layout,
        IReadOnlyDictionary<int, SemanticExpression> singleAssignments,
        int depth)
    {
        if (expression is null || depth > 12)
        {
            return null;
        }

        switch (expression)
        {
            case SemanticExpression.Local local
                when singleAssignments.TryGetValue(local.Id, out var definition):
                return FindVtableSlotConstant(definition, layout, singleAssignments, depth + 1);
            case SemanticExpression.Binary { Operator: "+" or "add" } binary:
                // klass + N：N 拆掉 vtable 基址与 method_ptr 偏移后应被槽宽整除。
                // 常量可能在左（`312 + (klass + (off << 4))`）也可能在右。
                if (BinaryAddendConstant(binary) is { } raw
                    && raw >= layout.Vtable
                    && SlotFromVtableOffset(raw, layout) is { } constantSlot)
                {
                    return constantSlot;
                }

                return FindVtableSlotConstant(binary.Left, layout, singleAssignments, depth + 1)
                    ?? FindVtableSlotConstant(binary.Right, layout, singleAssignments, depth + 1);
            case SemanticExpression.RuntimeIntrinsic intrinsic:
                foreach (var argument in intrinsic.Arguments)
                {
                    if (FindVtableSlotConstant(argument, layout, singleAssignments, depth + 1)
                        is { } slot)
                    {
                        return slot;
                    }
                }

                return null;
            default:
                return null;
        }
    }

    private static int? BinaryAddendConstant(SemanticExpression.Binary binary)
    {
        if (binary.Right is SemanticExpression.Constant { Value: { } right }
            && TryConvertToInt(right) is { } rightValue)
        {
            return rightValue;
        }

        if (binary.Left is SemanticExpression.Constant { Value: { } left }
            && TryConvertToInt(left) is { } leftValue)
        {
            return leftValue;
        }

        return null;
    }

    private static int? SlotFromVtableOffset(int raw, InterfaceDispatchFacts layout)
    {
        if (layout.InterfaceOffsetPairSize <= 0 || raw < layout.Vtable)
        {
            return null;
        }

        var delta = raw - (int)layout.Vtable;
        // 画像里的 vtable 基址本身不是槽号。foreach 快路径是
        // `312 + (klass + (offset+slot)<<4)`，312 出现在 MoveNext 和 Current 里。
        if (delta == 0)
        {
            return null;
        }

        if (delta % (int)layout.InterfaceOffsetPairSize == 0)
        {
            var slot = delta / (int)layout.InterfaceOffsetPairSize;
            return slot is >= 0 and < ushort.MaxValue ? slot : null;
        }

        var methodOffset = InvokeDataMethodOffset(layout);
        if (delta >= methodOffset && (delta - methodOffset) % (int)layout.InterfaceOffsetPairSize == 0)
        {
            var slot = (delta - methodOffset) / (int)layout.InterfaceOffsetPairSize;
            return slot is >= 0 and < ushort.MaxValue ? slot : null;
        }

        return null;
    }

    /// <summary>
    /// 快路径循环：<c>vtable[interfaceOffsets[i].offset + slot]</c>。slot 是编译期
    /// 常量，出现在 <c>(slot + pair.offset) &lt;&lt; 4</c> 或
    /// <c>arm64.add(klass, slot + pair.offset)</c>（比例寻址，尺度=pair 宽）里。
    /// 不能把画像里的 vtable 基址当成 slot 0。
    /// </summary>
    private static int? FindInterfaceSlotAddend(
        SemanticExpression? expression,
        InterfaceDispatchFacts layout,
        IReadOnlyDictionary<int, SemanticExpression> singleAssignments,
        int depth)
    {
        if (expression is null || depth > 12 || layout.InterfaceOffsetPairSize <= 0)
        {
            return null;
        }

        if (ContainsAdditiveConstant(expression, layout.Vtable, singleAssignments, 0)
            && TrySlotFromShiftedPairOffset(expression, layout, singleAssignments, 0) is { } slot)
        {
            return slot;
        }

        return expression switch
        {
            SemanticExpression.Local local
                when singleAssignments.TryGetValue(local.Id, out var definition) =>
                FindInterfaceSlotAddend(definition, layout, singleAssignments, depth + 1),
            SemanticExpression.Binary binary =>
                FindInterfaceSlotAddend(binary.Left, layout, singleAssignments, depth + 1)
                ?? FindInterfaceSlotAddend(binary.Right, layout, singleAssignments, depth + 1),
            SemanticExpression.RuntimeIntrinsic intrinsic =>
                intrinsic.Arguments
                    .Select(argument => FindInterfaceSlotAddend(
                        argument, layout, singleAssignments, depth + 1))
                    .FirstOrDefault(found => found is not null),
            _ => null
        };
    }

    private static int? TrySlotFromShiftedPairOffset(
        SemanticExpression expression,
        InterfaceDispatchFacts layout,
        IReadOnlyDictionary<int, SemanticExpression> singleAssignments,
        int depth)
    {
        if (depth > 12)
        {
            return null;
        }

        switch (expression)
        {
            case SemanticExpression.Local local
                when singleAssignments.TryGetValue(local.Id, out var definition):
                return TrySlotFromShiftedPairOffset(
                    definition, layout, singleAssignments, depth + 1);
            case SemanticExpression.Binary { Operator: "<<" } shift
                when SmallConstant(shift.Right) is { } bits
                    && (1L << bits) == layout.InterfaceOffsetPairSize:
                return TrySlotFromPairIndex(shift.Left, singleAssignments, 0);
            case SemanticExpression.Binary binary:
                return TrySlotFromShiftedPairOffset(
                           binary.Left, layout, singleAssignments, depth + 1)
                    ?? TrySlotFromShiftedPairOffset(
                           binary.Right, layout, singleAssignments, depth + 1);
            case SemanticExpression.RuntimeIntrinsic
            {
                Name: "arm64.add" or "ptr.add",
                Arguments.Length: 2
            } add:
                return TrySlotFromPairIndex(add.Arguments[1], singleAssignments, 0)
                    ?? TrySlotFromShiftedPairOffset(
                        add.Arguments[0], layout, singleAssignments, depth + 1)
                    ?? TrySlotFromShiftedPairOffset(
                        add.Arguments[1], layout, singleAssignments, depth + 1);
            case SemanticExpression.RuntimeIntrinsic intrinsic:
                foreach (var argument in intrinsic.Arguments)
                {
                    if (TrySlotFromShiftedPairOffset(
                            argument, layout, singleAssignments, depth + 1) is { } slot)
                    {
                        return slot;
                    }
                }

                return null;
            default:
                return null;
        }
    }

    private static int? TrySlotFromPairIndex(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> singleAssignments,
        int depth)
    {
        var current = expression;
        for (var step = 0; step < 8 && current is not null; step++)
        {
            switch (current)
            {
                case SemanticExpression.Local local
                    when singleAssignments.TryGetValue(local.Id, out var definition):
                    current = definition;
                    continue;
                case SemanticExpression.Unary { Operator: "cast" or "copy" or "truncate" or "zero_extend" or "sign_extend" } u:
                    current = u.Operand;
                    continue;
                case SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.unknown" or "load.compound"
                } loaded when (loaded.Arguments.Length == 1
                        || (loaded.Arguments.Length == 2 && SmallConstant(loaded.Arguments[1]) is 0 or 8))
                    && !IsObjectKlassLoad(loaded):
                    return 0;
                case SemanticExpression.Binary { Operator: "+" or "add" } binary:
                    if (SmallConstant(binary.Left) is { } left
                        && IsPairOffsetLoad(binary.Right, singleAssignments, depth + 1))
                    {
                        return left;
                    }

                    if (SmallConstant(binary.Right) is { } right
                        && IsPairOffsetLoad(binary.Left, singleAssignments, depth + 1))
                    {
                        return right;
                    }

                    return TrySlotFromPairIndex(binary.Left, singleAssignments, depth + 1)
                        ?? TrySlotFromPairIndex(binary.Right, singleAssignments, depth + 1);
                default:
                    return IsPairOffsetLoad(current, singleAssignments, depth) ? 0 : null;
            }
        }

        return null;
    }

    private static bool IsPairOffsetLoad(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> singleAssignments,
        int depth)
    {
        var current = expression;
        for (var step = 0; step < 6 && current is not null && depth + step < 12; step++)
        {
            switch (current)
            {
                case SemanticExpression.Local local
                    when singleAssignments.TryGetValue(local.Id, out var definition):
                    current = definition;
                    continue;
                case SemanticExpression.Unary { Operator: "cast" or "copy" or "truncate" or "zero_extend" or "sign_extend" } u:
                    current = u.Operand;
                    continue;
                case SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.unknown" or "load.compound"
                } loaded when (loaded.Arguments.Length == 1
                        || (loaded.Arguments.Length == 2 && SmallConstant(loaded.Arguments[1]) is 0 or 8))
                    && !IsObjectKlassLoad(loaded):
                    return true;
                default:
                    return false;
            }
        }

        return false;
    }

    /// <summary>
    /// <c>ldr [obj]</c> 是 <c>obj-&gt;klass</c>。pair.offset 的一参 load 基址是整数游标。
    /// 把 klass 读当成 slot 0 时，常量槽号会被丢掉。
    /// </summary>
    private static bool IsObjectKlassLoad(SemanticExpression.RuntimeIntrinsic load) =>
        load.Arguments[0].Type is TypeConstraint.ManagedReference
        || load.Arguments[0] is SemanticExpression.Field { Type: TypeConstraint.ManagedReference }
        || load.Arguments[0] is SemanticExpression.Parameter { Type: TypeConstraint.ManagedReference };

    private static bool ContainsAdditiveConstant(
        SemanticExpression expression,
        long expected,
        IReadOnlyDictionary<int, SemanticExpression> singleAssignments,
        int depth)
    {
        var constants = new List<long>();
        CollectAdditiveConstants(expression, singleAssignments, constants, depth);
        return constants.Contains(expected);
    }

    /// <summary>
    /// 接收者可能是局部，也可能是方法参数（<c>HandleGrab(item)</c> 里的 <c>item</c>）。
    /// 参数下标编成负数，避免和局部 id 撞车。
    /// </summary>
    /// <summary>
    /// 接收者的身份键。局部按 id、形参按负下标；字段读（`this._currentTool`：字段值被拷贝传播进每个用点之后，
    /// klass 读与 blr 的接收者都是同一个字段表达式）按结构哈希落到 -1_000_000 以下的一段——
    /// 键只在一个方法内用来把 klass load / interfaceOffsets / blr 归到同一次派发上。
    /// </summary>
    private static int? ReceiverKey(SemanticExpression? expression) => expression switch
    {
        SemanticExpression.Local local => local.Id,
        SemanticExpression.Parameter parameter => -1 - parameter.Index,
        SemanticExpression.Unary { Operator: "box", Operand: var inner } => ReceiverKey(inner),
        SemanticExpression.Field field when IsStableFieldReceiver(field) =>
            -1_000_000 - (int)((uint)FieldReceiverHash(field) & 0x3FFF_FFFF),
        _ => null
    };

    private static bool IsStableFieldReceiver(SemanticExpression.Field field) =>
        field.Receiver is null
        || field.Receiver is SemanticExpression.Parameter
        || field.Receiver is SemanticExpression.Local
        || field.Receiver is SemanticExpression.Field nested && IsStableFieldReceiver(nested);

    private static int FieldReceiverHash(SemanticExpression.Field field)
    {
        var hash = HashCode.Combine(field.Key.DeclaringType.Namespace, field.Key.DeclaringType.Name, field.Key.Name, field.IsStatic);
        return field.Receiver switch
        {
            null => hash,
            SemanticExpression.Parameter parameter => HashCode.Combine(hash, 'p', parameter.Index),
            SemanticExpression.Local local => HashCode.Combine(hash, 'l', local.Id),
            SemanticExpression.Field nested => HashCode.Combine(hash, 'f', FieldReceiverHash(nested)),
            _ => hash
        };
    }

    /// <summary>
    /// 接口 pair 的 <c>ldr [p, #-8]</c> 在语义层常是无符号补码
    /// <c>18446744073709551608</c>，不是小于 4096 的正槽号。
    /// </summary>
    private static int? SignedDisplacement(SemanticExpression expression)
    {
        if (SmallConstant(expression) is { } positive)
        {
            return positive;
        }

        return SemanticConstants.TryInt64(expression, out var bits)
            && bits is >= int.MinValue and <= int.MaxValue
            ? (int)bits
            : null;
    }

    private static int? SmallConstant(SemanticExpression expression) =>
        expression is SemanticExpression.Constant { Value: { } value }
        && TryConvertToInt(value) is { } slot
        && slot is >= 0 and < 4096
            ? slot
            : null;

    private static int? TryConvertToInt(object value) => value switch
    {
        int i => i,
        long l when l is >= int.MinValue and <= int.MaxValue => (int)l,
        uint u when u <= int.MaxValue => (int)u,
        ulong u when u <= int.MaxValue => (int)u,
        short s => s,
        ushort s => s,
        byte b => b,
        sbyte b => b,
        _ => null
    };

    /// <summary>
    /// 从内联接口调用里切出真正的用户参数。
    ///
    /// <c>blr</c> 的输入顺序是 AAPCS64 的 <c>x0–x7, v0–v7</c> 再加目标指针。没用到的
    /// 寄存器在 lowering 里会被丢掉，于是 <c>v0</c> 会紧挨着 methodPtr。旧逻辑把
    /// 「倒数第二个」当成隐藏 <c>MethodInfo*</c>，浮点实参就会和
    /// <c>VirtualInvokeData.method</c> 换位。
    ///
    /// 正确切分：末尾是 methodPtr；与它同一次 <c>ldp</c> 拆出来的
    /// <c>load.compound_part(_, 1)</c> 才是隐藏 MethodInfo*；剩下的按声明类型把
    /// GPR 实参和 SIMD 实参对回去。对不上再退回「末尾两槽固定是隐藏+指针」。
    /// </summary>
    private ImmutableArray<SemanticExpression>? TryExtractUserArguments(
        SemanticExpression.RuntimeIntrinsic call,
        DispatchMethodInfo info,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IAbiLayoutClassifier? abi = null,
        ImmutableArray<SemanticExpression> extras = default)
    {
        var arguments = call.Arguments;
        while (arguments.Length >= 4 && SameExpression(arguments[^1], arguments[^2]))
        {
            arguments = arguments[..^1];
        }

        // blr 的目标寄存器（x2 / x3…）也在整数实参格里：那一格是 methodPtr 的现场快照，不是用户实参——
        // 托管实参不会是代码地址。浮点实参排在整数格后面时，它和末尾的目标不相邻，上面的去重够不着。
        if (arguments.Length >= 3)
        {
            var target = arguments[^1];
            var middle = arguments[1..^1].RemoveAll(argument => SameExpression(argument, target));
            if (middle.Length != arguments.Length - 2)
            {
                arguments = [arguments[0], .. middle, target];
            }
        }

        t_abiGaveUp = null;
        if (TryExtractByRegisters(call, info, abi, assignments: assignments) is { } byRegisters)
        {
            return byRegisters;
        }

        // 签名和各实参所在的寄存器都清楚，却有形参取不出值（寄存器在调用前没有定义、HFA 的几格拼不成一颗、栈上那格没找到）：
        // 这次不绑。下面按位置的旧逻辑不看寄存器——浮点形参会拿到整数寄存器里的值、后面的形参整排错位，
        // 同一块里别处存过的一颗同型 HFA 会被当成这次的实参（g9 ThemeSettings.Apply：`CrossFadeColor(graphic.color, 0f, true, true)`
        // 成了 `CrossFadeColor(highlightedColor, 1f, true, false)`，四个实参错了三个）。留成间接调用，后面的派发趟再绑。
        var gaveUp = t_abiGaveUp;
        if (gaveUp is not null && !s_traceAbiBind)
        {
            return null;
        }

        var previousFloats = t_floatRegisters;
        t_floatRegisters = call.FloatRegisters;
        try
        {
            var positional = TryExtractByInvokeData(arguments, info, assignments, abi, extras)
                ?? (SliceTrailingHidden(arguments, info.ParameterCount) is { } sliced
                    ? BindPackedUserArguments(sliced, info, assignments, abi, extras) ?? sliced
                    : (ImmutableArray<SemanticExpression>?)null);
            if (gaveUp is null)
            {
                return positional;
            }

            // IL2CPP_TRACE_ABIBIND：旧逻辑在这里本来会绑成什么（普查用，不采用）。它什么都绑不出时不列。
            if (positional is { } bound)
            {
                Console.Error.WriteLine(
                    $"[abibind-positional] {info.Method.DeclaringType.FullName}::{info.Name} 原因={gaveUp} 旧结果="
                    + string.Join(" | ", bound.Select(SemanticDump.Expression)));
            }

            return null;
        }
        finally
        {
            t_floatRegisters = previousFloats;
        }
    }

    /// <summary>最近一次按寄存器绑定放弃的原因类别（签名与寄存器标注都齐、却有形参取不出值）；不适用（没有标注 / 签名不全）为 null。</summary>
    private string? t_abiGaveUp;

    /// <summary>
    /// 按 AAPCS64 精确绑定：把签名（this + 形参 + 隐藏的 MethodInfo*）落到寄存器上，按降层记下的寄存器号
    /// （<see cref="SemanticExpression.RuntimeIntrinsic.ArgumentRegisters"/>）逐个形参取值。占两个 GPR 的 9–16 字节复合值
    /// 按字段布局就地打包，HFA 取连续的 v 寄存器（上一次调用留在 v 里的值也算，见 FloatRegisters）。
    /// 以前按实参在列表里的位置对形参：寄存器被丢掉一个、或有个结构体占了两个寄存器，后面的实参就整体错位
    /// （<c>OpenCmpSettingsScreen(bool, DataScreenInfo, …)</c> 把结构体的两个引用字段当成两个实参）。
    /// 形参类型说不清、实参没带寄存器标注（别的趟改过实参表）时不适用，交回按位置的旧逻辑；适用却有形参取不出值
    /// （寄存器在调用前没有定义、HFA 的几格拼不成一颗、栈上那格没找到）时这次不绑，也不交给旧逻辑（见 <see cref="t_abiGaveUp"/>）。
    /// </summary>
    private static readonly bool s_traceAbiBind = Environment.GetEnvironmentVariable("IL2CPP_TRACE_ABIBIND") is "1" or "2";

    /// <summary>IL2CPP_TRACE_ABIBIND=1 时连绑成的也列；=2 只列放弃的和旧逻辑本来会绑成的（整镜像普查用，量小）。</summary>
    private static readonly bool s_traceAbiBound = Environment.GetEnvironmentVariable("IL2CPP_TRACE_ABIBIND") == "1";

    /// <summary>IL2CPP_TRACE_VDISPATCH=1：每个直接虚调用候选的槽号、接收者静态类型、按槽定到的方法与实参切分结果。</summary>
    private static readonly bool s_traceDirectVirtual = Environment.GetEnvironmentVariable("IL2CPP_TRACE_VDISPATCH") == "1";

    /// <summary>IL2CPP_TRACE_ABIBIND=1：按寄存器绑定放弃的原因（<paramref name="kind"/> 非空：签名与标注都齐，这次不绑；空：不适用，退回按位置）。</summary>
    private ImmutableArray<SemanticExpression>? AbiGiveUp(DispatchMethodInfo info, string reason, string? kind = null)
    {
        t_abiGaveUp = kind;
        if (s_traceAbiBound)
        {
            Console.Error.WriteLine($"[abibind] {info.Method.DeclaringType.FullName}::{info.Name} {(kind is null ? "退回按位置" : "这次不绑")}：{reason}");
        }

        return null;
    }

    /// <summary>
    /// 按值传的形参在 AAPCS64 里的形状。不是 HFA 的 9–16 字节值类型占连续两个通用寄存器（与按值返回同一条规则，
    /// 泛型实例按实参重排体积）；<see cref="IAbiLayoutClassifier.Classify"/> 对它们给的是一枚指针（别处按那个形状工作），
    /// 照那个排会让后面的实参整排错一位。
    /// </summary>
    private static Disassembly.Aapcs64Type ParameterAbiType(TypeConstraint type, IAbiLayoutClassifier abi) =>
        abi.ClassifyParameter(type);

    /// <summary>
    /// extern 方法（icall）的本机函数：实参就是（this）+ 各形参，按 AAPCS64 排，没有托管方法末尾那颗隐藏的 <c>MethodInfo*</c>
    /// （il2cpp 生成的包装体：<c>_il2cpp_icall_func(实参…)</c>）。按寄存器标注逐个形参取值；标注不全、形参类型说不清或有形参取不出值时为 null。
    /// </summary>
    internal static (SemanticExpression? Receiver, ImmutableArray<SemanticExpression> Arguments)? BindNativeCall(
        SemanticExpression.RuntimeIntrinsic call,
        DispatchMethodInfo info,
        IAbiLayoutClassifier? abi,
        IInstanceFieldLookup? fields,
        bool emitStackPlaceholders = false,
        bool isTailCall = false)
    {
        if (info.IsStatic is not { } isStatic)
        {
            return null;
        }

        var run = new VirtualDispatchFolding { t_instanceFields = fields };
        if (run.TryExtractByRegisters(
                call,
                info,
                abi,
                hasThis: !isStatic,
                hasRuntimeMethod: false,
                emitStackPlaceholders: emitStackPlaceholders,
                isTailCall: isTailCall) is not { } arguments)
        {
            return null;
        }

        if (isStatic)
        {
            return (null, arguments);
        }

        var at = call.ArgumentRegisters.IndexOf("x0");
        return at >= 0 ? (call.Arguments[at], arguments) : null;
    }
}
