using System.Collections.Immutable;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Analysis;

/// <summary>从没提升的栈格读回：那一格的全部写（各自的值）、这次读的字节宽、是不是带符号扩展的读。</summary>
internal sealed record StackReload(ImmutableArray<SsaValueId> Writers, int Size, bool Signed)
{
    /// <summary>正好写这一格（这一路）的全部写，值是写的哪个输入。</summary>
    internal IReadOnlyDictionary<SsaOperation, int> Exact { get; init; } = new Dictionary<SsaOperation, int>();
}

/// <summary>
/// 没提升成变量的栈格上的读回：到达这次读的那几次写各存了什么值。给按寄存器下标访问的帧对象求下标的值集
/// （<see cref="StackSlotAnalyzer.CheckIndexedExtents"/>），也给 <see cref="StackReloadForwarding"/> 把读回换成存进去的那个值。
/// </summary>
internal sealed class StackReloadAnalysis(SsaMethod method, StackSlotAnalysisResult stack)
{
    private readonly Dictionary<SsaValueId, StackReload?> _reloads = [];

    public StackReload? Reload(SsaValueId value, SsaOperation load)
    {
        if (!_reloads.TryGetValue(value, out var known))
        {
            _reloads[value] = known = ComputeReload(value, load);
        }

        return known;
    }

    /// <summary>
    /// 从没提升成变量的栈格读回（溢出再读回：IL2CPP 的 ExceptionSupportStack 入栈前把旧计数 `str x9, [sp, #0x20]` 存一份，
    /// 落地点 `ldr x8, [sp, #0x20]` 读回来写回 m_count；同一格还被 `ldp x0, x8, [sp, #0x18]` 成对读过，与相邻的格重叠，没有提升）：
    /// 读到的是写进那一格的某一次值。成立的条件全是机器层事实：方法里没有说不清的栈访存、这一格不在任何逃逸区间里（被调方写不到），
    /// 碰到这一格的写全是立即数位移、范围正好就是这一格（成对写按路算），而且每条路上读之前都写过它（否则读到的是入口的旧内容）。
    /// 以前这种读回一律当「说不清」，那个下标对象只能按保守区间，紧跟的 m_count 跟着不提升（game_9 Newtonsoft 的
    /// PopulateList / PopulateDictionary 等：异常栈的计数留成帧上的 load.unknown）。
    /// </summary>
    private StackReload? ComputeReload(SsaValueId value, SsaOperation load)
    {
        if (stack.HasUnknownStackAccess
            || !stack.Accesses.TryGetValue(load.SourceOperation, out var access)
            || access.Kind != StackAccessKind.Load
            || IsVolatileOrAtomicOperation(load)
            || (access.IsVolatileOrAtomic && load.Attributes?.GetValueOrDefault("pair") != "true"))
        {
            return null;
        }

        var lanes = load.Attributes?.GetValueOrDefault("pair") == "true" ? 2 : 1;
        var lane = load.Outputs.IndexOf(value);
        if (lane < 0 || lane >= lanes || access.Slot.Size % lanes != 0)
        {
            return null;
        }

        var size = access.Slot.Size / lanes;
        var start = access.Slot.Offset + lane * size;
        var end = start + size;
        // 若方法同时经不同栈基址（如 sp 与 fp/x29）访问/逃逸栈帧，不同基址间的字节可能别名，保守拒绝按单一基址转发。
        if (stack.Slots.Values.Any(info => info.Escapes && (info.Slot.Base != access.Slot.Base || (info.Slot.Offset < end && start < info.Slot.End))))
        {
            return null;
        }

        // 这一格的每次写：位移与宽正好就是这一格（成对写按路）；碰到这一格又不是正好这一格的写说不清（部分覆盖）。
        var exact = new Dictionary<SsaOperation, int>(ReferenceEqualityComparer.Instance);
        foreach (var operation in method.Blocks.Values.SelectMany(block => block.Operations))
        {
            if (operation.Opcode != MachineOpcode.Store
                || !stack.Accesses.TryGetValue(operation.SourceOperation, out var store))
            {
                continue;
            }

            if (store.Slot.Base != access.Slot.Base)
            {
                return null;
            }

            if (store.Slot.Offset >= end || start >= store.Slot.End)
            {
                continue;
            }

            if (IsVolatileOrAtomicOperation(operation))
            {
                return null;
            }

            var pair = operation.Attributes?.GetValueOrDefault("pair") == "true";
            var storeLanes = pair ? 2 : 1;
            var storeSize = store.Slot.Size / storeLanes;
            var hit = Enumerable.Range(0, storeLanes).FirstOrDefault(index => store.Slot.Offset + index * storeSize == start && storeSize == size, -1);
            var input = hit < 0 ? -1 : pair ? hit : store.ValueInputIndex ?? -1;
            if (input < 0 || input >= operation.Inputs.Length)
            {
                return null;
            }

            exact[operation] = input;
        }

        var mnemonic = load.Attributes?.GetValueOrDefault("mnemonic") ?? string.Empty;
        return ReachingStores(load, exact) is { Count: > 0 } reaching
            ? new StackReload(
                [.. reaching.Select(store => store.Inputs[exact[store]])],
                size,
                mnemonic.StartsWith("ldrs", StringComparison.Ordinal) || mnemonic.StartsWith("ldurs", StringComparison.Ordinal) || mnemonic == "ldpsw")
            {
                Exact = exact
            }
            : null;
    }

    private Dictionary<BlockId, List<(BlockId Source, bool Exceptional)>>? _predecessors;

    /// <summary>
    /// 到达这次读的那几次写：从读往回沿每条路走，碰到这一格的写就停在那里。走到方法入口还没碰到写（那条路上读到的是入口的旧内容）、
    /// 路太多时说不清。异常边上抛出点是块里的调用（IL2CPP 的异常都从调用抛出：空引用、越界也是先调 raise 的 helper），
    /// 从每次调用之前往回走。栈着色让几颗寿命不相交的变量共用这一格：只认到达这次读的写，别的变量写进来的值不算。
    /// </summary>
    /// <summary>
    /// 读到的仍是写进去的那一次值：从这次读往回走到每次到达的写，路上没有再执行 <paramref name="definition"/>（存进去的那个 SSA 值的定义）。
    /// 循环里值先被存、定义又执行一次才读的话，SSA 名字说的是新值，那一格里还是旧值。
    /// </summary>
    public bool StaysCurrent(SsaOperation load, StackReload reload, SsaOperation? definition) =>
        ReachingStores(load, reload.Exact, definition) is { Count: > 0 };

    private HashSet<SsaOperation>? ReachingStores(SsaOperation load, IReadOnlyDictionary<SsaOperation, int> stores, SsaOperation? forbidden = null)
    {
        if (_predecessors is null)
        {
            _predecessors = method.Blocks.Keys.ToDictionary(id => id, _ => new List<(BlockId, bool)>());
            foreach (var block in method.Blocks.Values)
            {
                IEnumerable<(BlockId Target, bool Exceptional)> successors = block.Edges.IsDefaultOrEmpty
                    ? block.Successors.Select(target => (target, false))
                    : block.Edges.Where(edge => edge.Target is not null).Select(edge => (edge.Target!.Value, edge.Kind == ControlFlowEdgeKind.Exception));
                foreach (var (target, exceptional) in successors.Distinct())
                {
                    _predecessors.GetValueOrDefault(target)?.Add((block.Id, exceptional));
                }
            }
        }

        var home = method.Blocks.Values.FirstOrDefault(block => block.Operations.Any(operation => ReferenceEquals(operation, load)));
        if (home is null)
        {
            return null;
        }

        var found = new HashSet<SsaOperation>(ReferenceEqualityComparer.Instance);
        var seen = new HashSet<(BlockId, int)>();
        var pending = new Stack<(BlockId Block, int Before)>();
        pending.Push((home.Id, home.Operations.IndexOf(load)));
        var budget = 20_000;
        while (pending.TryPop(out var item))
        {
            if (!seen.Add(item))
            {
                continue;
            }

            if (--budget < 0 || !method.Blocks.TryGetValue(item.Block, out var block))
            {
                return null;
            }

            var stopped = false;
            for (var index = item.Before - 1; index >= 0; index--)
            {
                if (stores.ContainsKey(block.Operations[index]))
                {
                    found.Add(block.Operations[index]);
                    stopped = true;
                    break;
                }

                if (forbidden is not null && ReferenceEquals(block.Operations[index], forbidden))
                {
                    return null;
                }
            }

            if (stopped)
            {
                continue;
            }

            if (item.Block == method.EntryBlock)
            {
                return null;
            }

            foreach (var (source, exceptional) in _predecessors.GetValueOrDefault(item.Block, []))
            {
                if (!method.Blocks.TryGetValue(source, out var predecessor))
                {
                    return null;
                }

                if (!exceptional)
                {
                    pending.Push((source, predecessor.Operations.Length));
                    continue;
                }

                var pushedCallSite = false;
                for (var index = 0; index < predecessor.Operations.Length; index++)
                {
                    if (predecessor.Operations[index].Opcode is MachineOpcode.Call or MachineOpcode.TailCall)
                    {
                        pending.Push((source, index));
                        pushedCallSite = true;
                    }
                }

                // 异常前驱块里若无 Call（如陷入异常指令 / 显式 Throw），块入口处的状态也能经异常边到达落地点。
                if (!pushedCallSite)
                {
                    pending.Push((source, 0));
                }
            }
        }

        return found;
    }

    private static bool IsVolatileOrAtomicOperation(SsaOperation operation) =>
        operation.Attributes?.GetValueOrDefault("volatile") == "true"
        || operation.Attributes?.ContainsKey("atomic") == true
        || operation.Attributes?.ContainsKey("memory-order") == true;
}
