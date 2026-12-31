using System.Collections.Immutable;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Analysis;

/// <summary>
/// 7 分区字节精确内存模型（Phase 2B）：
/// 彼此互不别名（除 <see cref="Unknown"/> 保守覆盖所有可变分区外），
/// 并通过 <see cref="ByteInterval"/> 精确刻画同分区内重叠字段、联合体（<c>[FieldOffset]</c>）、
/// 部分写与宽写（<c>stp</c> / <c>str q</c>）。
/// </summary>
public enum MemoryPartitionKind
{
    /// <summary>函数入口固定栈帧：<c>sp#0 + offset</c>。</summary>
    StaticFrame = 0,

    /// <summary>运行期动态栈分配（<c>sub sp, sp, alignedSize</c> / FGS <c>alloca</c> 缓冲）：按分配点隔离，绝不整函数放弃。</summary>
    DynamicAlloca = 1,

    /// <summary>托管堆对象实例（按 SSA 根值分组）。</summary>
    HeapObject = 2,

    /// <summary>托管数组元素区（按 SSA 根值分组）。</summary>
    Array = 3,

    /// <summary>静态字段存储块（按静态字段块根分组）。</summary>
    StaticFields = 4,

    /// <summary>只读/初始化一次的运行时结构（Il2CppClass / MethodInfo / RGCTX / FieldInfo）。</summary>
    RuntimeStruct = 5,

    /// <summary>ELF .rodata 只读常量区。</summary>
    Rodata = 6,

    /// <summary>未知/逃逸指针：保守与所有可变分区形成别名边。</summary>
    Unknown = 7
}

/// <summary>规范化内存分区键：(分区种类, 根标识)。</summary>
public readonly record struct MemoryPartitionKey(MemoryPartitionKind Kind, int RootId)
{
    public static MemoryPartitionKey Frame { get; } = new(MemoryPartitionKind.StaticFrame, 0);

    public static MemoryPartitionKey Alloca(int siteId) => new(MemoryPartitionKind.DynamicAlloca, siteId);

    public static MemoryPartitionKey Heap(int rootValueId) => new(MemoryPartitionKind.HeapObject, rootValueId);

    public static MemoryPartitionKey ArrayOf(int rootValueId) => new(MemoryPartitionKind.Array, rootValueId);

    public static MemoryPartitionKey Statics(int rootValueId) => new(MemoryPartitionKind.StaticFields, rootValueId);

    public static MemoryPartitionKey Runtime(int rootValueId) => new(MemoryPartitionKind.RuntimeStruct, rootValueId);

    public static MemoryPartitionKey ReadOnlyData { get; } = new(MemoryPartitionKind.Rodata, 0);

    public static MemoryPartitionKey UnknownAny { get; } = new(MemoryPartitionKind.Unknown, 0);

    public bool IsImmutable => Kind is MemoryPartitionKind.Rodata or MemoryPartitionKind.RuntimeStruct;

    public bool MayAlias(MemoryPartitionKey other)
    {
        if (IsImmutable || other.IsImmutable)
        {
            return Kind == other.Kind && RootId == other.RootId;
        }

        if (Kind == MemoryPartitionKind.Unknown || other.Kind == MemoryPartitionKind.Unknown)
        {
            return true;
        }

        if (Kind != other.Kind)
        {
            return false;
        }

        // StaticFrame / DynamicAlloca 按精确站点隔离；HeapObject / Array 若根值未知（RootId == 0）或同根则可能别名。
        return Kind is MemoryPartitionKind.StaticFrame or MemoryPartitionKind.DynamicAlloca
            ? RootId == other.RootId
            : RootId == other.RootId || RootId == 0 || other.RootId == 0;
    }
}

/// <summary>半开字节区间 <c>[Start, Start + Length)</c>；<see cref="IsUnknown"/> 表示动态/索引位移。</summary>
public readonly record struct ByteInterval(long Start, int Length, bool IsUnknown = false)
{
    public static ByteInterval Any { get; } = new(0, 0, true);

    public long End => IsUnknown ? long.MaxValue : Start + Math.Max(1, Length);

    public bool Overlaps(ByteInterval other)
    {
        if (IsUnknown || other.IsUnknown)
        {
            return true;
        }

        return Start < other.End && other.Start < End;
    }

    public bool Covers(ByteInterval other)
    {
        if (IsUnknown || other.IsUnknown)
        {
            return false;
        }

        return Start <= other.Start && End >= other.End;
    }

    public bool ExactMatch(ByteInterval other) =>
        !IsUnknown && !other.IsUnknown && Start == other.Start && Length == other.Length;
}

/// <summary>记录一个动态栈分配点（<c>sub sp, sp, size</c>）的元数据。</summary>
public sealed record DynamicAllocaSite(
    int SiteId,
    BlockId Block,
    OperationId Operation,
    SsaValueId ResultPointer,
    SsaValueId? SizeValue,
    SsaValueId? BasePointer);

/// <summary>SSA 地址值到规范分区 + 常量字节偏移的线性分解结果。</summary>
public readonly record struct PartitionedAddress(
    MemoryPartitionKey Partition,
    long Offset,
    bool HasConstantOffset);

public enum PartitionAccessKind
{
    Load,
    Store,
    CallClobber,
    FenceClobber
}

/// <summary>单条 SSA 内存操作的字节精确分区记录。</summary>
public sealed record PartitionMemoryAccess(
    BlockId Block,
    int OperationIndex,
    OperationId OperationId,
    ulong Address,
    PartitionAccessKind Kind,
    MemoryPartitionKey Partition,
    ByteInterval Interval,
    SsaValueId? Value,
    SsaValueId? SecondaryValue,
    int VersionIn,
    int VersionOut);

/// <summary>在控制流汇合点按分区放置的内存 φ 节点。</summary>
public sealed record PartitionMemoryPhi(
    BlockId Block,
    MemoryPartitionKey Partition,
    int VersionOut,
    ImmutableArray<(BlockId Predecessor, int VersionIn)> Inputs);

/// <summary>到达某次读取的写集合求解结果。</summary>
public enum ReachingStoreStatus
{
    None,
    Exact,
    CoveringSlice,
    ClobberedOrAmbiguous
}

public sealed record ReachingStoreQueryResult(
    ReachingStoreStatus Status,
    PartitionMemoryAccess? Store,
    long SliceByteOffset);

/// <summary>
/// 实时挂在 <see cref="SsaMethod"/> 上的 7 分区字节精确 MemorySSA 产物：
/// 在 <see cref="Pipeline.DefaultSsaAnalysisStage"/> 中对每个方法无条件构造，
/// 无 3M 单元格上限、无 alloca 放弃限制，供语义联立求解引擎与字节精确帧前递直接查询。
/// </summary>
public sealed class BytePartitionedMemorySsa
{
    private readonly Dictionary<MemoryPartitionKey, Dictionary<int, PartitionMemoryAccess>> _defsByPartition;
    private readonly Dictionary<MemoryPartitionKey, Dictionary<int, PartitionMemoryPhi>> _phisByPartition;
    private readonly Dictionary<(BlockId Block, int OpIndex), PartitionMemoryAccess> _accessBySite;
    private readonly ImmutableArray<(long Start, long End)> _escapedFrameRanges;
    private readonly bool _hasUnknownStackAccess;

    internal BytePartitionedMemorySsa(
        ImmutableDictionary<SsaValueId, PartitionedAddress> addresses,
        ImmutableArray<DynamicAllocaSite> allocas,
        ImmutableDictionary<BlockId, ImmutableArray<PartitionMemoryAccess>> accessesByBlock,
        ImmutableDictionary<BlockId, ImmutableArray<PartitionMemoryPhi>> phisByBlock,
        Dictionary<MemoryPartitionKey, Dictionary<int, PartitionMemoryAccess>> defsByPartition,
        Dictionary<MemoryPartitionKey, Dictionary<int, PartitionMemoryPhi>> phisByPartition,
        Dictionary<(BlockId Block, int OpIndex), PartitionMemoryAccess> accessBySite,
        StackSlotAnalysisResult? stackAnalysis = null)
    {
        Addresses = addresses;
        Allocas = allocas;
        AccessesByBlock = accessesByBlock;
        PhisByBlock = phisByBlock;
        _defsByPartition = defsByPartition;
        _phisByPartition = phisByPartition;
        _accessBySite = accessBySite;
        StackAnalysis = stackAnalysis;
        _escapedFrameRanges = stackAnalysis?.EscapeRanges ?? [];
        _hasUnknownStackAccess = stackAnalysis?.HasUnknownStackAccess ?? true;
    }

    public ImmutableDictionary<SsaValueId, PartitionedAddress> Addresses { get; }

    public ImmutableArray<DynamicAllocaSite> Allocas { get; }

    public ImmutableDictionary<BlockId, ImmutableArray<PartitionMemoryAccess>> AccessesByBlock { get; }

    public ImmutableDictionary<BlockId, ImmutableArray<PartitionMemoryPhi>> PhisByBlock { get; }

    public StackSlotAnalysisResult? StackAnalysis { get; }

    public bool TryGetAddress(SsaValueId value, out PartitionedAddress address) =>
        Addresses.TryGetValue(value, out address);

    public bool TryGetAccess(BlockId block, int operationIndex, out PartitionMemoryAccess access) =>
        _accessBySite.TryGetValue((block, operationIndex), out access!);

    /// <summary>
    /// 沿分区 MemorySSA 的版本链向上精确回溯，寻找覆盖 <paramref name="readInterval"/> 的唯一到达存储。
    /// 不重叠的同分区写入（例如相邻字段）会被自动跳过；任何重叠的 clobber 或部分覆盖写都会终止回溯，
    /// 保证在显式 <c>[FieldOffset]</c> 联合体与部分覆盖写下严格 sound。
    /// </summary>
    public ReachingStoreQueryResult QueryReachingStore(
        MemoryPartitionKey partition,
        int startVersion,
        ByteInterval readInterval,
        int maxDepth = 64)
    {
        if (readInterval.IsUnknown || startVersion <= 0)
        {
            return new ReachingStoreQueryResult(ReachingStoreStatus.None, null, 0);
        }

        if (!_defsByPartition.TryGetValue(partition, out var defs))
        {
            defs = null;
        }

        if (!_phisByPartition.TryGetValue(partition, out var phis))
        {
            phis = null;
        }

        var active = new HashSet<int>();
        var resolved = new Dictionary<(int Version, int Depth), ReachingStoreQueryResult>();
        return Walk(startVersion, 0);

        ReachingStoreQueryResult Walk(int version, int depth)
        {
            if (version <= 0 || depth >= maxDepth || !active.Add(version))
            {
                return new ReachingStoreQueryResult(ReachingStoreStatus.None, null, 0);
            }

            // 不同前驱可以追溯到同一支配写。只把当前路径上的回边当作循环。
            if (!resolved.TryGetValue((version, depth), out var result))
            {
                result = Resolve(version, depth);
                resolved[(version, depth)] = result;
            }

            active.Remove(version);
            return result;
        }

        ReachingStoreQueryResult Resolve(int version, int depth)
        {
            if (defs is not null && defs.TryGetValue(version, out var def))
            {
                if (def.Kind == PartitionAccessKind.FenceClobber)
                {
                    if (def.Interval.Overlaps(readInterval))
                    {
                        return new ReachingStoreQueryResult(ReachingStoreStatus.ClobberedOrAmbiguous, def, 0);
                    }

                    return Walk(def.VersionIn, depth + 1);
                }

                if (def.Kind == PartitionAccessKind.CallClobber)
                {
                    if (partition.Kind == MemoryPartitionKind.StaticFrame && !_hasUnknownStackAccess)
                    {
                        var overlapsEscaped = _escapedFrameRanges.Any(range =>
                            readInterval.Start < range.End && range.Start < readInterval.End);
                        if (overlapsEscaped && def.Interval.Overlaps(readInterval))
                        {
                            return new ReachingStoreQueryResult(ReachingStoreStatus.ClobberedOrAmbiguous, def, 0);
                        }

                        return Walk(def.VersionIn, depth + 1);
                    }

                    if (def.Interval.Overlaps(readInterval))
                    {
                        return new ReachingStoreQueryResult(ReachingStoreStatus.ClobberedOrAmbiguous, def, 0);
                    }

                    return Walk(def.VersionIn, depth + 1);
                }

                if (def.Kind == PartitionAccessKind.Store)
                {
                    if (def.Value is null && def.Interval.Overlaps(readInterval))
                    {
                        return new ReachingStoreQueryResult(ReachingStoreStatus.ClobberedOrAmbiguous, def, 0);
                    }

                    if (def.Interval.ExactMatch(readInterval))
                    {
                        return new ReachingStoreQueryResult(ReachingStoreStatus.Exact, def, 0);
                    }

                    if (def.Interval.Covers(readInterval))
                    {
                        return new ReachingStoreQueryResult(
                            ReachingStoreStatus.CoveringSlice,
                            def,
                            readInterval.Start - def.Interval.Start);
                    }

                    if (def.Interval.Overlaps(readInterval))
                    {
                        // 部分重叠（如联合体成员写入只覆盖了一半字节）：严格终止，不伪造完整前递。
                        return new ReachingStoreQueryResult(ReachingStoreStatus.ClobberedOrAmbiguous, def, 0);
                    }

                    // 完全不相交的写入（相邻字段）：安全穿透继续沿版本链向上找。
                    return Walk(def.VersionIn, depth + 1);
                }

                return Walk(def.VersionIn, depth + 1);
            }

            if (phis is not null && phis.TryGetValue(version, out var phi))
            {
                // 仅当所有前驱输入解析到同一个精确存储（同一 SSA 值）时，跨汇合点前递才成立。
                ReachingStoreQueryResult? agreed = null;
                foreach (var (_, predVersion) in phi.Inputs)
                {
                    if (predVersion == version)
                    {
                        continue;
                    }

                    var branch = Walk(predVersion, depth + 1);
                    if (branch.Status is not (ReachingStoreStatus.Exact or ReachingStoreStatus.CoveringSlice)
                        || branch.Store is null)
                    {
                        return new ReachingStoreQueryResult(ReachingStoreStatus.ClobberedOrAmbiguous, null, 0);
                    }

                    if (agreed is null)
                    {
                        agreed = branch;
                    }
                    else if (agreed.Status != branch.Status
                        || agreed.SliceByteOffset != branch.SliceByteOffset
                        || agreed.Store?.Value != branch.Store.Value
                        || agreed.Store?.SecondaryValue != branch.Store.SecondaryValue
                        || agreed.Store?.Interval != branch.Store.Interval)
                    {
                        return new ReachingStoreQueryResult(ReachingStoreStatus.ClobberedOrAmbiguous, null, 0);
                    }
                }

                return agreed ?? new ReachingStoreQueryResult(ReachingStoreStatus.None, null, 0);
            }

            return new ReachingStoreQueryResult(ReachingStoreStatus.None, null, 0);
        }
    }

    public static BytePartitionedMemorySsa Build(
        SsaMethod method,
        ControlFlowGraph graph,
        DominanceInfo dominance) =>
        Build(method, graph, dominance, stackAnalysis: null);

    public static BytePartitionedMemorySsa Build(
        SsaMethod method,
        ControlFlowGraph graph,
        DominanceInfo dominance,
        StackSlotAnalysisResult? stackAnalysis)
    {
        ArgumentNullException.ThrowIfNull(method);
        ArgumentNullException.ThrowIfNull(graph);
        ArgumentNullException.ThrowIfNull(dominance);

        var resolvedStack = stackAnalysis ?? method.StackAnalysis;
        var hasUnknownStackAccess = resolvedStack?.HasUnknownStackAccess ?? true;
        var escapedFrameRanges = resolvedStack?.EscapeRanges ?? [];
        var (addresses, allocas) = AnalyzeAddressesAndAllocas(method, graph, dominance);
        var rawByBlock = ClassifyOperations(method, graph, addresses);
        var allPartitions = rawByBlock.Values.SelectMany(ops => ops)
            .Select(access => access.Partition).Distinct().ToArray();
        var mutable = allPartitions.Where(p => !p.IsImmutable).ToArray();
        var callTargets = !hasUnknownStackAccess && escapedFrameRanges.IsEmpty
            ? mutable.Where(p => p.Kind != MemoryPartitionKind.StaticFrame).ToArray()
            : mutable;
        var unknownStoreTargets = mutable.Where(p => p.Kind != MemoryPartitionKind.Unknown).ToArray();

        // 间接定义必须同时参与 φ 布点和版本重命名，否则单臂写入在汇合处会被遗漏。
        MemoryPartitionKey[] Clobbers(PartitionMemoryAccess access) => access.Kind switch
        {
            PartitionAccessKind.CallClobber => callTargets,
            PartitionAccessKind.FenceClobber => mutable,
            PartitionAccessKind.Store when access.Partition.Kind == MemoryPartitionKind.Unknown => unknownStoreTargets,
            _ => []
        };

        var defBlocksByPartition = allPartitions.ToDictionary(p => p, _ => new HashSet<BlockId>());
        foreach (var (blockId, accesses) in rawByBlock)
        {
            DecompilerCancellation.ThrowIfCancellationRequested();
            foreach (var access in accesses)
            {
                if (access.Kind == PartitionAccessKind.Store)
                {
                    defBlocksByPartition[access.Partition].Add(blockId);
                }

                foreach (var target in Clobbers(access))
                {
                    defBlocksByPartition[target].Add(blockId);
                }
            }
        }

        var phisByBlockBuilder = new Dictionary<BlockId, List<PartitionMemoryPhi>>();
        var phisByPartition = new Dictionary<MemoryPartitionKey, Dictionary<int, PartitionMemoryPhi>>();
        var defsByPartition = new Dictionary<MemoryPartitionKey, Dictionary<int, PartitionMemoryAccess>>();
        var accessBySite = new Dictionary<(BlockId Block, int OpIndex), PartitionMemoryAccess>();
        var finalAccessesByBlock = new Dictionary<BlockId, ImmutableArray<PartitionMemoryAccess>>();

        // 对每个有写入的分区在支配边界上放置 MemoryPhi
        var phiSlots = new Dictionary<(BlockId Block, MemoryPartitionKey Partition), (int VersionOut, Dictionary<BlockId, int> Inputs)>();
        foreach (var (partition, defBlocks) in defBlocksByPartition)
        {
            if (defBlocks.Count == 0)
            {
                continue;
            }

            var worklist = new Queue<BlockId>(defBlocks);
            var queued = new HashSet<BlockId>(defBlocks);
            var placed = new HashSet<BlockId>();
            while (worklist.Count > 0)
            {
                var current = worklist.Dequeue();
                if (!dominance.DominanceFrontiers.TryGetValue(current, out var frontier))
                {
                    continue;
                }

                foreach (var df in frontier)
                {
                    if (!graph.Reachable.Contains(df) || !placed.Add(df))
                    {
                        continue;
                    }

                    phiSlots[(df, partition)] = (0, new Dictionary<BlockId, int>());
                    if (queued.Add(df))
                    {
                        worklist.Enqueue(df);
                    }
                }
            }
        }

        // 沿支配树执行单遍 O(N) 重命名，为每个分区赋予 SSA 内存版本号
        var nextVersion = new Dictionary<MemoryPartitionKey, int>();
        var stacks = new Dictionary<MemoryPartitionKey, Stack<int>>();
        foreach (var p in allPartitions)
        {
            nextVersion[p] = 1;
            var stack = new Stack<int>();
            stack.Push(0);
            stacks[p] = stack;
            defsByPartition[p] = [];
            phisByPartition[p] = [];
        }

        int Peek(MemoryPartitionKey p) => stacks.TryGetValue(p, out var s) && s.Count > 0 ? s.Peek() : 0;
        int PushNew(MemoryPartitionKey p)
        {
            if (!stacks.TryGetValue(p, out var s))
            {
                s = new Stack<int>();
                s.Push(0);
                stacks[p] = s;
                nextVersion[p] = 1;
                defsByPartition[p] = [];
                phisByPartition[p] = [];
            }

            var v = nextVersion[p]++;
            s.Push(v);
            return v;
        }

        void EnterRenameBlock(
            BlockId blockId,
            Stack<(BlockId BlockId, List<MemoryPartitionKey> Pushed, IReadOnlyList<BlockId>? Children, int NextChild)> renameStack)
        {
            var pushed = new List<MemoryPartitionKey>();

            // 1. 给本块头部的 MemoryPhi 分配新版本号
            foreach (var p in allPartitions)
            {
                if (phiSlots.TryGetValue((blockId, p), out var slot))
                {
                    var v = PushNew(p);
                    phiSlots[(blockId, p)] = (v, slot.Inputs);
                    pushed.Add(p);
                }
            }

            // 2. 重命名本块内的加载、存储与 clobber
            if (rawByBlock.TryGetValue(blockId, out var rawOps) && rawOps.Count > 0)
            {
                var builder = ImmutableArray.CreateBuilder<PartitionMemoryAccess>(rawOps.Count);
                foreach (var raw in rawOps)
                {
                    if (raw.Kind == PartitionAccessKind.Store)
                    {
                        var vin = Peek(raw.Partition);
                        var vout = PushNew(raw.Partition);
                        pushed.Add(raw.Partition);
                        var record = raw with { VersionIn = vin, VersionOut = vout };
                        defsByPartition[raw.Partition][vout] = record;
                        builder.Add(record);
                        accessBySite[(blockId, raw.OperationIndex)] = record;
                    }
                    else if (raw.Kind == PartitionAccessKind.Load)
                    {
                        var vin = Peek(raw.Partition);
                        var record = raw with { VersionIn = vin, VersionOut = vin };
                        builder.Add(record);
                        accessBySite[(blockId, raw.OperationIndex)] = record;
                    }

                    foreach (var target in Clobbers(raw))
                    {
                        var vin = Peek(target);
                        var vout = PushNew(target);
                        pushed.Add(target);
                        var record = raw with
                        {
                            Kind = raw.Kind == PartitionAccessKind.Store ? PartitionAccessKind.FenceClobber : raw.Kind,
                            Partition = target,
                            Interval = ByteInterval.Any,
                            Value = null,
                            SecondaryValue = null,
                            VersionIn = vin,
                            VersionOut = vout
                        };
                        defsByPartition[target][vout] = record;
                        builder.Add(record);
                        // 按站点查询保留原始分区，按块枚举可观察每个受影响分区。
                        if (target == raw.Partition)
                        {
                            accessBySite.TryAdd((blockId, raw.OperationIndex), record);
                        }
                    }
                }

                finalAccessesByBlock[blockId] = builder.DrainToImmutable();
            }

            // 3. 填充后继块中 MemoryPhi 来自本前驱块的输入版本号
            if (graph.Successors.TryGetValue(blockId, out var succs))
            {
                foreach (var succ in succs)
                {
                    foreach (var p in allPartitions)
                    {
                        if (phiSlots.TryGetValue((succ, p), out var slot))
                        {
                            slot.Inputs[blockId] = Peek(p);
                        }
                    }
                }
            }

            dominance.DominatorTree.TryGetValue(blockId, out var children);
            renameStack.Push((blockId, pushed, children, 0));
        }

        // 4. 显式栈迭代遍历支配树（避免 1000+ 块深链 CFG 上递归重命名触发 StackOverflowException）
        if (graph.Reachable.Contains(method.EntryBlock))
        {
            var renameStack = new Stack<(BlockId BlockId, List<MemoryPartitionKey> Pushed, IReadOnlyList<BlockId>? Children, int NextChild)>();
            EnterRenameBlock(method.EntryBlock, renameStack);
            while (renameStack.Count > 0)
            {
                DecompilerCancellation.ThrowIfCancellationRequested();
                var (blockId, pushed, children, nextChild) = renameStack.Pop();
                BlockId? nextReachable = null;
                if (children is not null)
                {
                    while (nextChild < children.Count)
                    {
                        var candidate = children[nextChild++];
                        if (graph.Reachable.Contains(candidate))
                        {
                            nextReachable = candidate;
                            break;
                        }
                    }
                }

                if (nextReachable is { } child)
                {
                    renameStack.Push((blockId, pushed, children, nextChild));
                    EnterRenameBlock(child, renameStack);
                }
                else
                {
                    for (var i = pushed.Count - 1; i >= 0; i--)
                    {
                        stacks[pushed[i]].Pop();
                    }
                }
            }
        }

        foreach (var ((blockId, partition), (vout, inputs)) in phiSlots)
        {
            if (vout <= 0)
            {
                continue;
            }

            var phi = new PartitionMemoryPhi(
                blockId,
                partition,
                vout,
                [.. inputs.OrderBy(pair => pair.Key.Id).Select(pair => (pair.Key, pair.Value))]);
            if (!phisByBlockBuilder.TryGetValue(blockId, out var list))
            {
                phisByBlockBuilder[blockId] = list = [];
            }

            list.Add(phi);
            phisByPartition[partition][vout] = phi;
        }

        return new BytePartitionedMemorySsa(
            addresses,
            allocas,
            finalAccessesByBlock.ToImmutableDictionary(),
            phisByBlockBuilder.ToImmutableDictionary(pair => pair.Key, pair => pair.Value.ToImmutableArray()),
            defsByPartition,
            phisByPartition,
            accessBySite,
            resolvedStack);
    }

    private static (ImmutableDictionary<SsaValueId, PartitionedAddress> Addresses, ImmutableArray<DynamicAllocaSite> Allocas)
        AnalyzeAddressesAndAllocas(
            SsaMethod method,
            ControlFlowGraph graph,
            DominanceInfo dominance)
    {
        var addresses = new Dictionary<SsaValueId, PartitionedAddress>();
        var allocas = ImmutableArray.CreateBuilder<DynamicAllocaSite>();
        var nextAllocaId = 1;

        var abi = TargetAbiDescriptor.For(method.Abi);
        var pointerBits = Math.Max(32, method.Abi.PointerSize * 8);

        // 1. 种子：入口值（仅栈指针#0 -> StaticFrame；托管引用/byref/指针/未知基址 -> 各自独立分区）
        foreach (var (id, value) in method.Values)
        {
            if (value.Version == 0 && IsStackPointerName(abi, value.Variable))
            {
                addresses[id] = new PartitionedAddress(MemoryPartitionKey.Frame, 0, HasConstantOffset: true);
            }
            else if (value.Version == 0 && IsArrayConstraint(value.Type))
            {
                addresses[id] = new PartitionedAddress(MemoryPartitionKey.ArrayOf(id.Id), 0, HasConstantOffset: true);
            }
            else if (value.Version == 0 && value.Type is TypeConstraint.ManagedReference or TypeConstraint.ManagedByRef)
            {
                addresses[id] = new PartitionedAddress(MemoryPartitionKey.Heap(id.Id), 0, HasConstantOffset: true);
            }
            else if (value.Version == 0 && value.Type is TypeConstraint.NativePointer ptr && ptr.AddressSpace != MemoryRegion.Stack)
            {
                addresses[id] = new PartitionedAddress(PartitionForRegion(ptr.AddressSpace, id.Id), 0, HasConstantOffset: ptr.AddressSpace != MemoryRegion.Global);
            }
        }

        // 2. 按支配树先序显式栈收集遍历顺序（避免深支配树栈溢出，再做三轮收敛回边 Phi）
        var order = new List<BlockId>(graph.Reachable.Count);
        if (graph.Reachable.Contains(method.EntryBlock))
        {
            var pending = new Stack<BlockId>();
            pending.Push(method.EntryBlock);
            while (pending.Count > 0)
            {
                var current = pending.Pop();
                order.Add(current);
                if (dominance.DominatorTree.TryGetValue(current, out var children))
                {
                    for (var i = children.Length - 1; i >= 0; i--)
                    {
                        var child = children[i];
                        if (graph.Reachable.Contains(child))
                        {
                            pending.Push(child);
                        }
                    }
                }
            }
        }

        var allocaByOp = new Dictionary<OperationId, int>();

        for (var pass = 0; pass < 3; pass++)
        {
            var changed = false;
            foreach (var blockId in order)
            {
                if (!method.Blocks.TryGetValue(blockId, out var block))
                {
                    continue;
                }

                foreach (var op in block.Operations)
                {
                    if (op.Outputs.Length == 0)
                    {
                        continue;
                    }

                    var output = op.Outputs[0];
                    PartitionedAddress? derived = null;

                    switch (op.Opcode)
                    {
                        case MachineOpcode.Copy:
                            if (op.Inputs.Length == 1 && addresses.TryGetValue(op.Inputs[0], out var copied))
                            {
                                derived = copied;
                            }

                            break;

                        case MachineOpcode.Add:
                        case MachineOpcode.Subtract:
                            if (op.Inputs.Length == 2)
                            {
                                var lhsKnown = addresses.TryGetValue(op.Inputs[0], out var lhs);
                                var rhsConst = TryConstantInt64(method, op.Inputs[1], out var rhsDelta);
                                PartitionedAddress rhsAddr = default;
                                var rhsKnown = !lhsKnown && op.Opcode == MachineOpcode.Add
                                    && addresses.TryGetValue(op.Inputs[1], out rhsAddr);
                                long lhsDelta = 0;
                                var lhsConst = rhsKnown && TryConstantInt64(method, op.Inputs[0], out lhsDelta);
                                if (lhsKnown)
                                {
                                    var hasMod = RegisterOperandModifier.Has(op, method.Abi);
                                    RegisterOperandModifier.Modifier mod = default;
                                    var parsedMod = hasMod && RegisterOperandModifier.TryParse(op, out mod, method.Abi);
                                    if (hasMod && !parsedMod)
                                    {
                                        derived = lhs with { Offset = 0, HasConstantOffset = false };
                                    }
                                    else if (rhsConst && lhs.HasConstantOffset)
                                    {
                                        if (parsedMod)
                                        {
                                            rhsDelta = unchecked((long)RegisterOperandModifier.Apply(unchecked((ulong)rhsDelta), mod, pointerBits));
                                        }

                                        var delta = op.Opcode == MachineOpcode.Add ? rhsDelta : -rhsDelta;
                                        derived = lhs with { Offset = lhs.Offset + delta };
                                    }
                                    else if (op.Opcode == MachineOpcode.Subtract
                                        && lhs.Partition.Kind is MemoryPartitionKind.StaticFrame or MemoryPartitionKind.DynamicAlloca
                                        && !rhsConst
                                        && method.Values.TryGetValue(output, out var outVal)
                                        && IsStackPointerName(abi, outVal.Variable))
                                    {
                                        // 动态栈分配：sp_new = sp_prev - dynamicSize（绝不放弃整方法！）
                                        if (!allocaByOp.TryGetValue(op.SourceOperation, out var siteId))
                                        {
                                            siteId = nextAllocaId++;
                                            allocaByOp[op.SourceOperation] = siteId;
                                            allocas.Add(new DynamicAllocaSite(
                                                siteId,
                                                blockId,
                                                op.SourceOperation,
                                                output,
                                                op.Inputs[1],
                                                op.Inputs[0]));
                                        }

                                        derived = new PartitionedAddress(
                                            MemoryPartitionKey.Alloca(siteId),
                                            0,
                                            HasConstantOffset: true);
                                    }
                                    else
                                    {
                                        derived = lhs with { Offset = 0, HasConstantOffset = false };
                                    }
                                }
                                else if (rhsKnown)
                                {
                                    var hasMod = RegisterOperandModifier.Has(op, method.Abi);
                                    if (hasMod)
                                    {
                                        derived = rhsAddr with { Offset = 0, HasConstantOffset = false };
                                    }
                                    else if (lhsConst && rhsAddr.HasConstantOffset)
                                    {
                                        derived = rhsAddr with { Offset = rhsAddr.Offset + lhsDelta };
                                    }
                                    else
                                    {
                                        derived = rhsAddr with { Offset = 0, HasConstantOffset = false };
                                    }
                                }
                            }

                            break;

                        case MachineOpcode.Address:
                            derived = op.MemoryRegion switch
                            {
                                MemoryRegion.Global => new PartitionedAddress(MemoryPartitionKey.ReadOnlyData, 0, HasConstantOffset: false),
                                MemoryRegion.StaticField => new PartitionedAddress(MemoryPartitionKey.Statics(output.Id), 0, HasConstantOffset: true),
                                MemoryRegion.ObjectField => new PartitionedAddress(MemoryPartitionKey.Heap(output.Id), 0, HasConstantOffset: true),
                                _ => null
                            };
                            break;

                        case MachineOpcode.Phi:
                            if (op.PhiInputs.Length > 0)
                            {
                                PartitionedAddress? merged = null;
                                var compatible = true;
                                foreach (var input in op.PhiInputs)
                                {
                                    if (input.Value == output)
                                    {
                                        continue;
                                    }

                                    if (!addresses.TryGetValue(input.Value, out var cand))
                                    {
                                        compatible = false;
                                        break;
                                    }

                                    if (merged is null)
                                    {
                                        merged = cand;
                                    }
                                    else if (merged.Value.Partition != cand.Partition)
                                    {
                                        compatible = false;
                                        break;
                                    }
                                    else if (!merged.Value.HasConstantOffset || !cand.HasConstantOffset || merged.Value.Offset != cand.Offset)
                                    {
                                        merged = merged.Value with { Offset = 0, HasConstantOffset = false };
                                    }
                                }

                                if (compatible && merged is not null)
                                {
                                    derived = merged.Value;
                                }
                            }

                            break;

                        case MachineOpcode.Call:
                        case MachineOpcode.Load:
                            if (method.Values.TryGetValue(output, out var outInfo))
                            {
                                if (IsArrayConstraint(outInfo.Type))
                                {
                                    derived = new PartitionedAddress(MemoryPartitionKey.ArrayOf(output.Id), 0, HasConstantOffset: true);
                                }
                                else if (outInfo.Type is TypeConstraint.ManagedReference or TypeConstraint.ManagedByRef)
                                {
                                    derived = new PartitionedAddress(MemoryPartitionKey.Heap(output.Id), 0, HasConstantOffset: true);
                                }
                                else if (outInfo.Type is TypeConstraint.NativePointer outPtr && outPtr.AddressSpace != MemoryRegion.Stack)
                                {
                                    derived = new PartitionedAddress(PartitionForRegion(outPtr.AddressSpace, output.Id), 0, HasConstantOffset: outPtr.AddressSpace != MemoryRegion.Global);
                                }
                                else if (op.MemoryRegion == MemoryRegion.Global)
                                {
                                    derived = new PartitionedAddress(MemoryPartitionKey.ReadOnlyData, 0, HasConstantOffset: false);
                                }
                                else if (op.MemoryRegion == MemoryRegion.StaticField)
                                {
                                    derived = new PartitionedAddress(MemoryPartitionKey.Statics(output.Id), 0, HasConstantOffset: true);
                                }
                            }

                            break;
                    }

                    if (derived is { } next && (!addresses.TryGetValue(output, out var prev) || prev != next))
                    {
                        addresses[output] = next;
                        changed = true;
                    }

                    // 写回访存（push/pop/ldmia!/stmdb!/ldr/str 前后变址）：同步传播写回寄存器（如 sp）的新帧偏移。
                    if (op.Opcode is MachineOpcode.Load or MachineOpcode.Store
                        && op.Attributes is { } wbAttrs
                        && string.Equals(wbAttrs.GetValueOrDefault("writeback"), "true", StringComparison.OrdinalIgnoreCase)
                        && wbAttrs.TryGetValue("writeback-offset", out var wbOffsetText)
                        && long.TryParse(wbOffsetText, System.Globalization.NumberStyles.Integer, System.Globalization.CultureInfo.InvariantCulture, out var wbDelta))
                    {
                        var addrIdx = wbAttrs.TryGetValue("addressInput", out var addrText)
                            && int.TryParse(addrText, System.Globalization.NumberStyles.Integer, System.Globalization.CultureInfo.InvariantCulture, out var parsedAddrIdx)
                                ? parsedAddrIdx
                                : 0;
                        if (addrIdx >= 0
                            && addrIdx < op.Inputs.Length
                            && addresses.TryGetValue(op.Inputs[addrIdx], out var wbBasis)
                            && wbBasis.HasConstantOffset)
                        {
                            var baseRegAttr = wbAttrs.GetValueOrDefault("base-register");
                            SsaValueId? wbOutput = null;
                            for (var oi = op.Outputs.Length - 1; oi >= 0; oi--)
                            {
                                var candidateOut = op.Outputs[oi];
                                if (op.Opcode == MachineOpcode.Load && op.Outputs.Length == 1)
                                {
                                    break;
                                }

                                if (method.Values.TryGetValue(candidateOut, out var candVal)
                                    && ((baseRegAttr is not null && string.Equals(candVal.Variable, baseRegAttr, StringComparison.OrdinalIgnoreCase))
                                        || IsStackPointerName(abi, candVal.Variable)))
                                {
                                    wbOutput = candidateOut;
                                    break;
                                }
                            }

                            if (wbOutput is null && (op.Opcode == MachineOpcode.Store || op.Outputs.Length > 1))
                            {
                                wbOutput = op.Outputs[^1];
                            }

                            if (wbOutput is { } targetWbOut)
                            {
                                var updatedWb = wbBasis with { Offset = unchecked(wbBasis.Offset + wbDelta) };
                                if (!addresses.TryGetValue(targetWbOut, out var prevWb) || prevWb != updatedWb)
                                {
                                    addresses[targetWbOut] = updatedWb;
                                    changed = true;
                                }
                            }
                        }
                    }
                }
            }

            if (!changed)
            {
                break;
            }
        }

        return (addresses.ToImmutableDictionary(), allocas.ToImmutable());
    }

    private static Dictionary<BlockId, List<PartitionMemoryAccess>> ClassifyOperations(
        SsaMethod method,
        ControlFlowGraph graph,
        ImmutableDictionary<SsaValueId, PartitionedAddress> addresses)
    {
        var byBlock = new Dictionary<BlockId, List<PartitionMemoryAccess>>();

        foreach (var blockId in graph.Reachable)
        {
            if (!method.Blocks.TryGetValue(blockId, out var block))
            {
                continue;
            }

            var list = new List<PartitionMemoryAccess>();
            for (var index = 0; index < block.Operations.Length; index++)
            {
                var op = block.Operations[index];
                // 有序读不能从先前版本前递，有序写不能成为后续普通读的前递来源。
                var ordered = op.Attributes is { } attributes
                    && (attributes.ContainsKey("memory-order") || attributes.ContainsKey("atomic"));
                if (ordered && op.Opcode == MachineOpcode.Load)
                {
                    list.Add(Fence(blockId, index, op));
                }

                if (op.Opcode == MachineOpcode.Load)
                {
                    var (partition, interval) = ResolveMemoryAccess(method, op, addresses, isStore: false);
                    list.Add(new PartitionMemoryAccess(
                        blockId,
                        index,
                        op.SourceOperation,
                        op.Address,
                        PartitionAccessKind.Load,
                        partition,
                        interval,
                        op.Outputs.Length > 0 ? op.Outputs[0] : null,
                        op.Outputs.Length > 1 ? op.Outputs[1] : null,
                        0,
                        0));
                }
                else if (op.Opcode == MachineOpcode.Store)
                {
                    var (partition, interval) = ResolveMemoryAccess(method, op, addresses, isStore: true);
                    var (primaryVal, secondaryVal) = ExtractStoredValues(op);
                    list.Add(new PartitionMemoryAccess(
                        blockId,
                        index,
                        op.SourceOperation,
                        op.Address,
                        PartitionAccessKind.Store,
                        partition,
                        interval,
                        primaryVal,
                        secondaryVal,
                        0,
                        0));
                    if (ordered)
                    {
                        list.Add(Fence(blockId, index, op));
                    }
                }
                else if (op.Opcode is MachineOpcode.Call or MachineOpcode.TailCall)
                {
                    list.Add(new PartitionMemoryAccess(
                        blockId,
                        index,
                        op.SourceOperation,
                        op.Address,
                        PartitionAccessKind.CallClobber,
                        MemoryPartitionKey.UnknownAny,
                        ByteInterval.Any,
                        null,
                        null,
                        0,
                        0));
                }
                else if (op.Opcode == MachineOpcode.Opaque && (op.MemoryOutput is not null || IsMemoryFenceOpcode(op)))
                {
                    list.Add(Fence(blockId, index, op));
                }
            }

            if (list.Count > 0)
            {
                byBlock[blockId] = list;
            }
        }

        return byBlock;

        static PartitionMemoryAccess Fence(BlockId block, int index, SsaOperation op) =>
            new(block, index, op.SourceOperation, op.Address, PartitionAccessKind.FenceClobber,
                MemoryPartitionKey.UnknownAny, ByteInterval.Any, null, null, 0, 0);
    }

    private static MemoryPartitionKey PartitionForRegion(MemoryRegion region, int rootId) =>
        region switch
        {
            MemoryRegion.Global => MemoryPartitionKey.ReadOnlyData,
            MemoryRegion.StaticField => MemoryPartitionKey.Statics(rootId),
            _ => MemoryPartitionKey.Heap(rootId)
        };

    private static (MemoryPartitionKey Partition, ByteInterval Interval) ResolveMemoryAccess(
        SsaMethod method,
        SsaOperation op,
        ImmutableDictionary<SsaValueId, PartitionedAddress> addresses,
        bool isStore)
    {
        var width = InferByteWidth(method, op, isStore);
        var baseInput = op.Inputs.Length > 0 ? op.Inputs[0] : (SsaValueId?)null;
        var extraOffset = 0L;
        var hasExtraOffset = true;

        if (op.Attributes is not null
            && op.Attributes.TryGetValue("addressInput", out var addrText)
            && int.TryParse(addrText, System.Globalization.CultureInfo.InvariantCulture, out var addrIdx)
            && addrIdx >= 0
            && addrIdx < op.Inputs.Length)
        {
            baseInput = op.Inputs[addrIdx];
            if (op.Attributes.TryGetValue("indexInput", out var indexText)
                && int.TryParse(indexText, System.Globalization.CultureInfo.InvariantCulture, out var indexIdx)
                && indexIdx >= 0
                && indexIdx < op.Inputs.Length)
            {
                if (TryConstantInt64(method, op.Inputs[indexIdx], out var indexConst))
                {
                    var indexExtend = op.Attributes.GetValueOrDefault("index-extend");
                    var scaled = indexExtend switch
                    {
                        "uxtw" => unchecked((long)(ulong)(uint)indexConst),
                        "sxtw" => unchecked((long)(int)(uint)indexConst),
                        _ => indexConst
                    };
                    if (op.Attributes.TryGetValue("index-shift", out var shiftText)
                        && int.TryParse(shiftText, System.Globalization.CultureInfo.InvariantCulture, out var shift)
                        && shift is >= 0 and <= 12)
                    {
                        scaled <<= shift;
                    }

                    extraOffset += scaled;
                }
                else
                {
                    hasExtraOffset = false;
                }
            }

            if (hasExtraOffset
                && op.Attributes.TryGetValue("displacement", out var dispText)
                && long.TryParse(dispText, System.Globalization.CultureInfo.InvariantCulture, out var disp))
            {
                extraOffset += disp;
            }
        }
        else if (isStore)
        {
            if (op.Inputs.Length >= 2 && addresses.ContainsKey(op.Inputs[1]))
            {
                baseInput = op.Inputs[1];
                if (op.Inputs.Length >= 3)
                {
                    hasExtraOffset = TryConstantInt64(method, op.Inputs[2], out extraOffset);
                }
            }
            else if (op.Inputs.Length >= 3 && addresses.ContainsKey(op.Inputs[2]))
            {
                baseInput = op.Inputs[2];
                if (op.Inputs.Length >= 4)
                {
                    hasExtraOffset = TryConstantInt64(method, op.Inputs[3], out extraOffset);
                }
            }
            else if (op.Inputs.Length >= 2)
            {
                baseInput = op.Inputs[1];
                hasExtraOffset = op.Inputs.Length < 3 || TryConstantInt64(method, op.Inputs[2], out extraOffset);
            }
        }
        else if (op.Inputs.Length >= 2)
        {
            hasExtraOffset = TryConstantInt64(method, op.Inputs[1], out extraOffset);
        }

        if (op.Attributes is not null
            && op.Attributes.TryGetValue("offset", out var attrOffsetText)
            && long.TryParse(attrOffsetText, System.Globalization.CultureInfo.InvariantCulture, out var attrOffset))
        {
            extraOffset += attrOffset;
        }

        if (baseInput is { } baseId && addresses.TryGetValue(baseId, out var resolved))
        {
            var interval = resolved.HasConstantOffset && hasExtraOffset
                ? new ByteInterval(resolved.Offset + extraOffset, width)
                : ByteInterval.Any;
            return (resolved.Partition, interval);
        }

        var fallbackPartition = op.MemoryRegion switch
        {
            MemoryRegion.Stack => MemoryPartitionKey.Frame,
            MemoryRegion.ObjectField => MemoryPartitionKey.Heap(baseInput?.Id ?? 0),
            MemoryRegion.StaticField => MemoryPartitionKey.Statics(baseInput?.Id ?? 0),
            MemoryRegion.Global => MemoryPartitionKey.ReadOnlyData,
            _ => MemoryPartitionKey.UnknownAny
        };
        return (fallbackPartition, ByteInterval.Any);
    }

    private static (SsaValueId? Primary, SsaValueId? Secondary) ExtractStoredValues(SsaOperation op)
    {
        if (op.Attributes is not null
            && op.Attributes.TryGetValue("valueInput", out var valText)
            && int.TryParse(valText, System.Globalization.CultureInfo.InvariantCulture, out var valueIdx)
            && valueIdx >= 0
            && valueIdx < op.Inputs.Length)
        {
            var isPair = string.Equals(op.Attributes.GetValueOrDefault("pair"), "true", StringComparison.OrdinalIgnoreCase);
            return isPair && valueIdx + 1 < op.Inputs.Length
                ? (op.Inputs[valueIdx], op.Inputs[valueIdx + 1])
                : (op.Inputs[valueIdx], null);
        }

        return op.Inputs.Length switch
        {
            >= 3 when op.Attributes?.TryGetValue("mnemonic", out var m) == true && m.StartsWith("stp", StringComparison.OrdinalIgnoreCase) =>
                (op.Inputs[0], op.Inputs[1]),
            >= 1 => (op.Inputs[0], null),
            _ => (null, null)
        };
    }

    private static int InferByteWidth(SsaMethod method, SsaOperation op, bool isStore)
    {
        if (op.Attributes is not null)
        {
            if (op.Attributes.TryGetValue("size", out var sizeText)
                && int.TryParse(sizeText, System.Globalization.CultureInfo.InvariantCulture, out var byteSize)
                && byteSize >= 1)
            {
                return byteSize;
            }

            if (op.Attributes.TryGetValue("width", out var widthText)
                && int.TryParse(widthText, System.Globalization.CultureInfo.InvariantCulture, out var bits)
                && bits >= 8)
            {
                return bits / 8;
            }

            if (op.Attributes.TryGetValue("mnemonic", out var mnemonic))
            {
                var lower = mnemonic.ToLowerInvariant();
                if (lower.StartsWith("ldrb", StringComparison.Ordinal)
                    || lower.StartsWith("strb", StringComparison.Ordinal)
                    || lower.StartsWith("ldrsb", StringComparison.Ordinal)
                    || lower.StartsWith("ldtrb", StringComparison.Ordinal)
                    || lower.StartsWith("sttrb", StringComparison.Ordinal)
                    || lower.StartsWith("ldtrsb", StringComparison.Ordinal))
                {
                    return 1;
                }

                if (lower.StartsWith("ldrh", StringComparison.Ordinal)
                    || lower.StartsWith("strh", StringComparison.Ordinal)
                    || lower.StartsWith("ldrsh", StringComparison.Ordinal)
                    || lower.StartsWith("ldtrh", StringComparison.Ordinal)
                    || lower.StartsWith("sttrh", StringComparison.Ordinal)
                    || lower.StartsWith("ldtrsh", StringComparison.Ordinal))
                {
                    return 2;
                }

                if (lower.StartsWith("ldrsw", StringComparison.Ordinal)
                    || lower.StartsWith("ldtrsw", StringComparison.Ordinal))
                {
                    return 4;
                }

                if (lower.StartsWith("ldp", StringComparison.Ordinal) || lower.StartsWith("stp", StringComparison.Ordinal))
                {
                    var sample = isStore ? (op.Inputs.Length > 0 ? op.Inputs[0] : (SsaValueId?)null) : (op.Outputs.Length > 0 ? op.Outputs[0] : (SsaValueId?)null);
                    if (sample is { } sid && method.Values.TryGetValue(sid, out var sv) && sv.Width > 0)
                    {
                        return Math.Max(8, (sv.Width / 8) * 2);
                    }

                    return 16;
                }
            }
        }

        var valueId = isStore
            ? (op.Inputs.Length > 0 ? op.Inputs[0] : (SsaValueId?)null)
            : (op.Outputs.Length > 0 ? op.Outputs[0] : (SsaValueId?)null);
        if (valueId is { } id && method.Values.TryGetValue(id, out var info) && info.Width >= 8)
        {
            return info.Width / 8;
        }

        return 8;
    }

    private static bool TryConstantInt64(SsaMethod method, SsaValueId id, out long value)
    {
        if (method.Values.TryGetValue(id, out var info) && info.Constant is { } raw)
        {
            value = unchecked((long)raw);
            return true;
        }

        value = 0;
        return false;
    }

    private static bool IsArrayConstraint(TypeConstraint type) =>
        type is TypeConstraint.ManagedReference { Type: { Name: var name } }
        && name.EndsWith("[]", StringComparison.Ordinal);

    private static bool IsStackPointerName(TargetAbiDescriptor abi, string? variable) =>
        abi.IsStackPointerRegister(variable);

    private static bool IsMemoryFenceOpcode(SsaOperation op) =>
        op.Attributes is not null
        && (op.Attributes.ContainsKey("memory.fence")
            || string.Equals(op.Attributes.GetValueOrDefault("atomic"), "rmw", StringComparison.OrdinalIgnoreCase)
            || string.Equals(op.Attributes.GetValueOrDefault("memory-fence"), "true", StringComparison.OrdinalIgnoreCase)
            || (op.Attributes.TryGetValue("mnemonic", out var mnemonic)
                && (mnemonic.StartsWith("dmb", StringComparison.OrdinalIgnoreCase)
                    || mnemonic.StartsWith("dsb", StringComparison.OrdinalIgnoreCase)
                    || mnemonic.StartsWith("isb", StringComparison.OrdinalIgnoreCase)
                    || mnemonic.StartsWith("ldar", StringComparison.OrdinalIgnoreCase)
                    || mnemonic.StartsWith("stlr", StringComparison.OrdinalIgnoreCase)
                    || mnemonic.Equals("mfence", StringComparison.OrdinalIgnoreCase)
                    || mnemonic.Equals("lfence", StringComparison.OrdinalIgnoreCase)
                    || mnemonic.Equals("sfence", StringComparison.OrdinalIgnoreCase)
                    || mnemonic.StartsWith("lock ", StringComparison.OrdinalIgnoreCase))));
}
