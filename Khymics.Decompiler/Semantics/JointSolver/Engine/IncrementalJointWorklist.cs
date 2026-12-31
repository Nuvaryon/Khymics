using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics.JointSolver;

/// <summary>
/// 基本块级内存与原语驻留掩码：由 <see cref="IncrementalJointWorklist"/> 按块增量维护，
/// 使各子求解器在 $O(1)$ 时间内跳过不含目标原语或自上次收敛后未变脏的基本块。
/// </summary>
[Flags]
public enum BlockMemoryMask : byte
{
    None = 0,
    HasUnresolvedLoad = 1 << 0,
    HasUnresolvedStore = 1 << 1,
    HasFrameOp = 1 << 2,
    HasCompoundOrLane = 1 << 3,
    HasCall = 1 << 4,
    HasSignatureUse = 1 << 5,
    HasLambda = 1 << 6,
    HasCompilerFieldStore = 1 << 7
}

/// <summary>
/// 单个基本块的不可变增量事实摘要（仅在无法证明基本块内容不变时重算）。
/// </summary>
public sealed class BlockFactSummary
{
    public required int BlockId { get; init; }

    public required ulong LastModifiedEpoch { get; init; }

    public required BlockMemoryMask MemoryMask { get; init; }

    internal int MaxExpressionDepth { get; init; }

    internal bool HasPendingReturnWord { get; init; }

    public required ImmutableArray<(int LocalId, SemanticExpression Value, bool IsStrictlyPure, bool IsSelfOnlyCandidate, bool IsEphemeralCompilerInit)> Definitions { get; init; }

    public required ImmutableArray<(int LocalId, int TotalReads, int SelfReads, int CompilerFieldWriteReads)> LocalReads { get; init; }

    public required ImmutableArray<(int LocalId, int Count)> AddressOrByRefCaptures { get; init; }

    internal BlockFactSummary WithEpoch(ulong epoch) =>
        new()
        {
            BlockId = BlockId,
            LastModifiedEpoch = epoch,
            MemoryMask = MemoryMask,
            MaxExpressionDepth = MaxExpressionDepth,
            HasPendingReturnWord = HasPendingReturnWord,
            Definitions = Definitions,
            LocalReads = LocalReads,
            AddressOrByRefCaptures = AddressOrByRefCaptures
        };
}

/// <summary>
/// 增量脏块位集、块级事实索引与 $O(\text{dirty})$ 定义-使用工作表引擎（零 <c>[ThreadStatic]</c>）：
/// <list type="number">
/// <item><b>基本块级脏标记与单调纪元（Epoch）</b>：每次 <see cref="Commit"/> 跳过引用相同的块，仅比较重建部分，
/// 对无法证明等价的块重提取 <see cref="BlockFactSummary"/>；</item>
/// <item><b>增量全局 Def-Use、单定义与临时编译器对象索引</b>：在 $O(k)$ 时间内增量更新全局局部定义计数、总读取计数、自更新读取计数、
/// 只写编译器对象字段接收者计数、按址捕获计数、定义所在基本块集合以及 <see cref="SingleDefinitions"/>；</item>
/// <item><b>子求解器独立脏游标（Sub-Solver Dirty Cursors）</b>：每个联立子域（内存、帧槽、访问路径、派发协议、位切片、死代码）记录各自上次收敛时的
/// <c>Epoch</c>，无脏块时 $O(1)$ 短路退出。</item>
/// </list>
/// </summary>
public sealed class IncrementalJointWorklist
{
    private SemanticMethod _method;
    private SemanticFeatureTracker _features;
    private int _entryBlockId;
    private TargetAbi _abi;
    private readonly Dictionary<int, SemanticLocalSymbol> _symbols = [];
    private readonly Dictionary<int, LandingPadMetadata> _landingPads = [];
    private readonly Dictionary<int, int> _blockIndexById = [];
    private BlockFactSummary[] _blockSummaries = [];
    private ulong[] _dirtyWords = [];
    private int _dirtyBlockCount;
    private int _totalRewrites;
    internal int SharedCallerFolds { get; set; }
    private ulong _currentEpoch = 1;
    private ulong _lastSingleDefChangeEpoch = 1;
    private ulong _lastFullInvalidationEpoch = 1;
    private readonly ulong[] _maskChangeEpochs = new ulong[sizeof(byte) * 8];

    // 增量维护的全局 Def-Use 与块特征计数
    private readonly Dictionary<int, int> _globalDefCounts = [];
    private readonly Dictionary<int, int> _globalNonEphemeralDefs = [];
    private readonly Dictionary<int, int> _globalTotalReads = [];
    private readonly Dictionary<int, int> _globalSelfReads = [];
    private readonly Dictionary<int, int> _globalCompilerWriteReads = [];
    private readonly Dictionary<int, int> _globalAddressOrByRefCaptures = [];
    private readonly Dictionary<int, HashSet<int>> _definingBlocksByLocal = [];
    private readonly Dictionary<int, SemanticExpression> _singleDefinitions = [];
    private readonly Dictionary<string, ulong> _solverCursorEpochs = new(StringComparer.Ordinal);

    // 外部事实不能用能力开关作键。字段表和 ABI 可以在同一棵 IR 上更换，
    // 跳转表则会原地重定向。换源时清空消费游标，不伪造一次 IR 改写。
    private JointConvergenceOptions? _inputs;
    private long _jumpRevision;
    private Dictionary<int, long>? _readFloors;
    internal void BindInputs(JointConvergenceOptions inputs)
    {
        var old = _inputs;
        var revision = inputs.JumpTables?.Revision ?? 0;
        var floors = inputs.OwnFrameReads;
        var floorsChanged = floors is null ? _readFloors is not null
            : _readFloors is null || floors.Count != _readFloors.Count
                || !SameFloors(floors, _readFloors);
        if (old is null || floorsChanged || revision != _jumpRevision
            || !ReferenceEquals(old.Fields, inputs.Fields)
            || !ReferenceEquals(old.Abi, inputs.Abi)
            || !ReferenceEquals(old.DispatchResolver, inputs.DispatchResolver)
            || !ReferenceEquals(old.DelegateSignatures, inputs.DelegateSignatures)
            || !ReferenceEquals(old.Constants, inputs.Constants)
            || !ReferenceEquals(old.MemorySsa, inputs.MemorySsa)
            || !ReferenceEquals(old.JumpTables, inputs.JumpTables))
        {
            _solverCursorEpochs.Clear();
            _inputs = inputs;
            _jumpRevision = revision;
            if (floorsChanged)
            {
                _readFloors = floors is null ? null : new(floors);
            }
        }

        static bool SameFloors(IReadOnlyDictionary<int, long> current, Dictionary<int, long> snapshot)
        {
            foreach (var (key, floor) in current)
            {
                if (!snapshot.TryGetValue(key, out var value) || value != floor)
                {
                    return false;
                }
            }
            return true;
        }
    }

    private int _unresolvedLoadBlocks;
    private int _unresolvedStoreBlocks;
    private int _frameOpBlocks;
    private int _compoundOrLaneBlocks;
    private int _pendingReturnWordBlocks;
    private int _compilerFieldStoreBlocks;
    private int _overDepthBlocks;

    // 可观测性能遥测计数（供单元测试与性能审计验证干净块零重扫）
    private long _totalBlocksIndexed;
    private long _totalCleanBlocksSkipped;

    public IncrementalJointWorklist(SemanticMethod initialMethod)
    {
        ArgumentNullException.ThrowIfNull(initialMethod);
        _method = initialMethod;
        _abi = initialMethod.Abi;
        CaptureMethodFacts(initialMethod);
        _features = new SemanticFeatureTracker(initialMethod);
        RebuildFullIndex(initialMethod, markAllDirty: true);
    }

    public SemanticMethod Current => _method;

    public SemanticFeatureMask FeatureMask => _features.Mask;

    public bool HasAnyDirtyBlocks => _dirtyBlockCount > 0;

    public int DirtyBlockCount => _dirtyBlockCount;

    public int TotalRewrites => _totalRewrites;

    public ulong CurrentEpoch => _currentEpoch;

    public ulong LastSingleDefChangeEpoch => _lastSingleDefChangeEpoch;

    internal bool FullInvalidationSince(ulong epoch) => _lastFullInvalidationEpoch > epoch;

    internal ulong LastDefinitionChangeEpoch { get; private set; } = 1;
    internal ulong LastLocalUseChangeEpoch { get; private set; } = 1;

    public long TotalBlocksIndexed => _totalBlocksIndexed;

    public long TotalCleanBlocksSkipped => _totalCleanBlocksSkipped;

    public IReadOnlyDictionary<int, SemanticExpression> SingleDefinitions => _singleDefinitions;

    public IReadOnlyList<BlockFactSummary> BlockSummaries => _blockSummaries;

    public bool HasAnyBlockWithUnresolvedLoad => _unresolvedLoadBlocks > 0;

    public bool HasAnyBlockWithUnresolvedStore => _unresolvedStoreBlocks > 0;

    public bool HasAnyBlockWithFrameOp => _frameOpBlocks > 0;

    public bool HasAnyBlockWithCompoundOrLane => _compoundOrLaneBlocks > 0;

    internal bool HasPendingReturnWords => _pendingReturnWordBlocks > 0;

    public bool HasAnyBlockWithCompilerFieldStore => _compilerFieldStoreBlocks > 0;

    internal bool ExceedsDepthLimit => _overDepthBlocks > 0;

    public bool HasFeature(SemanticFeatureMask mask) => _features.HasAny(mask);

    public int GetDefCount(int localId) => _globalDefCounts.GetValueOrDefault(localId);

    public int GetTotalReadCount(int localId) => _globalTotalReads.GetValueOrDefault(localId);

    public int GetSelfReadCount(int localId) => _globalSelfReads.GetValueOrDefault(localId);

    public int GetExternalReadCount(int localId) =>
        Math.Max(0, _globalTotalReads.GetValueOrDefault(localId) - _globalSelfReads.GetValueOrDefault(localId));

    /// <summary>
    /// 除自赋值与作为编译器生成类型（DisplayClass / StateMachine）字段写入接收者之外的真实外部读取次数。
    /// </summary>
    public int GetObservedExternalReadCount(int localId) =>
        Math.Max(
            0,
            _globalTotalReads.GetValueOrDefault(localId)
            - _globalSelfReads.GetValueOrDefault(localId)
            - _globalCompilerWriteReads.GetValueOrDefault(localId));

    /// <summary>
    /// 判定局部是否为未逃逸且无任何观测读者的孤立临时编译器对象（DisplayClass / StateMachine），
    /// 等价于 <see cref="DeadLocalElimination"/> 的 <c>!observedReads &amp;&amp; (!assigned || ephemeral)</c>，但耗时为 $O(1)$。
    /// </summary>
    public bool IsIsolatedEphemeralCompilerObject(int localId) =>
        _globalCompilerWriteReads.GetValueOrDefault(localId) > 0
        && GetObservedExternalReadCount(localId) == 0
        && _globalAddressOrByRefCaptures.GetValueOrDefault(localId) == 0
        && _globalNonEphemeralDefs.GetValueOrDefault(localId) == 0;

    public IReadOnlyCollection<int> TrackedDefinedLocals => _globalDefCounts.Keys;

    public IReadOnlyCollection<int> TrackedCompilerWriteLocals => _globalCompilerWriteReads.Keys;

    public IReadOnlyCollection<int> GetDefiningBlockIds(int localId) =>
        _definingBlocksByLocal.TryGetValue(localId, out var set) && set.Count > 0
            ? set
            : Array.Empty<int>();

    public BlockFactSummary? GetBlockSummary(int blockId) =>
        _blockIndexById.TryGetValue(blockId, out var idx) && (uint)idx < (uint)_blockSummaries.Length
            ? _blockSummaries[idx]
            : null;

    public bool IsBlockDirty(int blockId) =>
        _blockIndexById.TryGetValue(blockId, out var idx)
        && (uint)(idx >> 6) < (uint)_dirtyWords.Length
        && (_dirtyWords[idx >> 6] & (1UL << (idx & 63))) != 0;

    /// <summary>语句、控制流拓扑或外部事实的失效均会触发重算，即使块摘要可复用。</summary>
    public bool IsBlockDirtySince(int blockId, ulong sinceEpoch) =>
        _blockIndexById.TryGetValue(blockId, out var idx)
        && (_lastFullInvalidationEpoch > sinceEpoch || _blockSummaries[idx].LastModifiedEpoch > sinceEpoch);

    /// <summary>同时跟踪改写前后的特征，删除调用或存储也可能解除其它块上的前递限制。</summary>
    public bool HasAnyDirtyBlockWithMaskSince(ulong sinceEpoch, BlockMemoryMask mask)
    {
        for (var bits = (uint)mask; bits != 0; bits &= bits - 1)
        {
            if (_maskChangeEpochs[System.Numerics.BitOperations.TrailingZeroCount(bits)] > sinceEpoch)
            {
                return true;
            }
        }

        return false;
    }

    private void InvalidateMask(BlockMemoryMask mask)
    {
        for (var bits = (uint)mask; bits != 0; bits &= bits - 1)
        {
            _maskChangeEpochs[System.Numerics.BitOperations.TrailingZeroCount(bits)] = _currentEpoch;
        }
    }

    /// <summary>读取子求解器上次游标纪元；若自上次运行以来没有任何基本块变脏则返回 <see langword="false"/>。</summary>
    public bool TryAcquireSolverWindow(string solverName, out ulong sinceEpoch)
    {
        sinceEpoch = _solverCursorEpochs.GetValueOrDefault(solverName, 0UL);
        return sinceEpoch < _currentEpoch;
    }

    /// <summary>推进子求解器游标至当前纪元。</summary>
    public void AdvanceSolverWindow(string solverName)
    {
        _solverCursorEpochs[solverName] = _currentEpoch;
    }

    // 一步求解只消费启动时已有的事实。该步或其嵌套求解器的提交仍需在下一轮检查。
    internal readonly record struct SolverWindow(string Name, ulong SinceEpoch, ulong InputEpoch);

    internal bool TryBeginStep(string solverName, out SolverWindow window)
    {
        var pending = TryAcquireSolverWindow(solverName, out var sinceEpoch);
        window = new SolverWindow(solverName, sinceEpoch, _currentEpoch);
        return pending;
    }

    internal void CompleteStep(SolverWindow window)
    {
        _solverCursorEpochs[window.Name] = Math.Max(_solverCursorEpochs.GetValueOrDefault(window.Name), window.InputEpoch);
    }

    public void ClearDirty()
    {
        Array.Clear(_dirtyWords);
        _dirtyBlockCount = 0;
    }

    public void MarkAllDirty()
    {
        _currentEpoch++;
        InvalidateAllBlocks();
    }

    private static readonly bool TraceChanges = Environment.GetEnvironmentVariable("IL2CPP_TRACE_JOINT") == "1";

    private static void TraceBlock(ulong epoch, SemanticBlock before, SemanticBlock after)
    {
        var caller = new System.Diagnostics.StackTrace(2).GetFrame(0)?.GetMethod();
        Console.Error.WriteLine($"[joint {epoch} {caller?.DeclaringType?.Name}.{caller?.Name} B{after.Id}]");
        for (var i = 0; i < Math.Max(before.Statements.Length, after.Statements.Length); i++)
        {
            var left = i < before.Statements.Length ? SemanticDump.Statement(before.Statements[i]) : "";
            var right = i < after.Statements.Length ? SemanticDump.Statement(after.Statements[i]) : "";
            if (left != right)
            {
                Console.Error.WriteLine($"- {left}\n+ {right}");
            }
        }
    }

    private void InvalidateAllBlocks()
    {
        _lastSingleDefChangeEpoch = _currentEpoch;
        _lastFullInvalidationEpoch = _currentEpoch;
        foreach (var summary in _blockSummaries)
        {
            InvalidateMask(summary.MemoryMask);
        }

        RebuildDirtyBitset(_method.Blocks.Count, markAllDirty: true);
    }

    /// <summary>
    /// 提交子求解器产物。复用旧摘要时一并复用旧块，使摘要和定义索引指向当前方法中的表达式。
    /// </summary>
    public bool Commit(SemanticMethod candidate, int reportedFolded = 0)
    {
        ArgumentNullException.ThrowIfNull(candidate);
        var prev = _method;
        candidate.IsFullySharedGeneric |= prev.IsFullySharedGeneric;
        candidate.SuppressDeadCodePruning |= prev.SuppressDeadCodePruning;
        if (!ReferenceEquals(candidate, prev))
        {
            if (candidate.Locals.Count == 0 && prev.Locals.Count > 0)
            {
                candidate.CopyMetadataFrom(prev);
            }
            else if (prev.Locals.Count > 0)
            {
                foreach (var (symId, prevSym) in prev.Locals.Symbols)
                {
                    if (prevSym.IsCaptured)
                    {
                        if (!candidate.Locals.TryGet(symId, out var curSym))
                        {
                            candidate.Locals.Declare(prevSym);
                        }
                        else if (!curSym.IsCaptured)
                        {
                            candidate.Locals.Declare(curSym with { IsCaptured = true });
                        }
                    }
                }
            }
        }
        var coreFactsChanged = !SameCoreMethodFacts(candidate);
        var changedLocalIds = coreFactsChanged ? null : CollectChangedLocals(candidate);
        var methodFactsChanged = coreFactsChanged || changedLocalIds is not null;
        Dictionary<int, SemanticBlock>? reusedBlocks = null;
        if (ReferenceEquals(candidate, prev) && candidate.Blocks.Count == _blockSummaries.Length)
        {
            if (!methodFactsChanged)
            {
                return false;
            }

            CaptureMethodFacts(candidate);
            if (!coreFactsChanged && changedLocalIds is not null)
            {
                var symbolDirtied = InvalidateBlocksReferencingLocals(changedLocalIds, _currentEpoch + 1, bumpEpochOnFirstHit: true);
                if (symbolDirtied == 0)
                {
                    return false;
                }

                _features = new SemanticFeatureTracker(candidate);
                _totalRewrites += Math.Max(1, reportedFolded);
                return true;
            }

            _features = new SemanticFeatureTracker(candidate);
            MarkAllDirty();
            _totalRewrites += Math.Max(1, reportedFolded);
            return true;
        }

        if (candidate.Blocks.Count == _blockSummaries.Length
            && prev.Blocks.Count == candidate.Blocks.Count
            && SameBlockIdOrder(prev, candidate))
        {
            var newlyDirtied = 0;
            var controlFlowChanged = false;
            var nextEpoch = _currentEpoch + 1;

            for (var i = 0; i < candidate.Blocks.Count; i++)
            {
                var beforeBlock = prev.Blocks[i];
                var afterBlock = candidate.Blocks[i];
                if (JointBlockEquality.Same(beforeBlock, afterBlock))
                {
                    if (!ReferenceEquals(beforeBlock, afterBlock))
                    {
                        (reusedBlocks ??= [])[afterBlock.Id] = beforeBlock;
                    }

                    _totalCleanBlocksSkipped++;
                    continue;
                }

                if (newlyDirtied == 0)
                {
                    _currentEpoch = nextEpoch;
                }

                newlyDirtied++;
                if (TraceChanges)
                {
                    TraceBlock(nextEpoch, beforeBlock, afterBlock);
                }
                controlFlowChanged |= !beforeBlock.ExceptionSuccessors.AsSpan().SequenceEqual(afterBlock.ExceptionSuccessors.AsSpan())
                    || !SemanticReachability.StatementSuccessors(beforeBlock)
                        .SequenceEqual(SemanticReachability.StatementSuccessors(afterBlock));
                MarkIndexDirty(i);
                var oldSummary = _blockSummaries[i];
                RemoveBlockSummaryContribution(oldSummary);
                var updatedSummary = BuildBlockSummary(afterBlock, nextEpoch);
                if (!oldSummary.LocalReads.IsEmpty || !updatedSummary.LocalReads.IsEmpty
                    || !oldSummary.AddressOrByRefCaptures.IsEmpty || !updatedSummary.AddressOrByRefCaptures.IsEmpty)
                {
                    LastLocalUseChangeEpoch = nextEpoch;
                }
                if (!oldSummary.Definitions.IsEmpty || !updatedSummary.Definitions.IsEmpty)
                {
                    // 多定义的来源变化也可能改变汇合值，即使它从未成为单定义。
                    LastDefinitionChangeEpoch = nextEpoch;
                }
                _blockSummaries[i] = updatedSummary;
                _totalBlocksIndexed++;
                AddBlockSummaryContribution(updatedSummary, afterBlock);
            }

            if (coreFactsChanged || controlFlowChanged)
            {
                _currentEpoch = nextEpoch;
                if (methodFactsChanged)
                {
                    CaptureMethodFacts(candidate);
                }

                InvalidateAllBlocks();
            }
            else if (changedLocalIds is not null)
            {
                newlyDirtied += InvalidateBlocksReferencingLocals(changedLocalIds, nextEpoch, bumpEpochOnFirstHit: newlyDirtied == 0);
                CaptureMethodFacts(candidate);
            }

            if (newlyDirtied == 0 && !coreFactsChanged && !controlFlowChanged)
            {
                if (changedLocalIds is not null)
                {
                    _method = reusedBlocks is null ? candidate : ReplaceBlocksPreservingMetadata(candidate, reusedBlocks);
                }

                if (candidate.Diagnostics.Count > 0)
                {
                    var known = prev.Diagnostics.Items;
                    foreach (var diagnostic in candidate.Diagnostics.Items)
                    {
                        if (!known.Contains(diagnostic))
                        {
                            prev.Diagnostics.Add(diagnostic);
                        }
                    }
                }

                return false;
            }

            _method = reusedBlocks is null ? candidate : ReplaceBlocksPreservingMetadata(candidate, reusedBlocks);
            _features.Update(_method);
            _totalRewrites += Math.Max(1, reportedFolded);
            return true;
        }

        // 拓扑变化会使跨块事实失效，内容等价的旧块仍可复用摘要。
        _currentEpoch++;
        var oldBlockById = new Dictionary<int, (SemanticBlock Block, BlockFactSummary Summary)>(prev.Blocks.Count);
        for (var i = 0; i < prev.Blocks.Count && i < _blockSummaries.Length; i++)
        {
            oldBlockById[prev.Blocks[i].Id] = (prev.Blocks[i], _blockSummaries[i]);
            InvalidateMask(_blockSummaries[i].MemoryMask);
        }

        if (TraceChanges)
        {
            var caller = new System.Diagnostics.StackTrace(1).GetFrame(0)?.GetMethod();
            var remaining = candidate.Blocks.Select(b => b.Id).ToHashSet();
            Console.Error.WriteLine($"[joint {_currentEpoch} {caller?.DeclaringType?.Name}.{caller?.Name} removed {string.Join(",", oldBlockById.Keys.Where(id => !remaining.Contains(id)))}]");
            foreach (var block in candidate.Blocks)
                if (oldBlockById.TryGetValue(block.Id, out var before) && !JointBlockEquality.Same(before.Block, block))
                    TraceBlock(_currentEpoch, before.Block, block);
        }

        _lastFullInvalidationEpoch = _currentEpoch;
        ResetGlobalAggregates();
        _blockIndexById.Clear();
        var count = candidate.Blocks.Count;
        RebuildDirtyBitset(count, markAllDirty: true);
        var nextSummaries = new BlockFactSummary[count];

        for (var i = 0; i < count; i++)
        {
            var block = candidate.Blocks[i];
            _blockIndexById[block.Id] = i;
            if (oldBlockById.TryGetValue(block.Id, out var existing) && JointBlockEquality.Same(existing.Block, block))
            {
                if (!ReferenceEquals(existing.Block, block))
                {
                    (reusedBlocks ??= [])[block.Id] = existing.Block;
                    block = existing.Block;
                }

                nextSummaries[i] = existing.Summary;
                _totalCleanBlocksSkipped++;
            }
            else
            {
                nextSummaries[i] = BuildBlockSummary(block, _currentEpoch);
                _totalBlocksIndexed++;
            }

            AddBlockSummaryContribution(nextSummaries[i], block);
        }

        _blockSummaries = nextSummaries;
        _lastSingleDefChangeEpoch = _currentEpoch;
        _method = reusedBlocks is null ? candidate : ReplaceBlocksPreservingMetadata(candidate, reusedBlocks);
        if (methodFactsChanged)
        {
            CaptureMethodFacts(candidate);
        }

        _features = new SemanticFeatureTracker(_method);
        _totalRewrites += Math.Max(1, reportedFolded);
        return true;
    }

    private bool SameCoreMethodFacts(SemanticMethod candidate) =>
        SameCoreMethodFacts(_method, candidate, _entryBlockId, _abi, _landingPads);

    private static bool SameCoreMethodFacts(SemanticMethod method, SemanticMethod candidate,
        int entryBlockId, TargetAbi abi, IReadOnlyDictionary<int, LandingPadMetadata> landingPads)
    {
        if (entryBlockId != candidate.EntryBlockId
            || abi != candidate.Abi
            || landingPads.Count != candidate.LandingPads.Count
            || method.Method != candidate.Method
            || method.IsStatic != candidate.IsStatic
            || !JointBlockEquality.SameType(method.ReturnType, candidate.ReturnType)
            || method.Parameters.Length != candidate.Parameters.Length)
        {
            return false;
        }

        for (var i = 0; i < method.Parameters.Length; i++)
        {
            var before = method.Parameters[i];
            var after = candidate.Parameters[i];
            if (!ReferenceEquals(before, after) && (before.Index != after.Index || before.Name != after.Name
                || before.Evidence != after.Evidence || !JointBlockEquality.SameType(before.Type, after.Type)))
            {
                return false;
            }
        }

        foreach (var (id, pad) in landingPads)
        {
            if (!candidate.LandingPads.TryGetValue(id, out var current) || current != pad)
            {
                return false;
            }
        }

        return true;
    }

    private HashSet<int>? CollectChangedLocals(SemanticMethod candidate)
    {
        HashSet<int>? changed = null;
        foreach (var (id, symbol) in _symbols)
        {
            if (!candidate.Locals.TryGet(id, out var current) || (!ReferenceEquals(current, symbol)
                && (current.Id != symbol.Id || current.PreferredName != symbol.PreferredName
                    || current.ScopeBucket != symbol.ScopeBucket || current.IsRefLocal != symbol.IsRefLocal
                    || current.IsCaptured != symbol.IsCaptured || !JointBlockEquality.SameType(current.DeclaredType, symbol.DeclaredType))))
            {
                (changed ??= []).Add(id);
            }
        }

        if (_symbols.Count != candidate.Locals.Count || changed is not null)
        {
            foreach (var (id, _) in candidate.Locals.Symbols)
            {
                if (!_symbols.ContainsKey(id))
                {
                    (changed ??= []).Add(id);
                }
            }
        }

        return changed;
    }

    private int InvalidateBlocksReferencingLocals(HashSet<int> changedIds, ulong nextEpoch, bool bumpEpochOnFirstHit)
    {
        var dirtied = 0;
        for (var i = 0; i < _blockSummaries.Length; i++)
        {
            var summary = _blockSummaries[i];
            if (summary.LastModifiedEpoch == nextEpoch || !SummaryMentionsAny(summary, changedIds))
            {
                continue;
            }

            if (dirtied == 0 && bumpEpochOnFirstHit)
            {
                _currentEpoch = nextEpoch;
            }

            dirtied++;
            MarkIndexDirty(i);
            _blockSummaries[i] = summary.WithEpoch(nextEpoch);
            InvalidateMask(summary.MemoryMask);
            LastLocalUseChangeEpoch = nextEpoch;
            LastDefinitionChangeEpoch = nextEpoch;
            _lastSingleDefChangeEpoch = nextEpoch;
        }

        return dirtied;
    }

    private static bool SummaryMentionsAny(in BlockFactSummary summary, HashSet<int> changedIds)
    {
        foreach (var (localId, _, _, _) in summary.LocalReads)
        {
            if (changedIds.Contains(localId))
            {
                return true;
            }
        }

        foreach (var (localId, _, _, _, _) in summary.Definitions)
        {
            if (changedIds.Contains(localId))
            {
                return true;
            }
        }

        foreach (var (localId, _) in summary.AddressOrByRefCaptures)
        {
            if (changedIds.Contains(localId))
            {
                return true;
            }
        }

        return (summary.MemoryMask & BlockMemoryMask.HasLambda) != 0;
    }

    // 签名不可变，入口、ABI、局部符号表和异常落点允许原地更新。保存可变部分以识别同一实例上的更新。
    internal bool SameMethodFacts(SemanticMethod candidate) =>
        SameMethodFacts(_method, candidate, _entryBlockId, _abi, _symbols, _landingPads);

    internal static bool SameMethodFacts(SemanticMethod beforeMethod, SemanticMethod candidate) =>
        SameMethodFacts(beforeMethod, candidate, beforeMethod.EntryBlockId, beforeMethod.Abi,
            beforeMethod.Locals.Symbols, beforeMethod.LandingPads);

    private static bool SameMethodFacts(SemanticMethod method, SemanticMethod candidate,
        int entryBlockId, TargetAbi abi, IReadOnlyDictionary<int, SemanticLocalSymbol> symbols,
        IReadOnlyDictionary<int, LandingPadMetadata> landingPads)
    {
        if (entryBlockId != candidate.EntryBlockId
            || abi != candidate.Abi
            || symbols.Count != candidate.Locals.Count
            || landingPads.Count != candidate.LandingPads.Count
            || method.Method != candidate.Method
            || method.IsStatic != candidate.IsStatic
            || !JointBlockEquality.SameType(method.ReturnType, candidate.ReturnType)
            || method.Parameters.Length != candidate.Parameters.Length)
        {
            return false;
        }

        for (var i = 0; i < method.Parameters.Length; i++)
        {
            var before = method.Parameters[i];
            var after = candidate.Parameters[i];
            if (!ReferenceEquals(before, after) && (before.Index != after.Index || before.Name != after.Name
                || before.Evidence != after.Evidence || !JointBlockEquality.SameType(before.Type, after.Type)))
            {
                return false;
            }
        }

        foreach (var (id, symbol) in symbols)
        {
            if (!candidate.Locals.TryGet(id, out var current) || (!ReferenceEquals(current, symbol)
                && (current.Id != symbol.Id || current.PreferredName != symbol.PreferredName
                    || current.ScopeBucket != symbol.ScopeBucket || current.IsRefLocal != symbol.IsRefLocal
                    || current.IsCaptured != symbol.IsCaptured || !JointBlockEquality.SameType(current.DeclaredType, symbol.DeclaredType))))
            {
                return false;
            }
        }

        foreach (var (id, pad) in landingPads)
        {
            if (!candidate.LandingPads.TryGetValue(id, out var current) || current != pad)
            {
                return false;
            }
        }

        return true;
    }

    private void CaptureMethodFacts(SemanticMethod method)
    {
        _entryBlockId = method.EntryBlockId;
        _abi = method.Abi;
        _symbols.Clear();
        foreach (var (id, symbol) in method.Locals.Symbols)
        {
            _symbols[id] = symbol;
        }

        _landingPads.Clear();
        foreach (var (id, pad) in method.LandingPads)
        {
            _landingPads[id] = pad;
        }
    }

    /// <summary>当且仅当当前方法存在脏块时执行增量死局部与无用语句收敛。</summary>
    public int PruneDeadPureLocalsIfDirty()
    {
        if (!HasAnyDirtyBlocks)
        {
            return 0;
        }

        return JointDeadCodeSolver.SweepIncremental(this);
    }

    private static bool SameBlockIdOrder(SemanticMethod a, SemanticMethod b)
    {
        for (var i = 0; i < a.Blocks.Count; i++)
        {
            if (a.Blocks[i].Id != b.Blocks[i].Id)
            {
                return false;
            }
        }

        return true;
    }

    private void RebuildFullIndex(SemanticMethod method, bool markAllDirty)
    {
        ResetGlobalAggregates();
        _blockIndexById.Clear();
        var count = method.Blocks.Count;
        RebuildDirtyBitset(count, markAllDirty);
        _blockSummaries = new BlockFactSummary[count];

        for (var i = 0; i < count; i++)
        {
            var block = method.Blocks[i];
            _blockIndexById[block.Id] = i;
            var summary = BuildBlockSummary(block, _currentEpoch);
            _blockSummaries[i] = summary;
            _totalBlocksIndexed++;
            AddBlockSummaryContribution(summary, block);
        }

        _lastSingleDefChangeEpoch = _currentEpoch;
    }

    private void ResetGlobalAggregates()
    {
        _globalDefCounts.Clear();
        _globalNonEphemeralDefs.Clear();
        _globalTotalReads.Clear();
        _globalSelfReads.Clear();
        _globalCompilerWriteReads.Clear();
        _globalAddressOrByRefCaptures.Clear();
        _definingBlocksByLocal.Clear();
        _singleDefinitions.Clear();
        _unresolvedLoadBlocks = 0;
        _unresolvedStoreBlocks = 0;
        _frameOpBlocks = 0;
        _compoundOrLaneBlocks = 0;
        _pendingReturnWordBlocks = 0;
        _compilerFieldStoreBlocks = 0;
        _overDepthBlocks = 0;
    }

    private void RebuildDirtyBitset(int blockCount, bool markAllDirty)
    {
        var words = Math.Max(1, (blockCount + 63) >> 6);
        if (_dirtyWords.Length != words)
        {
            _dirtyWords = new ulong[words];
        }
        else
        {
            Array.Clear(_dirtyWords);
        }

        _dirtyBlockCount = 0;
        if (markAllDirty)
        {
            for (var i = 0; i < blockCount; i++)
            {
                MarkIndexDirty(i);
            }
        }
    }

    private void MarkIndexDirty(int index)
    {
        var word = index >> 6;
        var bit = 1UL << (index & 63);
        if ((_dirtyWords[word] & bit) == 0)
        {
            _dirtyWords[word] |= bit;
            _dirtyBlockCount++;
        }
    }

    private void RemoveBlockSummaryContribution(BlockFactSummary summary)
    {
        InvalidateMask(summary.MemoryMask);
        if (summary.MaxExpressionDepth > UnifiedJointSolver.MaxExpressionDepth)
        {
            _overDepthBlocks--;
        }

        if ((summary.MemoryMask & BlockMemoryMask.HasUnresolvedLoad) != 0)
        {
            _unresolvedLoadBlocks--;
        }

        if ((summary.MemoryMask & BlockMemoryMask.HasUnresolvedStore) != 0)
        {
            _unresolvedStoreBlocks--;
        }

        if ((summary.MemoryMask & BlockMemoryMask.HasFrameOp) != 0)
        {
            _frameOpBlocks--;
        }

        if ((summary.MemoryMask & BlockMemoryMask.HasCompoundOrLane) != 0)
        {
            _compoundOrLaneBlocks--;
        }
        if (summary.HasPendingReturnWord) _pendingReturnWordBlocks--;

        if ((summary.MemoryMask & BlockMemoryMask.HasCompilerFieldStore) != 0)
        {
            _compilerFieldStoreBlocks--;
        }

        HashSet<int>? touchedDefLocals = null;
        foreach (var (localId, _, _, _, isEphemeral) in summary.Definitions)
        {
            (touchedDefLocals ??= []).Add(localId);
            if (!isEphemeral)
            {
                var nextNonEph = _globalNonEphemeralDefs.GetValueOrDefault(localId) - 1;
                if (nextNonEph <= 0)
                {
                    _globalNonEphemeralDefs.Remove(localId);
                }
                else
                {
                    _globalNonEphemeralDefs[localId] = nextNonEph;
                }
            }

            var prevCount = _globalDefCounts.GetValueOrDefault(localId);
            if (prevCount <= 1)
            {
                _globalDefCounts.Remove(localId);
                if (_singleDefinitions.Remove(localId))
                {
                    _lastSingleDefChangeEpoch = _currentEpoch;
                }
            }
            else
            {
                _globalDefCounts[localId] = prevCount - 1;
            }
        }

        if (touchedDefLocals is not null)
        {
            foreach (var localId in touchedDefLocals)
            {
                if (_definingBlocksByLocal.TryGetValue(localId, out var blocks))
                {
                    blocks.Remove(summary.BlockId);
                    if (blocks.Count == 0)
                    {
                        _definingBlocksByLocal.Remove(localId);
                    }
                    else if (_globalDefCounts.GetValueOrDefault(localId) == 1 && blocks.Count == 1)
                    {
                        var soleBlockId = blocks.First();
                        var soleDef = FindSingleDefinitionInBlockSummary(soleBlockId, localId);
                        if (soleDef is not null)
                        {
                            _singleDefinitions[localId] = soleDef;
                            _lastSingleDefChangeEpoch = _currentEpoch;
                        }
                    }
                }
            }
        }

        foreach (var (localId, totalReads, selfReads, compilerWrites) in summary.LocalReads)
        {
            var nextTotal = _globalTotalReads.GetValueOrDefault(localId) - totalReads;
            if (nextTotal <= 0)
            {
                _globalTotalReads.Remove(localId);
            }
            else
            {
                _globalTotalReads[localId] = nextTotal;
            }

            if (selfReads > 0)
            {
                var nextSelf = _globalSelfReads.GetValueOrDefault(localId) - selfReads;
                if (nextSelf <= 0)
                {
                    _globalSelfReads.Remove(localId);
                }
                else
                {
                    _globalSelfReads[localId] = nextSelf;
                }
            }

            if (compilerWrites > 0)
            {
                var nextComp = _globalCompilerWriteReads.GetValueOrDefault(localId) - compilerWrites;
                if (nextComp <= 0)
                {
                    _globalCompilerWriteReads.Remove(localId);
                }
                else
                {
                    _globalCompilerWriteReads[localId] = nextComp;
                }
            }
        }

        foreach (var (localId, capCount) in summary.AddressOrByRefCaptures)
        {
            var nextCap = _globalAddressOrByRefCaptures.GetValueOrDefault(localId) - capCount;
            if (nextCap <= 0)
            {
                _globalAddressOrByRefCaptures.Remove(localId);
            }
            else
            {
                _globalAddressOrByRefCaptures[localId] = nextCap;
            }
        }
    }

    private void AddBlockSummaryContribution(BlockFactSummary summary, SemanticBlock block)
    {
        _ = block;
        InvalidateMask(summary.MemoryMask);
        if (summary.MaxExpressionDepth > UnifiedJointSolver.MaxExpressionDepth)
        {
            _overDepthBlocks++;
        }

        if ((summary.MemoryMask & BlockMemoryMask.HasUnresolvedLoad) != 0)
        {
            _unresolvedLoadBlocks++;
        }

        if ((summary.MemoryMask & BlockMemoryMask.HasUnresolvedStore) != 0)
        {
            _unresolvedStoreBlocks++;
        }

        if ((summary.MemoryMask & BlockMemoryMask.HasFrameOp) != 0)
        {
            _frameOpBlocks++;
        }

        if ((summary.MemoryMask & BlockMemoryMask.HasCompoundOrLane) != 0)
        {
            _compoundOrLaneBlocks++;
        }
        if (summary.HasPendingReturnWord) _pendingReturnWordBlocks++;

        if ((summary.MemoryMask & BlockMemoryMask.HasCompilerFieldStore) != 0)
        {
            _compilerFieldStoreBlocks++;
        }

        foreach (var (localId, rhs, _, _, isEphemeral) in summary.Definitions)
        {
            if (!isEphemeral)
            {
                _globalNonEphemeralDefs[localId] = _globalNonEphemeralDefs.GetValueOrDefault(localId) + 1;
            }

            var nextCount = _globalDefCounts.GetValueOrDefault(localId) + 1;
            _globalDefCounts[localId] = nextCount;
            if (!_definingBlocksByLocal.TryGetValue(localId, out var blocks))
            {
                blocks = [];
                _definingBlocksByLocal[localId] = blocks;
            }

            blocks.Add(summary.BlockId);
            if (nextCount == 1)
            {
                _singleDefinitions[localId] = rhs;
                _lastSingleDefChangeEpoch = _currentEpoch;
            }
            else if (_singleDefinitions.Remove(localId))
            {
                _lastSingleDefChangeEpoch = _currentEpoch;
            }
        }

        foreach (var (localId, totalReads, selfReads, compilerWrites) in summary.LocalReads)
        {
            _globalTotalReads[localId] = _globalTotalReads.GetValueOrDefault(localId) + totalReads;
            if (selfReads > 0)
            {
                _globalSelfReads[localId] = _globalSelfReads.GetValueOrDefault(localId) + selfReads;
            }

            if (compilerWrites > 0)
            {
                _globalCompilerWriteReads[localId] = _globalCompilerWriteReads.GetValueOrDefault(localId) + compilerWrites;
            }
        }

        foreach (var (localId, capCount) in summary.AddressOrByRefCaptures)
        {
            _globalAddressOrByRefCaptures[localId] = _globalAddressOrByRefCaptures.GetValueOrDefault(localId) + capCount;
        }
    }

    private SemanticExpression? FindSingleDefinitionInBlockSummary(int blockId, int localId)
    {
        if (!_blockIndexById.TryGetValue(blockId, out var idx) || (uint)idx >= (uint)_blockSummaries.Length)
        {
            return null;
        }

        var defs = _blockSummaries[idx].Definitions;
        for (var i = 0; i < defs.Length; i++)
        {
            if (defs[i].LocalId == localId)
            {
                return defs[i].Value;
            }
        }

        return null;
    }

    internal static BlockFactSummary BuildBlockSummary(SemanticBlock block, ulong epoch)
    {
        var mask = BlockMemoryMask.None;
        var hasPendingReturnWord = false;
        var defs = ImmutableArray.CreateBuilder<(int LocalId, SemanticExpression Value, bool IsStrictlyPure, bool IsSelfOnlyCandidate, bool IsEphemeralCompilerInit)>();
        var totalReads = new Dictionary<int, int>();
        var selfReads = new Dictionary<int, int>();
        var compilerWriteReads = new Dictionary<int, int>();
        var addressCaptures = new Dictionary<int, int>();
        var stack = new Stack<(SemanticExpression Node, int Depth, int? SelfTarget)>(8);
        var maxDepth = 0;

        void RecordRead(int localId, int? currentSelfTarget)
        {
            totalReads[localId] = totalReads.GetValueOrDefault(localId) + 1;
            if (currentSelfTarget == localId)
            {
                selfReads[localId] = selfReads.GetValueOrDefault(localId) + 1;
            }
        }

        void RecordCapture(int localId)
        {
            addressCaptures[localId] = addressCaptures.GetValueOrDefault(localId) + 1;
        }

        void ScanStatements(IEnumerable<SemanticStatement> statements, int rootDepth)
        {
            var isTopLevelBlock = rootDepth == 1;
            foreach (var stmt in statements)
            {
                int? selfTarget = null;
                switch (stmt)
                {
                    case SemanticStatement.Assign assign:
                        if (assign.Target is SemanticExpression.Local localTarget)
                        {
                            if (assign.WritesThroughLocal)
                            {
                                RecordRead(localTarget.Id, null);
                            }
                            else
                            {
                                var pure = IsStrictlyPureExpression(assign.Value);
                                var removableSelf = pure
                                    || (!JointDeadCodeSolver.ContainsFieldDataWriteIntrinsic(assign.Value)
                                        && DeadLocalElimination.IsRemovableValue(assign.Value));
                                var isEphemeralInit = DeadLocalElimination.IsEphemeralCompilerInitValue(assign.Value);
                                if (isTopLevelBlock)
                                {
                                    selfTarget = localTarget.Id;
                                    defs.Add((localTarget.Id, assign.Value, pure, removableSelf, isEphemeralInit));
                                }
                                else if (!isEphemeralInit)
                                {
                                    // 嵌套 Lambda 内部对局部的非临时编译器赋值按捕获标记，防止外层误判为未赋值的孤立临时对象
                                    RecordCapture(localTarget.Id);
                                }

                                if (localTarget.PreferredName is "sp" or "fp" or "x29"
                                    || FramePointerAddressFolding.IsLostStackAllocation(assign.Value)
                                    || FramePointerAddressFolding.IsFrameAddress(assign.Value))
                                {
                                    mask |= BlockMemoryMask.HasFrameOp;
                                }
                            }
                        }
                        else if (isTopLevelBlock
                            && assign.Target is SemanticExpression.Field
                            {
                                Receiver: SemanticExpression.Local recvLoc,
                                Key.DeclaringType.Name: { } declaringName
                            }
                            && DeadLocalElimination.IsCompilerGeneratedTypeName(declaringName, recvLoc.Type))
                        {
                            mask |= BlockMemoryMask.HasCompilerFieldStore;
                            if (recvLoc.PreferredName is "sp" or "wsp" or "fp" or "x29")
                            {
                                mask |= BlockMemoryMask.HasFrameOp;
                            }

                            maxDepth = Math.Max(maxDepth, rootDepth + 1);
                            RecordRead(recvLoc.Id, null);
                            compilerWriteReads[recvLoc.Id] = compilerWriteReads.GetValueOrDefault(recvLoc.Id) + 1;
                        }
                        else
                        {
                            stack.Push((assign.Target, rootDepth, null));
                        }

                        stack.Push((assign.Value, rootDepth, selfTarget));
                        break;

                    case SemanticStatement.Expression exprStmt:
                        stack.Push((exprStmt.Value, rootDepth, null));
                        break;

                    case SemanticStatement.Return { Value: { } retVal }:
                        stack.Push((retVal, rootDepth, null));
                        break;

                    case SemanticStatement.Throw { IsRethrow: false, Value: { } throwVal }:
                        stack.Push((throwVal, rootDepth, null));
                        break;

                    case SemanticStatement.ConditionalBranch cond:
                        stack.Push((cond.Condition, rootDepth, null));
                        break;

                    case SemanticStatement.IndirectBranch ind:
                        stack.Push((ind.Target, rootDepth, null));
                        break;

                    case SemanticStatement.StoreIntrinsic store:
                        if (SemanticIntrinsicClassifier.IsUnresolvedStore(store.Kind)
                            || store.Name.StartsWith("store.", StringComparison.Ordinal))
                        {
                            mask |= BlockMemoryMask.HasUnresolvedStore;
                        }

                        for (var i = 0; i < store.Arguments.Length; i++)
                        {
                            stack.Push((store.Arguments[i], rootDepth, null));
                        }

                        break;
                }

                if (isTopLevelBlock)
                {
                    DrainExpressionStack();
                }
            }
        }

        void DrainExpressionStack()
        {
            while (stack.Count > 0)
            {
                var (node, depth, selfTarget) = stack.Pop();
                maxDepth = Math.Max(maxDepth, depth);
                switch (node)
                {
                    case SemanticExpression.Local local:
                        if (local.PreferredName is "sp" or "wsp" or "fp" or "x29")
                        {
                            mask |= BlockMemoryMask.HasFrameOp;
                        }

                        RecordRead(local.Id, selfTarget);
                        continue;

                    case SemanticExpression.AddressOf { Target: SemanticExpression.Local addressedLoc }:
                        RecordCapture(addressedLoc.Id);
                        break;

                    case SemanticExpression.Unknown unk:
                        // 只读取第二个寄存器或 HFA 元素时，显式局部读取要等调用返回类型确定后才能生成。
                        var word = LateSecondReturnLaneFolding.Producer(unk);
                        hasPendingReturnWord |= word.HasValue;
                        if ((word ?? LateHfaReturnElementFolding.Producer(unk.Reason)) is int producer)
                        {
                            RecordRead(producer, null);
                            mask |= BlockMemoryMask.HasCompoundOrLane;
                        }

                        if (unk.Register is "sp" or "wsp" or "fp" or "x29"
                            || unk.Reason.Contains("sp#", StringComparison.Ordinal)
                            || unk.Reason.Contains("x29#", StringComparison.Ordinal))
                        {
                            mask |= BlockMemoryMask.HasFrameOp;
                        }

                        continue;

                    case SemanticExpression.Call call:
                        mask |= BlockMemoryMask.HasCall | BlockMemoryMask.HasSignatureUse;
                        if (call.StructureReturn is SemanticExpression.Local sretLoc)
                        {
                            RecordCapture(sretLoc.Id);
                        }

                        if (!call.ParameterTypes.IsDefaultOrEmpty)
                        {
                            for (var i = 0; i < call.Arguments.Length && i < call.ParameterTypes.Length; i++)
                            {
                                if (call.ParameterTypes[i] is TypeConstraint.ManagedByRef
                                    && call.Arguments[i] is SemanticExpression.Local byRefArg)
                                {
                                    RecordCapture(byRefArg.Id);
                                }
                            }
                        }

                        break;

                    case SemanticExpression.Field:
                    case SemanticExpression.ArrayElement:
                    case SemanticExpression.NewObject:
                        mask |= BlockMemoryMask.HasSignatureUse;
                        break;

                    case SemanticExpression.StackAlloc:
                        mask |= BlockMemoryMask.HasFrameOp;
                        break;

                    case SemanticExpression.RuntimeIntrinsic intrinsic:
                        if (SemanticIntrinsicClassifier.IsUnresolvedLoad(intrinsic.Kind)
                            || intrinsic.Name is "load.unknown" or "load.compound")
                        {
                            mask |= BlockMemoryMask.HasUnresolvedLoad;
                        }

                        if (intrinsic.Name is "ssa.subpiece" or "ssa.piece"
                            or "load.compound_part" or "load.register_lane"
                            or "insert.compound_part" or "insert.register_lane"
                            or "arm64.lane_splat" or "arm64.dup")
                        {
                            mask |= BlockMemoryMask.HasCompoundOrLane;
                        }

                        if (intrinsic.Name.StartsWith("call.", StringComparison.Ordinal)
                            || intrinsic.Name.StartsWith("il2cpp.", StringComparison.Ordinal))
                        {
                            mask |= BlockMemoryMask.HasCall;
                        }

                        if (intrinsic.Name is "alloca" or "stack.alloca" or "localloc"
                            || intrinsic.Name.Contains("writeback", StringComparison.Ordinal))
                        {
                            mask |= BlockMemoryMask.HasFrameOp;
                        }

                        break;

                    case SemanticExpression.Lambda lambda:
                        mask |= BlockMemoryMask.HasLambda;
                        if (lambda.Graph is { } graph)
                        {
                            foreach (var gBlock in graph.Blocks)
                            {
                                ScanStatements(gBlock.Statements, depth + 1);
                            }
                        }

                        if (!lambda.Body.IsDefaultOrEmpty)
                        {
                            ScanStatements(lambda.Body, depth + 1);
                        }

                        if (lambda.StructuredBody is { } structured
                            && StructuredBodyBridge.Adapter is { } adapter)
                        {
                            foreach (var root in adapter.DirectRoots(structured))
                            {
                                stack.Push((root, depth + 1, null));
                            }
                        }

                        continue;
                }

                foreach (var child in SemanticExpressionWalk.Children(node))
                {
                    stack.Push((child, depth + 1, selfTarget));
                }
            }
        }

        ScanStatements(block.Statements, rootDepth: 1);

        var readsBuilder = ImmutableArray.CreateBuilder<(int LocalId, int TotalReads, int SelfReads, int CompilerFieldWriteReads)>(totalReads.Count);
        foreach (var (localId, count) in totalReads)
        {
            readsBuilder.Add((
                localId,
                count,
                selfReads.GetValueOrDefault(localId),
                compilerWriteReads.GetValueOrDefault(localId)));
        }

        var capturesBuilder = ImmutableArray.CreateBuilder<(int LocalId, int Count)>(addressCaptures.Count);
        foreach (var (localId, count) in addressCaptures)
        {
            capturesBuilder.Add((localId, count));
        }

        return new BlockFactSummary
        {
            BlockId = block.Id,
            LastModifiedEpoch = epoch,
            MemoryMask = mask,
            HasPendingReturnWord = hasPendingReturnWord,
            MaxExpressionDepth = maxDepth,
            Definitions = defs.ToImmutable(),
            LocalReads = readsBuilder.MoveToImmutable(),
            AddressOrByRefCaptures = capturesBuilder.MoveToImmutable()
        };
    }

    private static readonly AsyncLocal<int> s_deadCodeSuppressionDepth = new();

    internal readonly struct DeadCodeSuppressionScope : IDisposable
    {
        private readonly bool _active;

        public DeadCodeSuppressionScope(bool active)
        {
            _active = active;
            if (active)
            {
                s_deadCodeSuppressionDepth.Value++;
            }
        }

        public void Dispose()
        {
            if (_active && s_deadCodeSuppressionDepth.Value > 0)
            {
                s_deadCodeSuppressionDepth.Value--;
            }
        }
    }

    internal static DeadCodeSuppressionScope EnterDeadCodeSuppression(bool suppress) =>
        new(suppress);

    internal static bool IsDeadCodeSuppressed(SemanticMethod method) =>
        s_deadCodeSuppressionDepth.Value > 0 || method.SuppressDeadCodePruning;

    /// <summary>
    /// 静态单发兼容包装：基于 <see cref="IncrementalJointWorklist"/> 与 <see cref="JointDeadCodeSolver"/> 执行增量纯死局部剪枝。
    /// </summary>
    public static (SemanticMethod Method, int Removed) PruneDeadPureLocalsIncremental(
        SemanticMethod method,
        int maxCascadeRounds = int.MaxValue)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (IsDeadCodeSuppressed(method))
        {
            return (method, 0);
        }

        var worklist = new IncrementalJointWorklist(method);
        var removed = JointDeadCodeSolver.SweepIncremental(worklist, maxCascadeRounds);
        return (worklist.Current, removed);
    }

    /// <summary>收集方法及其所有嵌套 Lambda（含 <see cref="SemanticExpression.Lambda.Graph"/>）中一切处于读取/地址位置的局部 ID。</summary>
    public static HashSet<int> CollectAllReferencedReadLocals(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        var worklist = new IncrementalJointWorklist(method);
        return [.. worklist._globalTotalReads.Where(kv => kv.Value > 0).Select(kv => kv.Key)];
    }

    internal static bool IsStrictlyPureExpression(SemanticExpression expression)
    {
        var stack = new Stack<SemanticExpression>();
        stack.Push(expression);
        while (stack.Count > 0)
        {
            var current = stack.Pop();
            switch (current)
            {
                case SemanticExpression.Constant:
                case SemanticExpression.Local:
                case SemanticExpression.Parameter:
                case SemanticExpression.Unknown:
                    break;

                case SemanticExpression.AddressOf address:
                    stack.Push(address.Target);
                    break;

                case SemanticExpression.Unary unary:
                    if (unary.Operator is "unbox" or "checked_cast")
                    {
                        return false;
                    }

                    stack.Push(unary.Operand);
                    break;

                case SemanticExpression.Binary binary:
                    if (binary.Operator is "/" or "%" or "div" or "udiv" or "rem" or "urem"
                        && binary.Type is TypeConstraint.Integer)
                    {
                        return false;
                    }

                    stack.Push(binary.Left);
                    stack.Push(binary.Right);
                    break;

                case SemanticExpression.Field field:
                    if (!field.IsStatic && field.Receiver is { Type: not TypeConstraint.ManagedValue })
                    {
                        return false;
                    }

                    if (field.Receiver is not null)
                    {
                        stack.Push(field.Receiver);
                    }

                    break;

                case SemanticExpression.NewObject created:
                    if (!IsKnownPureValueOrCompilerType(created.ObjectType))
                    {
                        return false;
                    }

                    foreach (var arg in created.Arguments)
                    {
                        stack.Push(arg);
                    }

                    break;

                case SemanticExpression.RuntimeIntrinsic intrinsic:
                    if (!IsPureIntrinsic(intrinsic) || intrinsic.StructureReturn is not null)
                    {
                        return false;
                    }

                    foreach (var arg in intrinsic.Arguments)
                    {
                        stack.Push(arg);
                    }

                    break;

                default:
                    return false;
            }
        }

        return true;
    }

    private static bool IsPureIntrinsic(SemanticExpression.RuntimeIntrinsic intrinsic)
    {
        if (JointDeadCodeSolver.IsFieldDataWriteIntrinsic(intrinsic))
        {
            return false;
        }

        var name = intrinsic.Name;
        if (string.IsNullOrEmpty(name))
        {
            return false;
        }

        if (name is "Default" or "Uninitialized" or "ssa.subpiece" or "ssa.piece"
            or "insert.register_lane" or "insert.compound_part"
            or "load.compound_part" or "load.register_lane"
            or "ptr.add" or "ptr.sub" or "ptr.subtract"
            or "arm64.mrs"
            || name.StartsWith("arm64.mrs.", StringComparison.Ordinal)
            || name.StartsWith("metadata.", StringComparison.Ordinal)
            || name.StartsWith("typeof:", StringComparison.Ordinal)
            || name.StartsWith("sizeof", StringComparison.Ordinal))
        {
            return true;
        }

        if (name.StartsWith("load.", StringComparison.Ordinal))
        {
            return !FrameByteIntervals.IsVolatileOrAcquireLoad(intrinsic);
        }

        return false;
    }

    private static bool IsKnownPureValueOrCompilerType(TypeKey type)
    {
        if (DisplayClassLambdaFolding.IsDisplayClassName(type.Name)
            || DisplayClassLambdaFolding.IsStateMachineName(type.Name))
        {
            return true;
        }

        return type.Namespace switch
        {
            "UnityEngine" => type.Name is "Vector2" or "Vector3" or "Vector4" or "Vector2Int" or "Vector3Int"
                or "Quaternion" or "Color" or "Color32" or "Rect" or "RectInt" or "Bounds" or "BoundsInt"
                or "Ray" or "Ray2D" or "Plane" or "Matrix4x4" or "LayerMask" or "RangeInt",
            "Unity.Mathematics" => true,
            "System" => type.Name is "ValueTuple" or "Range"
                || type.Name.StartsWith("ValueTuple`", StringComparison.Ordinal)
                || type.Name.StartsWith("Nullable`", StringComparison.Ordinal),
            "System.Collections.Generic" => type.Name.StartsWith("KeyValuePair`", StringComparison.Ordinal),
            "System.Numerics" => type.Name is "Vector2" or "Vector3" or "Vector4" or "Quaternion" or "Matrix4x4" or "Plane" or "Complex",
            _ => false
        };
    }

    internal static SemanticMethod ReplaceBlocksPreservingMetadata(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticBlock> rewrittenBlocks)
    {
        if (rewrittenBlocks.Count == 0)
        {
            return method;
        }

        var rebuilt = new SemanticMethod(method.Method, method.IsStatic, method.ReturnType, method.Parameters)
        {
            EntryBlockId = method.EntryBlockId
        };
        foreach (var block in method.Blocks)
        {
            rebuilt.AddBlock(rewrittenBlocks.TryGetValue(block.Id, out var updated) ? updated : block);
        }

        rebuilt.CopyMetadataFrom(method, copyDiagnostics: true);
        return rebuilt;
    }
}
