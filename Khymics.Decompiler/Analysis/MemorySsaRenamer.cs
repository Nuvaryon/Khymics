using System.Collections.Immutable;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Analysis;

internal sealed class MemorySsaRenamer
{
    private readonly MachineMethod _method;
    private readonly ControlFlowGraph _graph;
    private readonly DominanceInfo _dominance;
    private readonly IReadOnlyDictionary<BlockId, ImmutableArray<ClassifiedMemoryOperation>> _operations;
    private readonly Dictionary<BlockId, Dictionary<MemoryRegion, MutableMemoryPhi>> _phis;
    private readonly Dictionary<BlockId, List<MemoryAccess>> _accesses = [];
    private readonly Dictionary<MemoryRegion, Stack<MemoryId>> _stacks = [];
    private readonly Dictionary<MemoryRegion, int> _versions = [];
    private readonly Dictionary<MemoryId, MemorySsaValue> _values = [];
    private readonly HashSet<BlockId> _visited = [];
    private int _nextId;

    public MemorySsaRenamer(
        MachineMethod method,
        ControlFlowGraph graph,
        DominanceInfo dominance,
        IReadOnlyDictionary<BlockId, ImmutableArray<ClassifiedMemoryOperation>> operations,
        IReadOnlyDictionary<MemoryRegion, ImmutableHashSet<BlockId>> phiPlacement)
    {
        _method = method;
        _graph = graph;
        _dominance = dominance;
        _operations = operations;
        _phis = graph.Blocks.ToDictionary(
            block => block,
            _ => new Dictionary<MemoryRegion, MutableMemoryPhi>());
        foreach (var (region, blocks) in phiPlacement)
        {
            foreach (var block in blocks)
            {
                _phis[block][region] = new MutableMemoryPhi(region);
            }
        }
    }

    public MemorySsaResult Run()
    {
        InitializeRegions();
        if (_graph.Reachable.Contains(_graph.Entry))
        {
            Visit(_graph.Entry, true);
        }

        foreach (var block in _graph.Blocks.Where(block => !_visited.Contains(block)))
        {
            Visit(block, false);
        }

        CompletePhiInputs();
        var phis = _graph.Blocks.ToImmutableDictionary(block => block, MaterializePhis);
        var accesses = _graph.Blocks.ToImmutableDictionary(
            block => block,
            block => _accesses.GetValueOrDefault(block, []).ToImmutableArray());
        return new MemorySsaResult(_values.ToImmutableDictionary(), phis, accesses);
    }

    private void InitializeRegions()
    {
        foreach (var region in Enum.GetValues<MemoryRegion>())
        {
            var id = NewId();
            _versions[region] = 0;
            _stacks[region] = new Stack<MemoryId>([id]);
            _values[id] = new MemorySsaValue(
                id,
                region,
                0,
                MemorySsaDefinitionKind.Initial,
                _graph.Entry,
                null);
        }
    }

    private void Visit(BlockId block, bool recurse)
    {
        // 同 SsaRenameTraversal：支配树在超大方法上会退化成数千层深的链，按键递归会栈溢出
        // （StackOverflow 不可捕获）。手写栈等价遍历，先序进入 / 后序弹出。
        var work = new Stack<(BlockId Block, List<MemoryRegion>? Exiting)>();
        work.Push((block, null));
        while (work.Count > 0)
        {
            var (current, exiting) = work.Pop();
            if (exiting is not null)
            {
                for (var index = exiting.Count - 1; index >= 0; --index)
                {
                    _stacks[exiting[index]].Pop();
                }

                continue;
            }

            if (!_visited.Add(current))
            {
                continue;
            }

            var pushed = ProcessBlock(current);
            if (recurse && _dominance.DominatorTree.TryGetValue(current, out var children))
            {
                work.Push((current, pushed));
                for (var index = children.Length - 1; index >= 0; --index)
                {
                    work.Push((children[index], null));
                }

                continue;
            }

            for (var index = pushed.Count - 1; index >= 0; --index)
            {
                _stacks[pushed[index]].Pop();
            }
        }
    }

    /// <summary>处理单个块的内存访问与 φ 回填，返回本块压栈的内存区域。</summary>
    private List<MemoryRegion> ProcessBlock(BlockId block)
    {
        var pushed = new List<MemoryRegion>();
        foreach (var (region, phi) in _phis[block].OrderBy(pair => pair.Key))
        {
            var output = Define(region, block, null, MemorySsaDefinitionKind.Phi);
            phi.Output = output;
            Push(region, output, pushed);
        }

        var blockAccesses = new List<MemoryAccess>();
        foreach (var classified in _operations[block])
        {
            var regions = classified.Effect.Reads
                .Union(classified.Effect.Writes)
                .OrderBy(region => region);
            foreach (var region in regions)
            {
                var input = _stacks[region].Peek();
                MemoryId? output = null;
                if (classified.Effect.Writes.Contains(region))
                {
                    var kind = classified.Effect.IsClobber
                        ? MemorySsaDefinitionKind.Clobber
                        : MemorySsaDefinitionKind.Write;
                    output = Define(region, block, classified.Operation.Id, kind);
                    Push(region, output.Value, pushed);
                }

                var accessKind = output is null
                    ? MemoryAccessKind.Read
                    : classified.Effect.IsClobber
                        ? MemoryAccessKind.Clobber
                        : classified.Effect.Reads.Contains(region)
                            ? MemoryAccessKind.ReadWrite
                            : MemoryAccessKind.Write;
                blockAccesses.Add(new MemoryAccess(
                    block,
                    classified.Operation.Id,
                    region,
                    accessKind,
                    input,
                    output));
            }
        }

        _accesses[block] = blockAccesses;
        foreach (var successor in _graph.SuccessorsOf(block))
        {
            foreach (var (region, phi) in _phis[successor])
            {
                phi.Inputs[block] = _stacks[region].Peek();
            }
        }

        return pushed;
    }

    private MemoryId Define(
        MemoryRegion region,
        BlockId block,
        OperationId? operation,
        MemorySsaDefinitionKind kind)
    {
        var version = _versions[region] + 1;
        _versions[region] = version;
        var id = NewId();
        _values[id] = new MemorySsaValue(id, region, version, kind, block, operation);
        return id;
    }

    private void Push(MemoryRegion region, MemoryId value, ICollection<MemoryRegion> pushed)
    {
        _stacks[region].Push(value);
        pushed.Add(region);
    }

    private void CompletePhiInputs()
    {
        foreach (var block in _graph.Blocks)
        {
            foreach (var (region, phi) in _phis[block])
            {
                foreach (var predecessor in _graph.PredecessorsOf(block))
                {
                    if (!phi.Inputs.ContainsKey(predecessor))
                    {
                        phi.Inputs[predecessor] = _stacks[region].Last();
                        _method.Diagnostics.Warn(
                            "MSSA001",
                            $"{block} 的 {region} memory phi 缺少 {predecessor}，填入初始内存。");
                    }
                }
            }
        }
    }

    private ImmutableArray<MemoryPhi> MaterializePhis(BlockId block) =>
        _phis[block]
            .OrderBy(pair => pair.Key)
            .Select(pair => new MemoryPhi(
                block,
                pair.Key,
                pair.Value.Output,
                _graph.PredecessorsOf(block)
                    .Select(predecessor => new MemoryPhiInput(
                        predecessor,
                        pair.Value.Inputs[predecessor]))
                    .ToImmutableArray()))
            .ToImmutableArray();

    private MemoryId NewId() => new(_nextId++);
}
