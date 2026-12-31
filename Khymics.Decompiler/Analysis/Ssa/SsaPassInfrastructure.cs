using System.Collections.Immutable;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Analysis;

[Flags]
public enum SsaFacts
{
    None = 0,
    Expressions = 1,
    Uses = 2,
    Constants = 4,
    Types = 8,
    All = Expressions | Uses | Constants | Types
}

public interface ISsaPass
{
    string Name { get; }

    SsaFacts Reads => SsaFacts.All;

    bool Run(SsaPassContext context);
}

public sealed record SsaPassRunReport(
    int Iterations,
    bool Converged,
    ImmutableArray<string> ChangedPasses);

public sealed class SsaPassContext
{
    private SsaMethod _method;
    private int _passManagerDepth;
    private bool _partitionedMemoryDirty;

    public SsaPassContext(
        SsaMethod method,
        IReadOnlyDictionary<SsaValueId, ulong>? constants = null,
        IReadOnlyDictionary<OperationId, MachineOperation>? sourceOperations = null)
        : this(method, constants, sourceOperations, null) { }

    private SsaPassContext(
        SsaMethod method,
        IReadOnlyDictionary<SsaValueId, ulong>? constants,
        IReadOnlyDictionary<OperationId, MachineOperation>? sourceOperations,
        SsaBuildResult? build)
    {
        _method = method ?? throw new ArgumentNullException(nameof(method));
        Constants = method.Values.Values
            .Where(value => value.Constant is not null)
            .ToDictionary(value => value.Id, value => value.Constant!.Value);
        if (constants is not null)
        {
            foreach (var pair in constants)
            {
                Constants[pair.Key] = pair.Value;
            }
        }
        SourceOperations = sourceOperations?.ToImmutableDictionary()
            ?? ImmutableDictionary<OperationId, MachineOperation>.Empty;
        ControlFlow = build?.ControlFlow ?? ControlFlowGraph.FromSsa(method);
        Dominance = build?.Dominance ?? DominanceAnalysis.Compute(ControlFlow);
    }

    public SsaMethod Method => _method;

    public CancellationToken CancellationToken { get; internal set; }

    internal SsaFacts ChangedFacts { get; set; }

    public Dictionary<SsaValueId, ulong> Constants { get; }

    public ImmutableDictionary<OperationId, MachineOperation> SourceOperations { get; }

    public ControlFlowGraph ControlFlow { get; private set; } = null!;

    public DominanceInfo Dominance { get; private set; } = null!;

    public static SsaPassContext FromBuild(SsaBuildResult build) =>
        new(build.Method, build.Constants, build.SourceOperations, build);

    public bool ReplaceUses(IReadOnlyDictionary<SsaValueId, SsaValueId> replacements)
    {
        if (replacements.Count == 0)
        {
            return false;
        }

        SsaValueId Resolve(SsaValueId value)
        {
            var seen = new HashSet<SsaValueId>();
            while (replacements.TryGetValue(value, out var next) && seen.Add(value))
            {
                value = next;
            }

            return value;
        }

        var changed = false;
        RewriteOperations((_, operation) =>
        {
            // 墓碑上记的输入值号（写 sp 的死指令，见 Retire）跟着一起换，否则记录指向已被替换掉的值。
            if (operation.Opcode == MachineOpcode.Nop
                && operation.Attributes is { } retired
                && retired.TryGetValue(RetiredInputs, out var recorded)
                && recorded.Length > 0)
            {
                var resolved = string.Join(",", recorded.Split(',').Select(text =>
                    int.TryParse(text, System.Globalization.NumberStyles.Integer, System.Globalization.CultureInfo.InvariantCulture, out var id)
                        ? Resolve(new SsaValueId(id)).Id.ToString(System.Globalization.CultureInfo.InvariantCulture)
                        : text));
                return resolved == recorded ? operation : operation with { Attributes = retired.SetItem(RetiredInputs, resolved) };
            }

            var inputs = operation.Inputs.Select(Resolve).ToImmutableArray();
            var phiInputs = operation.PhiInputs
                .Select(input => input with { Value = Resolve(input.Value) })
                .ToImmutableArray();
            if (inputs.SequenceEqual(operation.Inputs)
                && phiInputs.SequenceEqual(operation.PhiInputs))
            {
                return operation;
            }

            changed = true;
            return operation with { Inputs = inputs, PhiInputs = phiInputs };
        });
        return changed;
    }

    public void RewriteOperations(Func<BlockId, SsaOperation, SsaOperation> transform)
    {
        ArgumentNullException.ThrowIfNull(transform);
        Dictionary<BlockId, SsaBlock>? blocks = null;
        foreach (var block in _method.Blocks.Values)
        {
            CancellationToken.ThrowIfCancellationRequested();
            ImmutableArray<SsaOperation>.Builder? operations = null;
            for (var i = 0; i < block.Operations.Length; i++)
            {
                var previous = block.Operations[i];
                var next = transform(block.Id, previous);
                if (ReferenceEquals(previous, next) || previous == next) continue;
                (operations ??= block.Operations.ToBuilder())[i] = next;
                // 移除定义改变活性与使用集合，本身不会创建新的可求值表达式。
                ChangedFacts |= SsaFacts.Uses;
                if (next.Opcode != MachineOpcode.Nop) ChangedFacts |= SsaFacts.Expressions;
            }

            if (operations is not null)
                (blocks ??= new(_method.Blocks))[block.Id] = block with { Operations = operations.MoveToImmutable() };
        }

        if (blocks is not null) Rebuild(blocks, _method.Values);
    }

    public bool UpdateTypes(IReadOnlyDictionary<SsaValueId, TypeConstraint> types)
    {
        var changed = false;
        var values = _method.Values.Values.ToDictionary(value => value.Id);
        foreach (var (id, type) in types)
        {
            // 按结构比较：证据不同但同型的约束不算变化，否则类型传播趟永远达不到不动点。
            if (values.TryGetValue(id, out var value)
                && !TypeConstraintShape.Same(value.Type, type))
            {
                ChangedFacts |= SsaFacts.Types;
                values[id] = value with { Type = type };
                changed = true;
            }
        }

        if (changed)
        {
            Rebuild(_method.Blocks, values);
        }

        return changed;
    }

    public bool UpdateConstants(IReadOnlyDictionary<SsaValueId, ulong> constants)
    {
        var changed = false;
        var values = _method.Values.Values.ToDictionary(value => value.Id);
        foreach (var (id, constant) in constants)
        {
            if (!values.TryGetValue(id, out var value))
            {
                continue;
            }

            var masked = value.Width is > 0 and < 64
                ? constant & ((1UL << value.Width) - 1)
                : constant;
            if (Constants.TryGetValue(id, out var previous)
                && previous == masked
                && value.Constant == masked)
            {
                continue;
            }

            Constants[id] = masked;
            ChangedFacts |= SsaFacts.Constants;
            values[id] = value with { Constant = masked };
            changed = true;
        }

        if (changed)
        {
            Rebuild(_method.Blocks, values);
        }

        return changed;
    }

    /// <summary>
    /// 添几个常量值，和重命名时种下的常量同形：版本 0（入口处定义）、整数型、带 <see cref="SsaValue.Constant"/>。一次重建。
    /// </summary>
    public ImmutableArray<SsaValueId> AddConstants(
        IReadOnlyList<(ulong Constant, int Width, Evidence.EvidenceSet Evidence)> constants)
    {
        ArgumentNullException.ThrowIfNull(constants);
        var values = _method.Values.Values.ToDictionary(value => value.Id);
        var next = values.Count == 0 ? 0 : values.Keys.Max(id => id.Id) + 1;
        var ids = ImmutableArray.CreateBuilder<SsaValueId>(constants.Count);
        foreach (var (constant, width, evidence) in constants)
        {
            var id = new SsaValueId(next++);
            var masked = width is > 0 and < 64
                ? constant & ((1UL << width) - 1)
                : constant;
            values[id] = new SsaValue(
                id,
                width,
                new TypeConstraint.Integer(width, Signedness.Unknown, evidence, IsZeroLiteral: masked == 0),
                $"const:{id.Id}",
                0,
                evidence,
                masked);
            Constants[id] = masked;
            ids.Add(id);
        }

        if (ids.Count > 0)
        {
            ChangedFacts |= SsaFacts.Types | SsaFacts.Constants;
            Rebuild(_method.Blocks, values);
        }

        return ids.MoveToImmutable();
    }

    public ImmutableDictionary<SsaValueId, BlockId> DefinitionBlocks()
    {
        var result = _method.Values.Values
            .Where(value => value.Version == 0 || Constants.ContainsKey(value.Id))
            .ToDictionary(value => value.Id, _ => _method.EntryBlock);
        foreach (var value in _method.Values.Values)
        {
            if (value.LandingPadBlock is { } lpBlock)
            {
                result[value.Id] = lpBlock;
            }
        }

        foreach (var block in _method.Blocks.Values)
        {
            foreach (var operation in block.Operations)
            {
                foreach (var output in operation.Outputs)
                {
                    result[output] = block.Id;
                }

                if (!operation.Kills.IsDefaultOrEmpty)
                {
                    foreach (var kill in operation.Kills)
                    {
                        result[kill] = block.Id;
                    }
                }
            }
        }

        return result.ToImmutableDictionary();
    }

    public MachineOperation? SourceOf(SsaOperation operation) =>
        SourceOperations.GetValueOrDefault(operation.SourceOperation);

    public static SsaOperation Tombstone(SsaOperation operation) =>
        operation with
        {
            Opcode = MachineOpcode.Nop,
            Inputs = [],
            Outputs = [],
            Kills = [],
            PhiInputs = [],
            MemoryInput = null,
            MemoryOutput = null
        };

    public static SsaOperation FoldedConstant(SsaOperation operation) =>
        Tombstone(operation) with { Outputs = operation.Outputs };

    /// <summary>墓碑上留下的记录：这条被删掉的指令原来的运算、输入值号、输出值号（见 <see cref="Retire"/>）。</summary>
    public const string RetiredOpcode = "retired.opcode";

    /// <inheritdoc cref="RetiredOpcode"/>
    public const string RetiredInputs = "retired.inputs";

    /// <inheritdoc cref="RetiredOpcode"/>
    public const string RetiredOutput = "retired.output";

    /// <summary>
    /// 删掉一条指令。写 sp 的指令（<c>mov sp, x20</c>、<c>sub sp, sp, #n</c>）在数据流上常常是死的——之后没有指令把 sp 当输入读
    /// （访存的基址已被拷贝传播换成了源值，调用也不把 sp 列为输入）——但「栈指针从这里起是这颗值」是机器事实：alloca 块、动态出参区在哪、
    /// 调用时栈顶在哪都由它定。所以墓碑上留一条记录（原运算、输入、输出的值号），不留在运算表里参与数据流（不给源值添使用、不产生语句）；
    /// 来源引擎据此还原那颗 sp 值的线性形（<see cref="Origins.OriginFacts"/>）。其余指令照旧只留空墓碑。
    /// </summary>
    public SsaOperation Retire(SsaOperation operation)
    {
        var dead = Tombstone(operation);
        if (operation.Opcode is MachineOpcode.Nop or MachineOpcode.Phi
            || operation.Outputs.Length != 1
            || !_method.Values.TryGetValue(operation.Outputs[0], out var output)
            || !TargetAbiDescriptor.For(_method.Abi).IsStackPointerRegister(output.Variable))
        {
            return dead;
        }

        return dead with
        {
            Attributes = (operation.Attributes ?? ImmutableDictionary<string, string>.Empty)
                .SetItem(RetiredOpcode, operation.Opcode.ToString())
                .SetItem(RetiredInputs, string.Join(",", operation.Inputs.Select(input => input.Id)))
                .SetItem(RetiredOutput, operation.Outputs[0].Id.ToString(System.Globalization.CultureInfo.InvariantCulture))
        };
    }

    internal void EnterPassManager() => _passManagerDepth++;

    internal void ExitPassManager()
    {
        if (_passManagerDepth > 0 && --_passManagerDepth == 0 && _partitionedMemoryDirty)
        {
            _partitionedMemoryDirty = false;
            RefreshControlFlow();
            _method.PartitionedMemory = BytePartitionedMemorySsa.Build(
                _method,
                ControlFlow,
                Dominance,
                _method.StackAnalysis);
        }
    }

    private void Rebuild(
        IReadOnlyDictionary<BlockId, SsaBlock> blocks,
        IReadOnlyDictionary<SsaValueId, SsaValue> values)
    {
        var previousPartitioned = _method.PartitionedMemory;
        var replacement = new SsaMethod(
            _method.Method,
            _method.EntryBlock,
            _method.EntryAddress)
        {
            Abi = _method.Abi,
            StackAnalysis = _method.StackAnalysis,
            HasUntombstonedForwardedSlots = _method.HasUntombstonedForwardedSlots
        };
        foreach (var value in values.Values.OrderBy(value => value.Id.Id))
        {
            replacement.AddValue(value);
        }

        foreach (var block in blocks.Values.OrderBy(block => block.Id.Id))
        {
            replacement.AddBlock(block);
        }

        foreach (var diagnostic in _method.Diagnostics.Items)
        {
            replacement.Diagnostics.Add(diagnostic);
        }

        _method = replacement;
        // 字节分区还取决于入口类型和地址偏移常量，只有操作没变不足以复用旧快照。
        if (previousPartitioned is not null)
        {
            if (_passManagerDepth > 0)
            {
                _partitionedMemoryDirty = true;
            }
            else
            {
                RefreshControlFlow();
                _method.PartitionedMemory = BytePartitionedMemorySsa.Build(
                    _method,
                    ControlFlow,
                    Dominance,
                    _method.StackAnalysis);
            }
        }
    }

    private void RefreshControlFlow()
    {
        ControlFlow = ControlFlowGraph.FromSsa(_method);
        Dominance = DominanceAnalysis.Compute(ControlFlow);
    }
}

public sealed class SsaPassManager
{
    private readonly ImmutableArray<ISsaPass> _passes;

    public SsaPassManager(IEnumerable<ISsaPass>? passes = null)
    {
        _passes = passes?.ToImmutableArray()
            ??
            [
                new PieceSubpieceSimplificationPass(),
                new AlgebraicSimplificationPass(),
                new ConstantFoldingPass(SsaConstantSolver.Scope.All),
                new CopyPropagationPass(),
                new EdgeZeroPhiInputPass(),
                new CommonSubexpressionEliminationPass(),
                new DeadCodeEliminationPass(),
                new TypeConstraintPropagationPass()
            ];
    }

    public ImmutableArray<ISsaPass> Passes => _passes;

    public SsaPassRunReport RunToFixedPoint(SsaPassContext context, int maxIterations = 32,
        CancellationToken cancellationToken = default)
    {
        ArgumentNullException.ThrowIfNull(context);
        ArgumentOutOfRangeException.ThrowIfNegativeOrZero(maxIterations);
        var token = cancellationToken.CanBeCanceled ? cancellationToken : context.CancellationToken;
        token.ThrowIfCancellationRequested();
        var previousToken = context.CancellationToken;
        var previousFacts = context.ChangedFacts;
        var changedPasses = ImmutableArray.CreateBuilder<string>();
        var pending = new bool[_passes.Length];
        Array.Fill(pending, true);
        var checkpoint = context.Method;
        var checkpointConstants = new Dictionary<SsaValueId, ulong>(context.Constants);
        var checkpointPending = (bool[])pending.Clone();
        var checkpointRound = 0;
        var interval = 1;
        var changes = SsaFacts.None;

        context.EnterPassManager();
        context.CancellationToken = token;
        try
        {
            for (var iteration = 1; iteration <= maxIterations; ++iteration)
            {
                for (var i = 0; i < _passes.Length; i++)
                {
                    if (!pending[i]) continue;
                    pending[i] = false;
                    token.ThrowIfCancellationRequested();
                    var pass = _passes[i];
                    context.ChangedFacts = SsaFacts.None;
                    var reported = pass.Run(context);
                    token.ThrowIfCancellationRequested();
                    var delta = context.ChangedFacts;
                    if (delta == SsaFacts.None && !reported) continue;
                    // 外部步骤可以直接写 Constants 表，未登记变更时保守地重查全部依赖。
                    if (delta == SsaFacts.None) delta = SsaFacts.All;
                    changes |= delta;
                    changedPasses.Add(pass.Name);
                    for (var j = 0; j < _passes.Length; j++)
                    {
                        if ((_passes[j].Reads & delta) != 0) pending[j] = true;
                    }
                }

                if (!pending.Contains(true))
                    return new SsaPassRunReport(iteration, true, changedPasses.ToImmutable());

                // Brent 环检测只保留一个快照。待处理的依赖集也属于状态，避免把不同的传播阶段判成振荡。
                var distance = iteration - checkpointRound;
                if (pending.AsSpan().SequenceEqual(checkpointPending)
                    && checkpointConstants.Count == context.Constants.Count
                    && SameGraph(checkpoint, context.Method)
                    && checkpointConstants.All(pair => context.Constants.TryGetValue(pair.Key, out var v) && pair.Value == v))
                {
                    context.Method.Diagnostics.Warn("SSA_REWRITE_CYCLE", $"SSA 重写在第 {iteration} 轮遇到周期 {distance}。");
                    return new SsaPassRunReport(iteration, false, changedPasses.ToImmutable());
                }

                if (distance == interval)
                {
                    checkpoint = context.Method;
                    checkpointConstants = new(context.Constants);
                    pending.CopyTo(checkpointPending, 0);
                    checkpointRound = iteration;
                    interval *= 2;
                }
            }

            context.Method.Diagnostics.Warn("PASS001", $"SSA pass 在 {maxIterations} 轮后仍未达到固定点。");
            return new SsaPassRunReport(maxIterations, false, changedPasses.ToImmutable());
        }
        finally
        {
            context.ChangedFacts |= previousFacts | changes;
            context.CancellationToken = previousToken;
            context.ExitPassManager();
        }
    }

    private static bool SameGraph(SsaMethod left, SsaMethod right)
    {
        if (ReferenceEquals(left, right)) return true;
        if (left.Values.Count != right.Values.Count || left.Blocks.Count != right.Blocks.Count) return false;
        foreach (var (key, block) in left.Blocks)
        {
            if (!right.Blocks.TryGetValue(key, out var other) || block.Operations.Length != other.Operations.Length)
                return false;
            if (ReferenceEquals(block, other)) continue;
            for (var i = 0; i < block.Operations.Length; i++)
            {
                var a = block.Operations[i];
                var b = other.Operations[i];
                if (ReferenceEquals(a, b)) continue;
                if (a.Opcode != b.Opcode || a.SourceOperation != b.SourceOperation || a.Address != b.Address
                    || a.MemoryInput != b.MemoryInput || a.MemoryOutput != b.MemoryOutput || a.MemoryRegion != b.MemoryRegion
                    || a.InputModifier != b.InputModifier || a.SpeculativeInputMask != b.SpeculativeInputMask
                    || !a.Inputs.SequenceEqual(b.Inputs) || !a.Outputs.SequenceEqual(b.Outputs)
                    || !a.PhiInputs.SequenceEqual(b.PhiInputs) || !a.Kills.SequenceEqual(b.Kills)
                    || a.Attributes?.Count != b.Attributes?.Count
                    || a.Attributes is not null && a.Attributes.Any(kv => !b.Attributes!.Contains(kv))) return false;
            }
        }
        foreach (var (key, value) in left.Values)
        {
            if (!right.Values.TryGetValue(key, out var other) || value.Constant != other.Constant
                || !TypeConstraintShape.Same(value.Type, other.Type)) return false;
        }
        return true;
    }
}
