using System.Collections.Immutable;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Analysis;

public interface ISsaPass
{
    string Name { get; }

    bool Run(SsaPassContext context);
}

public sealed record SsaPassRunReport(
    int Iterations,
    bool Converged,
    ImmutableArray<string> ChangedPasses);

public sealed class SsaPassContext
{
    private SsaMethod _method;

    public SsaPassContext(
        SsaMethod method,
        IReadOnlyDictionary<SsaValueId, ulong>? constants = null,
        IReadOnlyDictionary<OperationId, MachineOperation>? sourceOperations = null)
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
        RefreshControlFlow();
    }

    public SsaMethod Method => _method;

    public Dictionary<SsaValueId, ulong> Constants { get; }

    public ImmutableDictionary<OperationId, MachineOperation> SourceOperations { get; }

    public ControlFlowGraph ControlFlow { get; private set; } = null!;

    public DominanceInfo Dominance { get; private set; } = null!;

    public static SsaPassContext FromBuild(SsaBuildResult build) =>
        new(build.Method, build.Constants, build.SourceOperations);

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
        var blocks = _method.Blocks.Values.ToDictionary(
            block => block.Id,
            block => block with
            {
                Operations = block.Operations
                    .Select(operation => transform(block.Id, operation))
                    .ToImmutableArray()
            });
        Rebuild(blocks, _method.Values);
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
            || output.Variable != "sp")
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

    private void Rebuild(
        IReadOnlyDictionary<BlockId, SsaBlock> blocks,
        IReadOnlyDictionary<SsaValueId, SsaValue> values)
    {
        var replacement = new SsaMethod(
            _method.Method,
            _method.EntryBlock,
            _method.EntryAddress);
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
                new ConstantFoldingPass(),
                new OptimisticPhiConstantPass(),
                new CopyPropagationPass(),
                new EdgeZeroPhiInputPass(),
                new CommonSubexpressionEliminationPass(),
                new DeadCodeEliminationPass(),
                new TypeConstraintPropagationPass()
            ];
    }

    public ImmutableArray<ISsaPass> Passes => _passes;

    public SsaPassRunReport RunToFixedPoint(SsaPassContext context, int maxIterations = 32)
    {
        ArgumentNullException.ThrowIfNull(context);
        if (maxIterations <= 0)
        {
            throw new ArgumentOutOfRangeException(nameof(maxIterations));
        }

        var changedPasses = ImmutableArray.CreateBuilder<string>();
        for (var iteration = 1; iteration <= maxIterations; ++iteration)
        {
            var changed = false;
            foreach (var pass in _passes)
            {
                if (!pass.Run(context))
                {
                    continue;
                }

                changed = true;
                changedPasses.Add(pass.Name);
            }

            if (!changed)
            {
                return new SsaPassRunReport(iteration, true, changedPasses.ToImmutable());
            }
        }

        context.Method.Diagnostics.Warn(
            "PASS001",
            $"SSA pass 在 {maxIterations} 轮后仍未达到固定点。");
        return new SsaPassRunReport(maxIterations, false, changedPasses.ToImmutable());
    }
}
