using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Analysis;

internal sealed partial class SsaRenamer
{
    private readonly MachineMethod _machine;
    private readonly ControlFlowGraph _graph;
    private readonly DominanceInfo _dominance;
    private readonly Mem2RegResult _mem2Reg;
    private readonly IReadOnlyDictionary<BlockId, ImmutableArray<PlannedOperation>> _plan;
    private readonly Dictionary<BlockId, Dictionary<string, MutableSsaOperation>> _phis;
    private readonly HashSet<string> _trackedVariables;
    private readonly Dictionary<BlockId, List<MutableSsaOperation>> _operations = [];
    private readonly Dictionary<string, Stack<SsaValueId>> _stacks = new(StringComparer.Ordinal);
    private readonly Dictionary<string, int> _versions = new(StringComparer.Ordinal);
    private readonly Dictionary<SsaValueId, SsaValue> _values = [];
    private readonly Dictionary<SsaValueId, SsaDefinition> _definitions = [];
    private readonly Dictionary<SsaValueId, ulong> _constants = [];
    private readonly Dictionary<ValueId, SsaValueId> _machineValues = [];
    private readonly HashSet<BlockId> _visited = [];
    private HashSet<ValueId>? _floatEncoded;
    private HashSet<BlockId>? _landingPads;
    private int _nextValue;
    private int _nextPhiOperation;

    private static readonly string[] PersonalityRegisters = ["x0", "x1"];

    /// <summary>LSDA 异常边指向的块：入口寄存器状态由 unwinder 决定。</summary>
    private HashSet<BlockId> LandingPads =>
        _landingPads ??= _machine.Blocks.Values
            .SelectMany(block => block.Successors)
            .Where(edge => edge.Kind == ControlFlowEdgeKind.Exception && edge.Target is { })
            .Select(edge => edge.Target!.Value)
            .ToHashSet();

    public SsaRenamer(
        MachineMethod machine,
        ControlFlowGraph graph,
        DominanceInfo dominance,
        Mem2RegResult mem2Reg,
        IReadOnlyDictionary<BlockId, ImmutableArray<PlannedOperation>> plan,
        IReadOnlyDictionary<string, ImmutableHashSet<BlockId>> phiPlacement,
        IEnumerable<string>? trackedVariables = null)
    {
        _machine = machine;
        _graph = graph;
        _dominance = dominance;
        _mem2Reg = mem2Reg;
        _plan = plan;
        _trackedVariables = trackedVariables is not null
            ? new HashSet<string>(trackedVariables, StringComparer.Ordinal)
            : new HashSet<string>(StringComparer.Ordinal);
        _phis = graph.Blocks.ToDictionary(
            block => block,
            _ => new Dictionary<string, MutableSsaOperation>(StringComparer.Ordinal));
        var minimumOperation = plan.Values.SelectMany(value => value)
            .Select(operation => operation.Source.Id.Id)
            .DefaultIfEmpty(0)
            .Min();
        _nextPhiOperation = minimumOperation <= 0 ? minimumOperation - 1 : -1;
        foreach (var (variable, blocks) in phiPlacement)
        {
            foreach (var block in blocks)
            {
                _phis[block][variable] = new MutableSsaOperation(
                    new OperationId(_nextPhiOperation--),
                    MachineOpcode.Phi,
                    EvidenceSet.Empty);
            }
        }
    }

    public SsaBuildResult Run()
    {
        InitializeSeeds();
        if (_graph.Reachable.Contains(_graph.Entry))
        {
            Visit(_graph.Entry, true);
        }

        foreach (var block in _graph.Blocks.Where(block => !_visited.Contains(block)))
        {
            _machine.Diagnostics.Warn(
                "SSA004",
                $"不可达块 {block} 采用局部保守 rename，不参与支配边界计算。");
            Visit(block, false);
        }

        CompleteMissingPhiInputs();
        NarrowPhiWidths();
        var sourceOperations = BuildSourceOperationMap();
        var method = MaterializeMethod();
        var uses = BuildUses(method);
        return new SsaBuildResult(
            method,
            _graph,
            _dominance,
            _mem2Reg,
            _definitions.ToImmutableDictionary(),
            uses,
            _constants.ToImmutableDictionary(),
            sourceOperations,
            _machineValues.ToImmutableDictionary());
    }

    /// <summary>
    /// φ 的位宽取汇进它的那些定义里最宽的一个，而不是这个寄存器在全方法里最宽的那次写（<see cref="InferWidth"/>）。
    /// AArch64 写 w / s 视图会把寄存器其余位清零，值本身就是那 32 位：`mov w20, wzr` 起头、`add w20, w8, w20`
    /// 累加的 int，只因为方法开头 `adrp x20, …` 拿 x20 当过指针，循环头的 φ 就被定成 64 位，渲染成 `long num = 0L`；
    /// `fdiv s3, …` 汇成的 φ 因为别处 `ldr q3` 定成 128 位，渲染成 double。非 φ 的定义本来就按自己写的视图定宽，
    /// φ 跟着它的输入走，与它们一致。未定义的输入（调用破坏、入口 undef）不带值，不参与；一个可用输入都没有的 φ 保持原宽。
    /// φ 套 φ（循环里的汇合）按不动点从 0 往上收，只会变窄、不会比原宽更宽。
    /// </summary>
    private void NarrowPhiWidths()
    {
        var phis = _phis.Values
            .SelectMany(map => map.Values)
            .Where(phi => phi.Outputs.Count == 1)
            .ToDictionary(phi => phi.Outputs[0]);
        var widths = phis.Keys.ToDictionary(id => id, _ => 0);
        var changed = true;
        while (changed)
        {
            changed = false;
            foreach (var (output, phi) in phis)
            {
                var width = widths[output];
                foreach (var input in phi.PhiInputs.Values)
                {
                    var incoming = widths.TryGetValue(input, out var nested)
                        ? nested
                        : _definitions.TryGetValue(input, out var definition) && definition.Kind == SsaDefinitionKind.Undef
                            ? 0
                            : _values[input].Width;
                    width = Math.Max(width, incoming);
                }

                if (width != widths[output])
                {
                    widths[output] = width;
                    changed = true;
                }
            }
        }

        foreach (var (output, width) in widths)
        {
            if (width > 0 && width < _values[output].Width)
            {
                _values[output] = _values[output] with { Width = width };
            }
        }
    }

    private bool IsFloatEncoded(MachineValue value) =>
        FloatEncodedValues.Contains(value.Id);

    private HashSet<ValueId> FloatEncodedValues =>
        _floatEncoded ??= _machine.Blocks.Values
            .SelectMany(block => block.Operations)
            .Where(operation => operation.Attributes.ContainsKey("float-immediate"))
            .SelectMany(operation => operation.Inputs)
            .ToHashSet();

    private void InitializeSeeds()
    {
        var variables = _plan.Values.SelectMany(operations => operations)
            .SelectMany(operation => operation.Uses.Select(use => use.Variable)
                .Concat(operation.Definitions.Select(definition => definition.Variable)))
            .ToHashSet(StringComparer.Ordinal);
        // 按变量名分好组再种。每个常量立即数都是自己的变量，几千条指令的方法有上万个；
        // 逐变量再扫一遍全部机器值是二次方，InitializeNameParts 那种方法卡在这里几分钟。
        var seedsByVariable = _machine.Values.Values
            .Where(value => value.Kind != MachineValueKind.OperationResult)
            .ToLookup(
                value => SsaConstructionPlanner.VariableForValue(_machine, value.Id),
                StringComparer.Ordinal);
        foreach (var group in seedsByVariable)
        {
            variables.Add(group.Key);
        }

        foreach (var variable in variables.OrderBy(value => value, StringComparer.Ordinal))
        {
            var seeds = seedsByVariable[variable]
                .OrderBy(value => value.Id.Id)
                .ToArray();
            var seed = seeds.FirstOrDefault();
            var width = seed?.Width ?? InferWidth(variable);
            var kind = seed?.Kind switch
            {
                MachineValueKind.Constant => SsaDefinitionKind.Constant,
                MachineValueKind.RegisterInput => SsaDefinitionKind.Input,
                _ => SsaDefinitionKind.Undef
            };
            var evidence = seed?.Evidence ?? EvidenceSet.Empty;
            // `fmov s0, #2.5` 的立即数在寄存器里是浮点编码。当成整数种下去，它汇流的 φ 会与
            // 真正的浮点运算撞成 Conflict，最终写出 `1075838976UL`——本该是 `2.5f`。
            var constant = seed?.Constant is { } bits
                ? Mask(bits, width)
                : (ulong?)null;
            TypeConstraint type = seed?.Kind switch
            {
                MachineValueKind.Constant when seeds.Any(IsFloatEncoded) =>
                    new TypeConstraint.Float(width <= 32 ? 32 : 64, evidence),
                MachineValueKind.Constant =>
                    new TypeConstraint.Integer(width, Signedness.Unknown, evidence, IsZeroLiteral: constant == 0),
                _ => new TypeConstraint.Unknown(evidence)
            };
            var id = new SsaValueId(_nextValue++);
            var value = new SsaValue(id, width, type, variable, 0, evidence, constant);
            _values[id] = value;
            _versions[variable] = 0;
            _stacks[variable] = new Stack<SsaValueId>([id]);
            _definitions[id] = new SsaDefinition(id, kind, _graph.Entry, null, variable);
            foreach (var machineSeed in seeds)
            {
                _machineValues[machineSeed.Id] = id;
                if (machineSeed.Constant is { } machineBits)
                {
                    _constants[id] = Mask(machineBits, machineSeed.Width);
                }
            }
        }
    }

}
