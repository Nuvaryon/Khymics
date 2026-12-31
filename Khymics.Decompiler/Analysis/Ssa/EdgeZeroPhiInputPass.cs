using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Analysis;

/// <summary>
/// 条件分支的一条出边上被测的值必为 0：<c>cbz xN</c> 的跳转边、<c>cbnz xN</c> 的顺序边、<c>cmp xN, #0</c>（或
/// <c>tst xN, xN</c>）之后 <c>b.eq</c> 的跳转边 / <c>b.ne</c> 的顺序边（ISA 语义）。汇合点要一个 0 的时候，编译器常直接
/// 复用刚测过为 0 的那个寄存器，不再另写 <c>mov w8, #0</c>：<c>a != null &amp;&amp; a.ok</c>、<c>x?.Name</c> 的 null 臂，
/// φ 在这条边上的实参就是被测的值本身——一个引用，或者别的类型——把汇合出来的 bool / 结果和它连成一个 web，
/// 类型就被污染（<c>bool</c> 变成那个引用类型，<c>x?.Name</c> 的结果和 x 撞成冲突）。
///
/// 这条边上它和常量 0 相等，把 φ 在这条边上的实参换成同宽的常量 0。边可以先经过只有这一个前驱的块再进 φ 所在块：
/// 那些块只能从这条边进来，值在其中仍是 0（SSA 值不会被改写）。
///
/// 0 只是特例：<c>cmp xN, #C</c> 之后 <c>b.eq</c> 的跳转边 / <c>b.ne</c> 的顺序边上 xN 就是 C。LLVM SimplifyCFG 的
/// ForwardSwitchConditionToPHI 正是把 φ 在 case C 那条边上的常量 C 换成 switch 的条件变量（省一次立即数物化）：
/// <c>case CashPack2: bonus = 3;</c> 写出来成了 <c>bonus = cashPackType</c>，<c>int bonus</c> 被定成枚举。同样换回常量 C。
///
/// 被测的位要盖住流进 φ 的位：<c>cbz wN</c> 只说低 32 位是 0。32 位写出的值高位本来就是 0（写 w 寄存器零扩展）；
/// 64 位写出的值、入口活入的值（高位是调用者的），φ 又按 64 位用时，不能换。
/// 只用 ISA 语义与 SSA 结构，不绑方法、类型或 Unity 版本。
/// </summary>
public sealed class EdgeZeroPhiInputPass : ISsaPass
{
    public SsaFacts Reads => SsaFacts.Expressions | SsaFacts.Constants;

    /// <summary>沿单前驱链往上找测试的最大步数。</summary>
    private const int MaxChain = 8;

    public string Name => "edge-zero-phi-input";

    public bool Run(SsaPassContext context)
    {
        ArgumentNullException.ThrowIfNull(context);
        var method = context.Method;
        var abi = TargetAbiDescriptor.For(method.Abi);
        var produced = method.Blocks.Values
            .SelectMany(block => block.Operations)
            .SelectMany(operation => operation.Outputs)
            .ToHashSet();
        var definitions = new Dictionary<SsaValueId, SsaOperation>();
        foreach (var operation in method.Blocks.Values.SelectMany(block => block.Operations))
        {
            foreach (var output in operation.Outputs)
            {
                definitions[output] = operation;
            }
        }

        var edgeCache = new Dictionary<(BlockId Source, BlockId Target), (SsaValueId Value, int Width, ulong Constant)?>();
        var replacements = new List<(BlockId Block, int Operation, int Input, ulong Constant, int Width, EvidenceSet Evidence)>();
        foreach (var block in method.Blocks.Values)
        {
            for (var index = 0; index < block.Operations.Length; index++)
            {
                var phi = block.Operations[index];
                if (phi is not { Opcode: MachineOpcode.Phi, Outputs.Length: 1 }
                    || phi.PhiInputs.Length < 2
                    || !method.Values.TryGetValue(phi.Outputs[0], out var output))
                {
                    continue;
                }

                for (var input = 0; input < phi.PhiInputs.Length; input++)
                {
                    var (predecessor, value) = phi.PhiInputs[input];
                    // 实参都是同一个值的 φ 本来就是那个值：换掉一边反而凭空造出一次汇合。
                    if (context.Constants.ContainsKey(value)
                        || phi.PhiInputs.All(other => other.Value == value)
                        || !method.Values.TryGetValue(value, out var incoming))
                    {
                        continue;
                    }

                    var relevant = Math.Min(output.Width, produced.Contains(value) ? incoming.Width : abi.PointerBits);
                    if (ConstantOnEntry(method, abi, definitions, context.Constants, edgeCache, predecessor, block.Id, value, relevant) is { } constant)
                    {
                        replacements.Add((block.Id, index, input, constant, output.Width, phi.Evidence));
                    }
                }
            }
        }

        if (replacements.Count == 0)
        {
            return false;
        }

        var added = context.AddConstants(replacements.Select(item => (item.Constant, item.Width, item.Evidence)).ToArray());
        var byOperation = replacements
            .Select((item, order) => (item, constant: added[order]))
            .GroupBy(pair => (pair.item.Block, pair.item.Operation))
            .ToDictionary(group => group.Key, group => group.ToDictionary(pair => pair.item.Input, pair => pair.constant));
        var positions = method.Blocks.Values.ToDictionary(
            block => block.Id,
            block => block.Operations.Select((operation, index) => (operation, index)).ToDictionary(pair => pair.operation, pair => pair.index, SsaOperationReferenceComparer.Instance));
        context.RewriteOperations((blockId, operation) =>
        {
            if (operation.Opcode != MachineOpcode.Phi
                || !positions.TryGetValue(blockId, out var indices)
                || !indices.TryGetValue(operation, out var index)
                || !byOperation.TryGetValue((blockId, index), out var inputs))
            {
                return operation;
            }

            return operation with
            {
                PhiInputs = [.. operation.PhiInputs.Select((input, position) =>
                    inputs.TryGetValue(position, out var constant) ? input with { Value = constant } : input)]
            };
        });
        return true;
    }

    /// <summary>
    /// 从 <paramref name="predecessor"/> 进 <paramref name="target"/> 的那条边上 <paramref name="value"/> 的低
    /// <paramref name="bits"/> 位必等于某个常量（返回它）：这条边是一次相等测试的「相等」出边，或者 <paramref name="predecessor"/> 只有
    /// 一个前驱、它自己的入边是。
    /// </summary>
    private static ulong? ConstantOnEntry(
        SsaMethod method,
        TargetAbiDescriptor abi,
        IReadOnlyDictionary<SsaValueId, SsaOperation> definitions,
        IReadOnlyDictionary<SsaValueId, ulong> constants,
        Dictionary<(BlockId Source, BlockId Target), (SsaValueId Value, int Width, ulong Constant)?> edgeCache,
        BlockId predecessor,
        BlockId target,
        SsaValueId value,
        int bits)
    {
        for (var step = 0; step < MaxChain && method.Blocks.TryGetValue(predecessor, out var source); step++)
        {
            var key = (predecessor, target);
            if (!edgeCache.TryGetValue(key, out var tested))
            {
                tested = ConstantEdge(method, abi, source, definitions, constants, target);
                edgeCache[key] = tested;
            }

            if (tested is { } hit
                && hit.Value == value
                && hit.Width >= bits)
            {
                return hit.Width < 64 ? hit.Constant & ((1UL << hit.Width) - 1) : hit.Constant;
            }

            if (source.Predecessors.Length != 1 || source.Id == method.EntryBlock)
            {
                return null;
            }

            target = source.Id;
            predecessor = source.Predecessors[0];
        }

        return null;
    }

    /// <summary>
    /// <paramref name="block"/> 以相等测试结尾、<paramref name="target"/> 是它「相等」的那条出边时，返回被测的值、被测的位宽与它在这条边上等于的常量。
    /// </summary>
    private static (SsaValueId Value, int Width, ulong Constant)? ConstantEdge(
        SsaMethod method,
        TargetAbiDescriptor abi,
        SsaBlock block,
        IReadOnlyDictionary<SsaValueId, SsaOperation> definitions,
        IReadOnlyDictionary<SsaValueId, ulong> constants,
        BlockId target)
    {
        var branch = block.Operations.LastOrDefault(operation => operation.Opcode is not (MachineOpcode.Nop or MachineOpcode.Phi));
        if (branch is not { Opcode: MachineOpcode.ConditionalBranch, Inputs.Length: >= 1 }
            || block.Edges.IsDefaultOrEmpty)
        {
            return null;
        }

        // 若同一对 (block, target) 同时存在正常边和异常边，则经异常边进入 target 时分支尚未执行，
        // 等式条件不沿所有 (block -> target) 路径成立，不可改写 φ 输入。
        if (block.Edges.Any(edge => edge.Kind == ControlFlowEdgeKind.Exception && edge.Target == target))
        {
            return null;
        }

        var taken = block.Edges.Where(edge => edge.Kind == ControlFlowEdgeKind.True).Select(edge => edge.Target).ToArray();
        var fallthrough = block.Edges.Where(edge => edge.Kind == ControlFlowEdgeKind.False).Select(edge => edge.Target).ToArray();
        if (taken is not [{ } whenTrue] || fallthrough is not [{ } whenFalse] || whenTrue == whenFalse)
        {
            return null;
        }

        bool? equalWhenTaken = null;
        var compareZeroAttr = branch.Attributes?.GetValueOrDefault("compare-zero");
        if (string.Equals(compareZeroAttr, "eq", StringComparison.OrdinalIgnoreCase))
        {
            equalWhenTaken = true;
        }
        else if (string.Equals(compareZeroAttr, "ne", StringComparison.OrdinalIgnoreCase))
        {
            equalWhenTaken = false;
        }

        SsaValueId tested;
        ulong constant;
        SsaOperation widthSource;
        var mnemonic = branch.Attributes?.GetValueOrDefault("mnemonic")?.ToLowerInvariant();
        if (equalWhenTaken is not null || mnemonic is "cbz" or "cbnz")
        {
            equalWhenTaken ??= mnemonic == "cbz";
            tested = branch.Inputs[0];
            constant = 0;
            widthSource = branch;
        }
        else
        {
            var condAttr = branch.Attributes?.GetValueOrDefault("condition")?.ToLowerInvariant();
            bool? flagEqualWhenTaken = condAttr switch
            {
                "eq" => true,
                "ne" => false,
                _ => mnemonic switch
                {
                    "b.eq" or "beq" or "je" or "jz" => true,
                    "b.ne" or "bne" or "jne" or "jnz" => false,
                    _ => null
                }
            };
            if (flagEqualWhenTaken is not { } eqFlag
                || !definitions.TryGetValue(branch.Inputs[0], out var compare)
                || EqualityCompare(method, abi, compare, constants) is not { } compared)
            {
                return null;
            }

            equalWhenTaken = eqFlag;
            (tested, constant) = compared;
            widthSource = compare;
        }

        if ((equalWhenTaken.Value ? whenTrue : whenFalse) != target
            || FirstRegisterWidth(method, abi, widthSource, tested) is not { } width)
        {
            return null;
        }

        return (tested, width, constant);
    }

    /// <summary><c>cmp xN, #C</c>（或与存着常量的寄存器比）/ <c>tst</c> / <c>test</c>：Z 置位当且仅当被测寄存器等于 C / 0。返回被测 SSA 值与那个常量。</summary>
    private static (SsaValueId Tested, ulong Constant)? EqualityCompare(
        SsaMethod method,
        TargetAbiDescriptor abi,
        SsaOperation compare,
        IReadOnlyDictionary<SsaValueId, ulong> constants)
    {
        if (compare is not { Opcode: MachineOpcode.Compare, Inputs.Length: 2 })
        {
            return null;
        }

        var operation = compare.Attributes?.GetValueOrDefault("comparison-operation");
        var compareKind = compare.Attributes?.GetValueOrDefault("compare-kind")?.ToLowerInvariant();
        var mnemonic = compare.Attributes?.GetValueOrDefault("mnemonic")?.ToLowerInvariant();
        var effectiveKind = compareKind ?? mnemonic;
        return effectiveKind switch
        {
            "cmp" when operation is null && !RegisterOperandModifier.Has(compare, method.Abi) =>
                constants.TryGetValue(compare.Inputs[1], out var right) ? (compare.Inputs[0], right)
                : constants.TryGetValue(compare.Inputs[0], out var left) ? (compare.Inputs[1], left)
                : null,
            "tst" or "test" when (operation is "and" or null) && compare.Inputs[0] == compare.Inputs[1] =>
                (compare.Inputs[0], 0UL),
            _ => null
        };
    }

    /// <summary>被测寄存器的视图宽度：优先读属性，其次按目标 ABI 解析操作数文本，再兜底 SSA 值视图宽。</summary>
    private static int? FirstRegisterWidth(
        SsaMethod method,
        TargetAbiDescriptor abi,
        SsaOperation operation,
        SsaValueId tested)
    {
        var explicitWidth = operation.Attributes?.GetValueOrDefault("compare-width")
            ?? operation.Attributes?.GetValueOrDefault("width");
        if (!string.IsNullOrWhiteSpace(explicitWidth)
            && int.TryParse(explicitWidth, System.Globalization.NumberStyles.Integer, System.Globalization.CultureInfo.InvariantCulture, out var parsedWidth)
            && parsedWidth > 0)
        {
            return parsedWidth;
        }

        var text = operation.Attributes?.GetValueOrDefault("operand-text");
        if (!string.IsNullOrWhiteSpace(text)
            && abi.TryGetOperandRegisterWidth(text) is { } opWidth)
        {
            return opWidth;
        }

        if (method.Values.TryGetValue(tested, out var testedValue) && testedValue.ViewWidth > 0)
        {
            return testedValue.ViewWidth;
        }

        return null;
    }

    private sealed class SsaOperationReferenceComparer : IEqualityComparer<SsaOperation>
    {
        public static readonly SsaOperationReferenceComparer Instance = new();

        public bool Equals(SsaOperation? x, SsaOperation? y) => ReferenceEquals(x, y);

        public int GetHashCode(SsaOperation obj) => System.Runtime.CompilerServices.RuntimeHelpers.GetHashCode(obj);
    }
}
