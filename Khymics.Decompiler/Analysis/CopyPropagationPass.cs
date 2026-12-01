using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Analysis;

public sealed class CopyPropagationPass : ISsaPass
{
    public string Name => "copy-propagation";

    public bool Run(SsaPassContext context)
    {
        // 调用把 caller-saved 标成 Kill 而不是 Output。编译器用 fmov 把 HFA 后几个
        // lane 搬进 callee-saved；这里若把这次搬移消掉，后面读到的就是未绑定 live-in
        // v1，下一次同 ABI 返回会按寄存器名把分量抢走。Kill 没有赋值语句，不能当拷贝源。
        // v0 是 Output，s8 = copy(v0) 仍然传播。
        var killed = KilledValues(context.Method);
        Dictionary<SsaValueId, SsaOperation>? producers = null;
        Dictionary<SsaValueId, List<SsaOperation>>? usesByValue = null;
        var replacements = new Dictionary<SsaValueId, SsaValueId>();
        var removed = new HashSet<OperationId>();
        foreach (var operation in context.Method.Blocks.Values.SelectMany(block => block.Operations))
        {
            SsaValueId? replacement = null;
            if (operation.Opcode == MachineOpcode.Copy
                && operation.Inputs.Length == 1
                && operation.Outputs.Length == 1
                && operation.MemoryInput is null
                && operation.MemoryOutput is null
                // 多通道 dup/movi/mvni 不是改名。消掉之后 str q 只剩一条 lane。
                && operation.Attributes?.GetValueOrDefault("vector-splat") != "true"
                && !MovesLowBitsOfAWiderValue(context.Method, operation, ref producers)
                && !ZeroExtends32BitInto64BitConsumer(context.Method, operation, ref producers, ref usesByValue))
            {
                replacement = operation.Inputs[0];
            }

            if (replacement is { } value
                && value != operation.Outputs[0]
                && !killed.Contains(value))
            {
                replacements[operation.Outputs[0]] = value;
                removed.Add(operation.SourceOperation);
            }
        }

        CollectRedundantPhis(context.Method, killed, replacements, removed);
        if (replacements.Count == 0)
        {
            return false;
        }

        context.ReplaceUses(replacements);
        context.RewriteOperations((_, operation) =>
            removed.Contains(operation.SourceOperation)
                ? context.Retire(operation)
                : operation);
        return true;
    }

    /// <summary>
    /// ARM64（ARM ARM C1.2.4）：<c>mov w8, w21</c> 把 32 位源零扩展进 64 位寄存器 <c>x8</c>（高 32 位清零）。
    /// 若其输出被 64 位按位运算（<c>orr/and/eor x...</c>，除高 32 位全零的掩码 <c>and</c>）消费，则这条 <c>mov w</c>
    /// 并非无操作改名，必须保留给降层的 <c>ZeroExtend32BitRegisterWrite</c> 显式写出 <c>(ulong)(uint)v</c>，
    /// 避免有符号 32 位值按 C# 符号扩展污染高 32 位。
    /// 注意：普通 64 位算术/地址/比较/存储（<c>add/sub/lsl/cmp/str x</c>）不经 <c>ZeroExtend32BitRegisterWrite</c>，
    /// 阻断其拷贝传播反而会切断数组游标、高位下标与循环归纳变量的 SSA 定义链。
    /// 使用预建 use 表确保线性复杂度 O(N)，消除大方法 O(N²) 扫描。
    /// </summary>
    private static bool ZeroExtends32BitInto64BitConsumer(
        SsaMethod method,
        SsaOperation operation,
        ref Dictionary<SsaValueId, SsaOperation>? producers,
        ref Dictionary<SsaValueId, List<SsaOperation>>? usesByValue)
    {
        if (operation.Attributes?.GetValueOrDefault("operand-text")?.TrimStart() is not { Length: > 0 } text
            || text[0] is not ('w' or 'W'))
        {
            return false;
        }

        // `fmov w10, s0` 是 32 位标量浮点到 GPR 的位搬移（不是带符号 int32 的零扩展），
        // 保持传播才能让下游 RegisterValueConstructionFolding 直接把低 32 位还成 float 字段（如 CameraState.CustomBlendable）。
        if (method.Values.TryGetValue(operation.Inputs[0], out var source)
            && source.Variable.StartsWith('v'))
        {
            return false;
        }

        usesByValue ??= BuildUsesByValue(method);
        var output = operation.Outputs[0];
        if (!usesByValue.TryGetValue(output, out var consumers))
        {
            return false;
        }

        // 若源值本身来自 64 位定义或入口活入寄存器（Version == 0，非 32 位 W 寄存器写，高 32 位可能非零，
        // 如 `mov w8, w21` 或首条指令 `mov w0, w0` 截断 64 位 x0），
        // 则 `mov wD, wN` 既截断又清零高 32 位，对任何 64 位逻辑/移位/除法/比较/存储消费者都不是纯改名。
        var truncatesWiderSource = source is { Constant: null }
            && (source.Width > 32 || source.Version == 0)
            && !ProducedBy32BitRegisterWrite(method, operation.Inputs[0], ref producers);
        // `Call`/`Return` 的 SSA 输入按 ABI 快照整排寄存器（不含 w/x 宽度），只有在源值确由 64 位指令写出
        // （而非入口 Version==0 的普通 32 位形参/结构体字）时，才把 `mov w` 视为对调用/返回的显式 32 位清零。
        var truncatesExplicit64BitProducer = source is { Constant: null, Version: > 0 }
            && ProducedBy64BitRegisterWrite(method, operation.Inputs[0], ref producers);

        // 沿 Phi 传递追踪实际消费者（避免 `mov w8, w21` 经 Phi 流向 64 位消费者时被当纯改名消掉，
        // 同时又不误伤普通 32 位 int 循环 φ）。
        var visited = new HashSet<SsaValueId> { output };
        var worklist = new Queue<SsaValueId>();
        worklist.Enqueue(output);
        while (worklist.Count > 0)
        {
            var current = worklist.Dequeue();
            if (!usesByValue.TryGetValue(current, out var currentConsumers))
            {
                continue;
            }

            foreach (var candidate in currentConsumers)
            {
                if (candidate.Opcode == MachineOpcode.Phi)
                {
                    if (candidate.Outputs.Length == 1 && visited.Add(candidate.Outputs[0]))
                    {
                        worklist.Enqueue(candidate.Outputs[0]);
                    }

                    continue;
                }

                // `str w9, [x8]` / `ldr w9, [x8]` 的 operand-text 以 'w' 开头，但作为基址/64 位下标寄存器
                // 消费的是整颗 64 位 x8，不可丢掉 32 位零扩展。
                if (truncatesWiderSource
                    && candidate.Opcode is MachineOpcode.Load or MachineOpcode.Store
                    && UsesAs64BitAddressOrIndex(candidate, current))
                {
                    return true;
                }

                // `fmov d0, x8` 的 operand-text 以 'd' 开头，但源是 64 位 x8，不可丢掉 32 位零扩展。
                if (truncatesWiderSource
                    && candidate.Opcode is MachineOpcode.Copy or MachineOpcode.BitCast
                    && Is64BitFloatMoveFromGpr(candidate))
                {
                    return true;
                }

                // `scvtf d0, x8` / `ucvtf s0, x8` 消费 64 位整数源寄存器，不可丢掉 32 位零扩展。
                if (truncatesWiderSource
                    && candidate.Opcode == MachineOpcode.FloatConvert
                    && Is64BitGprSourceOperand(candidate, method, current))
                {
                    return true;
                }

                // `bfi`/`extr`/`ror`/`rev`/`clz` 等 Opaque/Piece/Subpiece 若操作 64 位寄存器，不可丢掉 32 位零扩展。
                if (truncatesWiderSource
                    && candidate.Opcode is MachineOpcode.Opaque or MachineOpcode.Piece or MachineOpcode.Subpiece
                    && Is64BitConsumer(candidate, method))
                {
                    return true;
                }

                // `Call`/`TailCall`/`Return` 无 w/x 操作数宽度文本：仅在源值确由 64 位指令产出时保留 `mov w` 的高 32 位清零，
                // 避免把入口 32 位形参/多寄存器结构体字（Version==0）传参前的 `mov w` 拦成多余拷贝。
                if (truncatesExplicit64BitProducer
                    && candidate.Opcode is MachineOpcode.Call or MachineOpcode.TailCall or MachineOpcode.Return)
                {
                    return true;
                }

                var isBitwise = candidate.Opcode is MachineOpcode.Or or MachineOpcode.And or MachineOpcode.Xor;
                var isWidthSensitive64 = truncatesWiderSource
                    && candidate.Opcode is MachineOpcode.LogicalShiftRight
                        or MachineOpcode.ArithmeticShiftRight
                        or MachineOpcode.ShiftLeft
                        or MachineOpcode.UnsignedDivide
                        or MachineOpcode.SignedDivide
                        or MachineOpcode.Compare
                        or MachineOpcode.Store
                        or MachineOpcode.Multiply
                        or MachineOpcode.Add
                        or MachineOpcode.Subtract
                        or MachineOpcode.ConditionalBranch
                        or MachineOpcode.Select;
                if (!isBitwise && !isWidthSensitive64)
                {
                    continue;
                }

                if (candidate.Attributes?.GetValueOrDefault("operand-text")?.TrimStart() is not { Length: > 0 } useText
                    || useText[0] is not ('x' or 'X'))
                {
                    continue;
                }

                // `and x8, x20, #0xff` 这类掩码高 32 位全为 0 的 64 位按位与本身就清零高 32 位，
                // `mov w20, w0` 对其完全是冗余改名，不应阻止拷贝传播（否则会破坏 byte/ushort 局部定型）。
                // 但 `bic`（invert-rhs == "true"）的有效掩码是 `~mask`（高 32 位全 1），绝不能豁免！
                if (candidate.Opcode == MachineOpcode.And
                    && candidate.Attributes?.GetValueOrDefault("invert-rhs") != "true"
                    && candidate.Inputs.Any(input =>
                        input != current
                        && method.Values.TryGetValue(input, out var maskVal)
                        && maskVal.Constant is { } mask
                        && (mask & ~0xFFFFFFFFUL) == 0))
                {
                    continue;
                }

                return true;
            }
        }

        return false;
    }

    private static bool UsesAs64BitAddressOrIndex(SsaOperation operation, SsaValueId value)
    {
        if (operation.Attributes is null)
        {
            return false;
        }

        if (operation.Attributes.TryGetValue("addressInput", out var addrText)
            && int.TryParse(addrText, out var addrIdx)
            && addrIdx >= 0
            && addrIdx < operation.Inputs.Length
            && operation.Inputs[addrIdx] == value)
        {
            return true;
        }

        if (operation.Attributes.TryGetValue("indexInput", out var idxText)
            && int.TryParse(idxText, out var idxPos)
            && idxPos >= 0
            && idxPos < operation.Inputs.Length
            && operation.Inputs[idxPos] == value)
        {
            var text = operation.Attributes.GetValueOrDefault("operand-text") ?? string.Empty;
            if (!text.Contains("sxtw", StringComparison.OrdinalIgnoreCase)
                && !text.Contains("uxtw", StringComparison.OrdinalIgnoreCase))
            {
                return true;
            }
        }

        return false;
    }

    private static bool Is64BitFloatMoveFromGpr(SsaOperation operation)
    {
        if (operation.Attributes?.GetValueOrDefault("operand-text") is not { Length: > 0 } text)
        {
            return false;
        }

        var comma = text.IndexOf(',');
        if (comma < 0)
        {
            return false;
        }

        var dst = text[..comma].TrimStart();
        var src = text[(comma + 1)..].TrimStart();
        return dst.Length > 0 && dst[0] is 'd' or 'D'
            && src.Length > 0 && src[0] is 'x' or 'X';
    }

    private static bool Is64BitGprSourceOperand(SsaOperation operation, SsaMethod method, SsaValueId current)
    {
        if (operation.Attributes?.GetValueOrDefault("operand-text") is { Length: > 0 } text)
        {
            var comma = text.IndexOf(',');
            if (comma >= 0)
            {
                var src = text[(comma + 1)..].TrimStart();
                if (src.Length > 0 && src[0] is 'x' or 'X')
                {
                    return true;
                }

                if (src.Length > 0 && src[0] is 'w' or 'W')
                {
                    return false;
                }
            }
        }

        return method.Values.TryGetValue(current, out var info) && info.Width >= 64;
    }

    private static bool Is64BitConsumer(SsaOperation operation, SsaMethod method)
    {
        if (operation.Attributes?.GetValueOrDefault("operand-text") is { Length: > 0 } text)
        {
            var trimmed = text.TrimStart();
            if (trimmed.Length > 0 && trimmed[0] is 'x' or 'X')
            {
                return true;
            }

            if (trimmed.Length > 0 && trimmed[0] is 'w' or 'W')
            {
                return false;
            }
        }

        return operation.Outputs.Any(o => method.Values.TryGetValue(o, out var info) && info.Width >= 64);
    }

    private static bool ProducedBy32BitRegisterWrite(
        SsaMethod method,
        SsaValueId value,
        ref Dictionary<SsaValueId, SsaOperation>? producers)
    {
        producers ??= BuildProducers(method);
        return producers.TryGetValue(value, out var producer)
            && producer.Attributes?.GetValueOrDefault("operand-text")?.TrimStart() is { Length: > 0 } text
            && text[0] is 'w' or 'W';
    }

    private static bool ProducedBy64BitRegisterWrite(
        SsaMethod method,
        SsaValueId value,
        ref Dictionary<SsaValueId, SsaOperation>? producers)
    {
        producers ??= BuildProducers(method);
        return producers.TryGetValue(value, out var producer)
            && producer.Attributes?.GetValueOrDefault("operand-text")?.TrimStart() is { Length: > 0 } text
            && text[0] is 'x' or 'X';
    }

    private static Dictionary<SsaValueId, SsaOperation> BuildProducers(SsaMethod method) =>
        method.Blocks.Values
            .SelectMany(block => block.Operations)
            .SelectMany(candidate => candidate.Outputs.Select(output => (Output: output, Operation: candidate)))
            .GroupBy(pair => pair.Output)
            .ToDictionary(group => group.Key, group => group.First().Operation);

    private static Dictionary<SsaValueId, List<SsaOperation>> BuildUsesByValue(SsaMethod method)
    {
        var map = new Dictionary<SsaValueId, List<SsaOperation>>();
        foreach (var block in method.Blocks.Values)
        {
            foreach (var op in block.Operations)
            {
                foreach (var input in op.Inputs)
                {
                    if (!map.TryGetValue(input, out var list))
                    {
                        map[input] = list = [];
                    }

                    list.Add(op);
                }

                foreach (var phiInput in op.PhiInputs)
                {
                    if (!map.TryGetValue(phiInput.Value, out var list))
                    {
                        map[phiInput.Value] = list = [];
                    }

                    list.Add(op);
                }
            }
        }

        return map;
    }

    /// <summary>
    /// <c>fmov s0, w1</c> 只搬 w1 的低 32 位。x1 若是更宽的值（按两枚寄存器传的结构体前 8 字节、
    /// 一次 8 字节读、<c>lsr x8, x1, #32</c>），s0 是它的第 0 条 32 位 lane，不是它的别名。
    /// </summary>
    private static bool MovesLowBitsOfAWiderValue(
        SsaMethod method,
        SsaOperation operation,
        ref Dictionary<SsaValueId, SsaOperation>? producers) =>
        operation.Attributes?.GetValueOrDefault("float-immediate") is { } text
        && int.TryParse(text, out var moved)
        && method.Values.TryGetValue(operation.Inputs[0], out var source)
        && source.Constant is null
        && source.Width > moved
        || MovesLowLaneOfAVector(method, operation, ref producers);

    /// <summary>
    /// 反方向同理：<c>fmov w8, s0</c> 只搬 v0 的低 32 位。v0 若是按 lane 算出来的向量（<c>add v0.2s</c>、<c>fcvtzs v0.2s</c>、
    /// 逐 lane 比较 / 位选择、lane 插入），w8 是它的第 0 条 lane；当成别名并掉的话，后面的 <c>add w9, w25, w8</c> 读到的是整颗向量。
    /// 标量浮点运算、调用返回这类只有低位有意义的值仍按别名传播。
    /// </summary>
    private static bool MovesLowLaneOfAVector(
        SsaMethod method,
        SsaOperation operation,
        ref Dictionary<SsaValueId, SsaOperation>? producers)
    {
        if (!method.Values.TryGetValue(operation.Inputs[0], out var source)
            || source.Constant is not null
            || !source.Variable.StartsWith('v')
            || !method.Values.TryGetValue(operation.Outputs[0], out var target)
            || target.Width <= 0
            || source.Width <= target.Width)
        {
            return false;
        }

        producers ??= method.Blocks.Values
            .SelectMany(block => block.Operations)
            .SelectMany(candidate => candidate.Outputs.Select(output => (Output: output, Operation: candidate)))
            .GroupBy(pair => pair.Output)
            .ToDictionary(group => group.Key, group => group.First().Operation);
        var seen = new HashSet<SsaValueId>();
        var work = new Queue<SsaValueId>();
        work.Enqueue(operation.Inputs[0]);
        while (work.Count > 0)
        {
            var current = work.Dequeue();
            if (!seen.Add(current) || !producers.TryGetValue(current, out var producer))
            {
                continue;
            }

            if (producer.Opcode == MachineOpcode.Phi)
            {
                foreach (var phiInput in producer.PhiInputs)
                {
                    work.Enqueue(phiInput.Value);
                }

                continue;
            }

            var attributes = producer.Attributes;
            var text = attributes?.GetValueOrDefault("operand-text") ?? "";
            // `ldr q0, [sp]` 读进来的 16 字节里装着几条 lane（溅出去的整条向量），w8 只是低 32 位。
            if (producer.Opcode == MachineOpcode.Load
                && int.TryParse(attributes?.GetValueOrDefault("size"), out var loaded)
                && loaded * 8 > target.Width)
            {
                return true;
            }

            if (attributes?.GetValueOrDefault("simd-lanes") is { } lanes && lanes != "1"
                || attributes?.GetValueOrDefault("vector-insert") == "true"
                || attributes?.GetValueOrDefault("family") is "simd-compare" or "simd-select"
                || text.Contains(".8b", StringComparison.Ordinal)
                || text.Contains(".16b", StringComparison.Ordinal)
                || text.Contains(".2s", StringComparison.Ordinal)
                || text.Contains(".4s", StringComparison.Ordinal)
                || text.Contains(".2d", StringComparison.Ordinal))
            {
                return true;
            }
        }

        return false;
    }

    /// <summary>
    /// 冗余 φ 消除（Braun 等 2013，含强连通分量）：一个 φ 若除自己外只剩一个不同的操作数，
    /// 它就是那个操作数的别名；互相引用的一组 φ（循环里原样转手的变量）只要对外的操作数唯一，
    /// 整组都是别名。
    ///
    /// 只认「全部输入相同」会漏掉循环不变量——<c>φ(v, 自己)</c>——和 φ 环。它们照实落成每圈末尾
    /// 的 <c>x = y</c> 搬运，既让循环里多出一串没人读的变量，也让本来能合并的汇合点各带一份
    /// 不同的搬运而合不拢。被 kill 的值不能当别名（见上）。
    /// </summary>
    private static void CollectRedundantPhis(
        SsaMethod method,
        HashSet<SsaValueId> killed,
        Dictionary<SsaValueId, SsaValueId> replacements,
        HashSet<OperationId> removed)
    {
        var phis = new Dictionary<SsaValueId, (SsaOperation Operation, SsaValueId[] Operands)>();
        foreach (var operation in method.Blocks.Values.SelectMany(block => block.Operations))
        {
            if (operation.Opcode == MachineOpcode.Phi
                && operation.Outputs.Length == 1
                && operation.PhiInputs.Length != 0
                && operation.MemoryOutput is null)
            {
                phis[operation.Outputs[0]] = (
                    operation,
                    [.. operation.PhiInputs.Select(input => Resolve(replacements, input.Value)).Distinct()]);
            }
        }

        if (phis.Count == 0)
        {
            return;
        }

        // Tarjan：强连通分量按「被引用的先出」的顺序产出，外层 φ 看到的是已经化简过的操作数。
        var index = new Dictionary<SsaValueId, int>();
        var low = new Dictionary<SsaValueId, int>();
        var onStack = new HashSet<SsaValueId>();
        var stack = new Stack<SsaValueId>();
        var components = new List<List<SsaValueId>>();
        var counter = 0;
        foreach (var root in phis.Keys)
        {
            if (index.ContainsKey(root))
            {
                continue;
            }

            var work = new Stack<(SsaValueId Node, int Next)>();
            work.Push((root, 0));
            index[root] = low[root] = counter++;
            stack.Push(root);
            onStack.Add(root);
            while (work.Count > 0)
            {
                var (node, next) = work.Pop();
                var operands = phis[node].Operands;
                if (next < operands.Length)
                {
                    work.Push((node, next + 1));
                    var target = operands[next];
                    if (!phis.ContainsKey(target))
                    {
                        continue;
                    }

                    if (!index.ContainsKey(target))
                    {
                        index[target] = low[target] = counter++;
                        stack.Push(target);
                        onStack.Add(target);
                        work.Push((target, 0));
                    }
                    else if (onStack.Contains(target))
                    {
                        low[node] = Math.Min(low[node], index[target]);
                    }

                    continue;
                }

                if (low[node] == index[node])
                {
                    var component = new List<SsaValueId>();
                    SsaValueId member;
                    do
                    {
                        member = stack.Pop();
                        onStack.Remove(member);
                        component.Add(member);
                    }
                    while (member != node);
                    components.Add(component);
                }

                if (work.Count > 0)
                {
                    var parent = work.Peek().Node;
                    low[parent] = Math.Min(low[parent], low[node]);
                }
            }
        }

        foreach (var component in components)
        {
            var members = component.ToHashSet();
            var outside = new HashSet<SsaValueId>();
            foreach (var member in component)
            {
                foreach (var operand in phis[member].Operands)
                {
                    var resolved = Resolve(replacements, operand);
                    if (!members.Contains(resolved))
                    {
                        outside.Add(resolved);
                    }
                }
            }

            if (outside.Count != 1 || killed.Contains(outside.First()))
            {
                continue;
            }

            var alias = outside.First();
            foreach (var member in component)
            {
                replacements[member] = alias;
                removed.Add(phis[member].Operation.SourceOperation);
            }
        }
    }

    private static SsaValueId Resolve(
        Dictionary<SsaValueId, SsaValueId> replacements,
        SsaValueId value)
    {
        var seen = new HashSet<SsaValueId>();
        while (replacements.TryGetValue(value, out var next) && seen.Add(value))
        {
            value = next;
        }

        return value;
    }

    private static HashSet<SsaValueId> KilledValues(SsaMethod method)
    {
        var killed = new HashSet<SsaValueId>();
        foreach (var operation in method.Blocks.Values.SelectMany(block => block.Operations))
        {
            foreach (var kill in operation.Kills)
            {
                killed.Add(kill);
            }
        }

        return killed;
    }
}
