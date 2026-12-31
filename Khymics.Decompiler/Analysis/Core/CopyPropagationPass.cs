using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Analysis;

public sealed class CopyPropagationPass : ISsaPass
{
    public SsaFacts Reads => SsaFacts.Expressions | SsaFacts.Uses | SsaFacts.Constants;

    public string Name => "copy-propagation";

    public bool Run(SsaPassContext context)
    {
        // 调用把 caller-saved 标成 Kill 而不是 Output。编译器用 fmov 把 HFA 后几个
        // lane 搬进 callee-saved；这里若把这次搬移消掉，后面读到的就是未绑定 live-in
        // v1，下一次同 ABI 返回会按寄存器名把分量抢走。Kill 没有赋值语句，不能当拷贝源。
        // v0 是 Output，s8 = copy(v0) 仍然传播。
        var abi = TargetAbiDescriptor.For(context.Method.Abi);
        var killed = KilledValues(context.Method);
        Dictionary<SsaValueId, SsaOperation>? producers = null;
        Dictionary<SsaValueId, List<SsaOperation>>? usesByValue = null;
        var replacements = new Dictionary<SsaValueId, SsaValueId>();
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
                && !IsCrossRegisterFileMove(context.Method, abi, operation)
                && !MovesLowBitsOfAWiderValue(context.Method, abi, operation, ref producers)
                && !ZeroExtends32BitInto64BitConsumer(context.Method, abi, operation, ref producers, ref usesByValue))
            {
                replacement = operation.Inputs[0];
            }

            if (replacement is { } value
                && value != operation.Outputs[0]
                && !killed.Contains(value))
            {
                replacements[operation.Outputs[0]] = value;
            }
        }

        CollectRedundantPhis(context.Method, killed, replacements);
        if (replacements.Count == 0)
        {
            return false;
        }

        context.ReplaceUses(replacements);
        context.RewriteOperations((_, operation) =>
            operation.Outputs is [var id] && replacements.ContainsKey(id)
                ? context.Retire(operation)
                : operation);
        return true;
    }

    private static bool IsCrossRegisterFileMove(SsaMethod method, TargetAbiDescriptor abi, SsaOperation operation)
    {
        if (!method.Values.TryGetValue(operation.Inputs[0], out var source)
            || !method.Values.TryGetValue(operation.Outputs[0], out var destination)
            || source.Constant is not null)
        {
            return false;
        }

        return (IsVectorOrFloatValue(abi, source) && IsGeneralPurposeValue(abi, destination))
            || (IsGeneralPurposeValue(abi, source) && IsVectorOrFloatValue(abi, destination));
    }

    private static bool IsVectorOrFloatValue(TargetAbiDescriptor abi, SsaValue value)
    {
        if (value.Shape.Domain is MachineValueDomain.Float or MachineValueDomain.SimdVector)
        {
            return true;
        }

        if (value.Shape.Domain is MachineValueDomain.Integer or MachineValueDomain.Address or MachineValueDomain.Flags)
        {
            return false;
        }

        return abi.IsVectorOrFloatRegister(value.Variable);
    }

    private static bool IsGeneralPurposeValue(TargetAbiDescriptor abi, SsaValue value)
    {
        if (value.Shape.Domain is MachineValueDomain.Integer or MachineValueDomain.Address)
        {
            return true;
        }

        if (value.Shape.Domain is MachineValueDomain.Float or MachineValueDomain.SimdVector or MachineValueDomain.Flags)
        {
            return false;
        }

        return abi.IsGeneralPurposeRegister(value.Variable);
    }

    /// <summary>
    /// 64 位架构上的 32 位隐式零扩展（ARM64 <c>mov w8, w21</c> / x86-64 <c>mov eax, edx</c>）：
    /// 写 32 位寄存器会将高 32 位清零。若其输出被 64 位消费者消费，则该搬运并非纯改名，必须保留。
    /// 32 位架构（ARM32/x86）不存在 32→64 隐式零扩展，直接返回 false。
    /// </summary>
    private static bool ZeroExtends32BitInto64BitConsumer(
        SsaMethod method,
        TargetAbiDescriptor abi,
        SsaOperation operation,
        ref Dictionary<SsaValueId, SsaOperation>? producers,
        ref Dictionary<SsaValueId, List<SsaOperation>>? usesByValue)
    {
        if (!abi.ImplicitZeroExtend32To64 || !Is32BitGpOutput(abi, method, operation))
        {
            return false;
        }

        if (method.Values.TryGetValue(operation.Inputs[0], out var source)
            && IsVectorOrFloatValue(abi, source))
        {
            return false;
        }

        usesByValue ??= BuildUsesByValue(method);
        var output = operation.Outputs[0];
        if (!usesByValue.TryGetValue(output, out var consumers))
        {
            return false;
        }

        var truncatesWiderSource = source is { Constant: null }
            && (source.Width > 32 || source.Version == 0)
            && !ProducedBy32BitRegisterWrite(abi, method, operation.Inputs[0], ref producers);
        var truncatesExplicit64BitProducer = source is { Constant: null, Version: > 0 }
            && ProducedBy64BitRegisterWrite(abi, method, operation.Inputs[0], ref producers);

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

                if (candidate.Opcode == MachineOpcode.Copy
                    && candidate.Inputs.Length == 1
                    && candidate.Outputs.Length == 1
                    && !IsCrossRegisterFileMove(method, abi, candidate)
                    && Is32BitGpOutput(abi, method, candidate)
                    && visited.Add(candidate.Outputs[0]))
                {
                    worklist.Enqueue(candidate.Outputs[0]);
                    continue;
                }

                if (truncatesWiderSource
                    && candidate.Opcode is MachineOpcode.Load or MachineOpcode.Store
                    && UsesAs64BitAddressOrIndex(candidate, current))
                {
                    return true;
                }

                if (truncatesWiderSource
                    && candidate.Opcode is MachineOpcode.Copy or MachineOpcode.BitCast
                    && Is64BitFloatMoveFromGpr(abi, method, candidate))
                {
                    return true;
                }

                if (truncatesWiderSource
                    && candidate.Opcode == MachineOpcode.FloatConvert
                    && Is64BitGprSourceOperand(abi, candidate, method, current))
                {
                    return true;
                }

                if (truncatesWiderSource
                    && candidate.Opcode is MachineOpcode.Opaque or MachineOpcode.Piece or MachineOpcode.Subpiece or MachineOpcode.ZeroExtend
                    && Is64BitConsumer(abi, candidate, method))
                {
                    return true;
                }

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
                        or MachineOpcode.RotateRight
                        or MachineOpcode.UnsignedDivide
                        or MachineOpcode.SignedDivide
                        or MachineOpcode.Compare
                        or MachineOpcode.Store
                        or MachineOpcode.Multiply
                        or MachineOpcode.MultiplySubtract
                        or MachineOpcode.Add
                        or MachineOpcode.Subtract
                        or MachineOpcode.ConditionalBranch
                        or MachineOpcode.IndirectBranch
                        or MachineOpcode.Select;
                if ((!isBitwise && !isWidthSensitive64)
                    || !Is64BitWidthConsumer(abi, method, candidate, current))
                {
                    continue;
                }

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

    private static bool Is64BitWidthConsumer(
        TargetAbiDescriptor abi,
        SsaMethod method,
        SsaOperation candidate,
        SsaValueId current)
    {
        var operandText = candidate.Attributes?.GetValueOrDefault("operand-text")?.TrimStart();
        if (!string.IsNullOrEmpty(operandText)
            && abi.TryGetOperandRegisterWidth(operandText) is { } textWidth)
        {
            return textWidth >= 64;
        }

        if (TryParsePositiveIntAttr(candidate.Attributes, out var bitWidth, "compare-width", "width", "widthBits"))
        {
            return bitWidth >= 64;
        }

        if (TryParsePositiveIntAttr(candidate.Attributes, out var byteSize, "size", "accessSize", "memory.size"))
        {
            return byteSize * 8 >= 64;
        }

        if (candidate.Outputs.Any(o => method.Values.TryGetValue(o, out var ov)
            && ((ov.Shape.Domain is MachineValueDomain.Integer or MachineValueDomain.Address && ov.ViewWidth >= 64)
                || (ov.Shape.Domain == MachineValueDomain.Unknown && IsGeneralPurposeValue(abi, ov) && ov.Width >= 64))))
        {
            return true;
        }

        if (candidate.Opcode == MachineOpcode.IndirectBranch)
        {
            return abi.PointerBits >= 64;
        }

        if (candidate.Opcode == MachineOpcode.Store)
        {
            return method.Values.TryGetValue(current, out var curVal)
                && curVal.Shape.Domain is MachineValueDomain.Integer or MachineValueDomain.Address
                && curVal.ViewWidth >= 64;
        }

        if (candidate.Opcode is MachineOpcode.Compare or MachineOpcode.ConditionalBranch)
        {
            return candidate.Inputs.Any(inp => method.Values.TryGetValue(inp, out var iv)
                && ((iv.Shape.Domain is MachineValueDomain.Integer or MachineValueDomain.Address && iv.ViewWidth >= 64)
                    || (iv.Shape.Domain == MachineValueDomain.Unknown
                        && iv.Constant is null
                        && IsGeneralPurposeValue(abi, iv)
                        && iv.Width >= 64)));
        }

        return false;
    }

    private static bool TryParsePositiveIntAttr(
        IReadOnlyDictionary<string, string>? attributes,
        out int value,
        params string[] keys)
    {
        if (attributes is not null)
        {
            foreach (var key in keys)
            {
                if (attributes.TryGetValue(key, out var raw)
                    && int.TryParse(raw, System.Globalization.NumberStyles.Integer, System.Globalization.CultureInfo.InvariantCulture, out value)
                    && value > 0)
                {
                    return true;
                }
            }
        }

        value = 0;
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
            if (operation.InputModifier.Kind is OperandShiftKind.Sxtw or OperandShiftKind.Uxtw)
            {
                return false;
            }

            var indexExtend = operation.Attributes.GetValueOrDefault("index-extend");
            if (string.Equals(indexExtend, "sxtw", StringComparison.OrdinalIgnoreCase)
                || string.Equals(indexExtend, "uxtw", StringComparison.OrdinalIgnoreCase))
            {
                return false;
            }

            var text = operation.Attributes.GetValueOrDefault("operand-text") ?? string.Empty;
            if (!text.Contains("sxtw", StringComparison.OrdinalIgnoreCase)
                && !text.Contains("uxtw", StringComparison.OrdinalIgnoreCase))
            {
                return true;
            }
        }

        return false;
    }

    private static bool Is64BitFloatMoveFromGpr(TargetAbiDescriptor abi, SsaMethod method, SsaOperation operation)
    {
        if (operation.Inputs.Length == 1
            && operation.Outputs.Length == 1
            && method.Values.TryGetValue(operation.Inputs[0], out var inVal)
            && method.Values.TryGetValue(operation.Outputs[0], out var outVal)
            && inVal.Shape.Domain == MachineValueDomain.Integer
            && inVal.ViewWidth >= 64
            && outVal.Shape.Domain is MachineValueDomain.Float or MachineValueDomain.SimdVector
            && outVal.ViewWidth >= 64)
        {
            return true;
        }

        if (operation.Attributes?.GetValueOrDefault("operand-text") is not { Length: > 0 } text)
        {
            return false;
        }

        var comma = text.IndexOf(',');
        if (comma < 0)
        {
            return false;
        }

        var dst = text[..comma].Trim();
        var src = text[(comma + 1)..].Trim();
        return abi.TryClassifyRegister(dst, out var dstInfo)
            && dstInfo.Domain is AbiRegisterDomain.Float or AbiRegisterDomain.SimdVector
            && dstInfo.WidthBits >= 64
            && abi.TryClassifyRegister(src, out var srcInfo)
            && srcInfo.Domain == AbiRegisterDomain.Integer
            && srcInfo.WidthBits >= 64;
    }

    private static bool Is64BitGprSourceOperand(TargetAbiDescriptor abi, SsaOperation operation, SsaMethod method, SsaValueId current)
    {
        if (operation.Attributes?.GetValueOrDefault("operand-text") is { Length: > 0 } text)
        {
            var comma = text.IndexOf(',');
            if (comma >= 0)
            {
                var src = text[(comma + 1)..].Trim();
                if (abi.TryClassifyRegister(src, out var srcInfo) && srcInfo.Domain == AbiRegisterDomain.Integer)
                {
                    return srcInfo.WidthBits >= 64;
                }
            }
        }

        return method.Values.TryGetValue(current, out var info) && info.Width >= 64;
    }

    private static bool Is64BitConsumer(TargetAbiDescriptor abi, SsaOperation operation, SsaMethod method)
    {
        if (operation.Attributes?.GetValueOrDefault("operand-text") is { Length: > 0 } text
            && abi.TryGetOperandRegisterWidth(text) is { } opWidth)
        {
            return opWidth >= 64;
        }

        return operation.Outputs.Any(o => method.Values.TryGetValue(o, out var info) && info.Width >= 64);
    }

    private static bool Is32BitGpOutput(TargetAbiDescriptor abi, SsaMethod method, SsaOperation operation)
    {
        if (operation.Outputs.Length != 1)
        {
            return false;
        }

        if (method.Values.TryGetValue(operation.Outputs[0], out var outputVal)
            && outputVal.Shape.Domain == MachineValueDomain.Integer)
        {
            return outputVal.ViewWidth == 32;
        }

        if (operation.Attributes?.GetValueOrDefault("operand-text") is { Length: > 0 } text)
        {
            var first = text.Split(',')[0].Trim();
            return abi.TryClassifyRegister(first, out var info)
                && info.Domain == AbiRegisterDomain.Integer
                && info.WidthBits == 32;
        }

        return false;
    }

    private static bool ProducedBy32BitRegisterWrite(
        TargetAbiDescriptor abi,
        SsaMethod method,
        SsaValueId value,
        ref Dictionary<SsaValueId, SsaOperation>? producers)
    {
        producers ??= BuildProducers(method);
        if (!producers.TryGetValue(value, out var producer))
        {
            return false;
        }

        if (method.Values.TryGetValue(value, out var val)
            && val.Shape.Domain == MachineValueDomain.Integer
            && producer.Opcode != MachineOpcode.Phi)
        {
            return val.ViewWidth == 32;
        }

        if (producer.Attributes?.GetValueOrDefault("operand-text") is { Length: > 0 } text)
        {
            var first = text.Split(',')[0].Trim();
            return abi.TryClassifyRegister(first, out var info)
                && info.Domain == AbiRegisterDomain.Integer
                && info.WidthBits == 32;
        }

        return false;
    }

    private static bool ProducedBy64BitRegisterWrite(
        TargetAbiDescriptor abi,
        SsaMethod method,
        SsaValueId value,
        ref Dictionary<SsaValueId, SsaOperation>? producers)
    {
        producers ??= BuildProducers(method);
        if (!producers.TryGetValue(value, out var producer))
        {
            return false;
        }

        if (method.Values.TryGetValue(value, out var val)
            && val.Shape.Domain == MachineValueDomain.Integer
            && producer.Opcode != MachineOpcode.Phi)
        {
            return val.ViewWidth >= 64;
        }

        if (producer.Attributes?.GetValueOrDefault("operand-text") is { Length: > 0 } text)
        {
            var first = text.Split(',')[0].Trim();
            return abi.TryClassifyRegister(first, out var info)
                && info.Domain == AbiRegisterDomain.Integer
                && info.WidthBits >= 64;
        }

        return false;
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
        TargetAbiDescriptor abi,
        SsaOperation operation,
        ref Dictionary<SsaValueId, SsaOperation>? producers) =>
        operation.Attributes?.GetValueOrDefault("float-immediate") is { } text
        && int.TryParse(text, out var moved)
        && method.Values.TryGetValue(operation.Inputs[0], out var source)
        && source.Constant is null
        && source.Width > moved
        || MovesLowLaneOfAVector(method, abi, operation, ref producers);

    /// <summary>
    /// 反方向同理：<c>fmov w8, s0</c> 只搬 v0 的低 32 位。v0 若是按 lane 算出来的向量（<c>add v0.2s</c>、<c>fcvtzs v0.2s</c>、
    /// 逐 lane 比较 / 位选择、lane 插入），w8 是它的第 0 条 lane；当成别名并掉的话，后面的 <c>add w9, w25, w8</c> 读到的是整颗向量。
    /// 标量浮点运算、调用返回这类只有低位有意义的值仍按别名传播。
    /// </summary>
    private static bool MovesLowLaneOfAVector(
        SsaMethod method,
        TargetAbiDescriptor abi,
        SsaOperation operation,
        ref Dictionary<SsaValueId, SsaOperation>? producers)
    {
        if (!method.Values.TryGetValue(operation.Inputs[0], out var source)
            || source.Constant is not null
            || !IsVectorOrFloatValue(abi, source)
            || !method.Values.TryGetValue(operation.Outputs[0], out var target)
            || target.Width <= 0
            || source.Width <= target.Width)
        {
            return false;
        }

        if (source.Shape.Domain == MachineValueDomain.SimdVector && source.Shape.ElementCount > 1)
        {
            return true;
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
        Dictionary<SsaValueId, SsaValueId> replacements)
    {
        var phis = new Dictionary<SsaValueId, SsaValueId[]>();
        foreach (var operation in method.Blocks.Values.SelectMany(block => block.Operations))
        {
            if (operation.Opcode == MachineOpcode.Phi
                && operation.Outputs.Length == 1
                && operation.PhiInputs.Length != 0
                && operation.MemoryOutput is null)
            {
                phis[operation.Outputs[0]] =
                    [.. operation.PhiInputs.Select(input => Resolve(replacements, input.Value)).Distinct()];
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
                var operands = phis[node];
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
                foreach (var operand in phis[member])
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
