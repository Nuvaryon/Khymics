using System.Collections.Immutable;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Analysis;

/// <summary>
/// 按寄存器下标访问的帧访存（<c>str x8, [x9, x19, lsl #3]</c>，基址是已知栈地址、下标在机器层不是常量）：
/// 访问落在 <c>Object + (下标 &lt;&lt; Shift)</c> 起的 <see cref="Size"/> 字节。
/// </summary>
public sealed record IndexedStackAccess(
    OperationId Operation,
    long Object,
    int IndexInputIndex,
    int Shift,
    bool SignExtendedWord,
    bool ZeroExtendedWord,
    int Size);

/// <summary>
/// 按下标访问的帧对象各自盖住哪段。<see cref="Conservative"/> 里的从对象起点算到下一处逃逸（与交给被调方的地址一样，
/// 见 <c>BuildEscapeRanges</c>）；其余只盖 <see cref="Proven"/> 给出的区间——没给就是空，那是乐观假设，
/// 要在建好的 SSA 上用常量下标验证（<see cref="StackSlotAnalyzer.CheckIndexedExtents"/>）。
/// </summary>
public sealed record IndexedStackExtents(
    ImmutableDictionary<long, ImmutableArray<(long Start, long End)>> Proven,
    ImmutableHashSet<long> Conservative)
{
    public static IndexedStackExtents Optimistic { get; } = new(
        ImmutableDictionary<long, ImmutableArray<(long Start, long End)>>.Empty,
        []);
}

public static partial class StackSlotAnalyzer
{
    /// <summary>下标合法范围的上限（元素个数）：再大的常量下标当作没算出来，按保守区间处理。</summary>
    private const long IndexedStackIndexLimit = 1 << 20;

    private static IndexedStackAccess? DescribeIndexedAccess(MachineMethod method, MachineOperation operation, long indexedObject)
    {
        if (!TryInt(operation, out var indexInput, "indexInput")
            || indexInput < 0
            || indexInput >= operation.Inputs.Length)
        {
            return null;
        }

        var shift = TryInt(operation, out var configured, "index-shift") ? configured : 0;
        var addressIndex = TryInt(operation, out var configuredAddress, "addressInput", "address.input") ? configuredAddress : 0;
        var size = AccessSize(method, operation, addressIndex);
        if (shift is < 0 or > 4 || size <= 0)
        {
            return null;
        }

        var text = operation.Attributes.GetValueOrDefault("operand-text", string.Empty);
        return new IndexedStackAccess(
            operation.Id,
            indexedObject,
            indexInput,
            shift,
            text.Contains("sxtw", StringComparison.OrdinalIgnoreCase),
            text.Contains("uxtw", StringComparison.OrdinalIgnoreCase),
            size);
    }

    /// <summary>
    /// 验证按下标访问的乐观假设：在按假设建好、跑完常量传播（含 <see cref="OptimisticPhiConstantPass"/>）的 SSA 上看每次下标的值，
    /// 每次都是常量、落点 <c>[Object + (k &lt;&lt; Shift), +Size)</c> 又都碰不到已提升的槽，假设就成立：
    /// 对执行步数归纳，每一步提升的槽里的值都与内存一致，下标就是算出的那个常量，访问也就真的碰不到它们。
    /// 不成立时给出改进的假设：算得出常量的对象只盖它的这些落点，算不出的退回保守区间。
    /// IL2CPP 的 <c>ExceptionSupportStack&lt;T, N&gt;</c>（<c>T m_Storage[N]; int m_count;</c>）就是这样：<c>m_Storage[m_count]</c> 按下标写，
    /// 紧跟的 <c>m_count</c> 在每处都是常量（嵌套深度），下标常量化后两者不重叠，<c>m_count</c> 照常提升
    /// （Spine SkeletonJson.ReadSkeletonData 的 <c>catch (Exception e) { throw new Exception(…, e); }</c>）。
    /// </summary>
    /// <param name="forwardedSlots">读回全换成值、写也删掉的栈格（<see cref="StackReloadForwarding"/>）：和提升的格一样不再是内存，下标落点碰到它们就不成立。</param>
    public static (bool Holds, IndexedStackExtents? Refined) CheckIndexedExtents(
        StackSlotAnalysisResult stack,
        SsaMethod method,
        IReadOnlyDictionary<SsaValueId, ulong> constants,
        IReadOnlyCollection<StackSlot>? forwardedSlots = null)
    {
        ArgumentNullException.ThrowIfNull(stack);
        ArgumentNullException.ThrowIfNull(method);
        ArgumentNullException.ThrowIfNull(constants);
        if (stack.IndexedExtents is not { } assumed || stack.AssumedIndexedAccesses.IsEmpty)
        {
            return (true, null);
        }

        var operations = method.Blocks.Values
            .SelectMany(block => block.Operations)
            .Where(operation => operation.Opcode is MachineOpcode.Load or MachineOpcode.Store)
            .GroupBy(operation => operation.SourceOperation)
            .ToDictionary(group => group.Key, group => group.ToArray());
        var failed = new HashSet<long>();
        var indices = new List<(IndexedStackAccess Access, SsaValueId Index)>();
        foreach (var access in stack.AssumedIndexedAccesses)
        {
            // 读出的值没人用、整条已删：它读哪儿都与结果无关。
            if (!operations.TryGetValue(access.Operation, out var found))
            {
                continue;
            }

            foreach (var operation in found)
            {
                if (operation.Attributes?.GetValueOrDefault("indexInput") != access.IndexInputIndex.ToString(System.Globalization.CultureInfo.InvariantCulture)
                    || access.IndexInputIndex >= operation.Inputs.Length)
                {
                    failed.Add(access.Object);
                    continue;
                }

                indices.Add((access, operation.Inputs[access.IndexInputIndex]));
            }
        }

        var touched = new Dictionary<long, HashSet<(long Start, long End)>>();
        var sets = new IndexValueSets(method, constants, stack);
        foreach (var (access, index) in indices)
        {
            if (failed.Contains(access.Object))
            {
                continue;
            }

            var elements = sets.Of(index)?.Select(raw => IndexValue(raw, access)).ToArray();
            if (elements is null || elements.Length == 0 || elements.Any(element => element is null))
            {
                if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_STACKSLOT") == "2")
                {
                    var producer = method.Blocks.Values.SelectMany(block => block.Operations).FirstOrDefault(operation => operation.Outputs.Contains(index));
                    Console.Error.WriteLine(
                        $"[ssx] {method.Method}\t下标不是常量：访存 {access.Operation} 对象 {access.Object} 下标 {index}"
                        + (sets.Of(index) is { } raw ? $" 值集={{{string.Join(",", raw.Select(bits => $"0x{bits:X}"))}}}" : " 值集=无")
                        + (constants.TryGetValue(index, out var bits) ? $"=0x{bits:X}" : string.Empty)
                        + $"\t定义 {producer?.Opcode.ToString() ?? "无"}({string.Join(",", producer?.Inputs.Select(input => input.ToString()) ?? [])}"
                        + $"{(producer?.Opcode == MachineOpcode.Phi ? string.Join(",", producer.PhiInputs.Select(input => $"{input.Predecessor.Id}:{input.Value}{(constants.TryGetValue(input.Value, out var c) ? $"=0x{c:X}" : Describe(method, input.Value, constants, 3))}")) : string.Empty)})");
                }

                failed.Add(access.Object);
                continue;
            }

            if (!touched.TryGetValue(access.Object, out var ranges))
            {
                touched[access.Object] = ranges = [];
            }

            foreach (var element in elements)
            {
                var start = access.Object + (element!.Value << access.Shift);
                ranges.Add((start, start + access.Size));
            }
        }

        var promoted = forwardedSlots is { Count: > 0 } ? stack.PromotableSlots.Union(forwardedSlots) : stack.PromotableSlots;
        var overlaps = touched
            .Where(pair => !failed.Contains(pair.Key))
            .Any(pair => pair.Value.Any(range => promoted.Any(slot => slot.Offset < range.End && range.Start < slot.End)));
        if (failed.Count == 0 && !overlaps)
        {
            return (true, null);
        }

        var proven = assumed.Proven.ToBuilder();
        foreach (var (owner, ranges) in touched)
        {
            if (!failed.Contains(owner))
            {
                proven[owner] = [.. proven.GetValueOrDefault(owner, []).Concat(ranges).Distinct().OrderBy(range => range.Start)];
            }
        }

        foreach (var owner in failed)
        {
            proven.Remove(owner);
        }

        return (false, new IndexedStackExtents(proven.ToImmutable(), assumed.Conservative.Union(failed)));
    }

    /// <summary>
    /// 下标可能取的有限个常量（SCCP 的常量是单元素集合）：φ 取各路的并（从空集起迭代到不动点，即每条路——可达与否——上可能的全部取值），
    /// 搬运 / 加宽 / 截断逐个映射，加减逐对算（修饰按 RegisterOperandModifier）。集合超过 <see cref="MaximumIndexValues"/> 个、
    /// 或碰到别的定义（读内存、调用、入口活入）就算不出（null）。嵌套的 ExceptionSupportStack 的计数在不同处是 0 或 1（外层 catch 包着内层 catch），
    /// 单个常量认不出来，落点都在存储区里也就验证得了。
    /// </summary>
    private sealed class IndexValueSets(SsaMethod method, IReadOnlyDictionary<SsaValueId, ulong> constants, StackSlotAnalysisResult stack)
    {
        private readonly Dictionary<SsaValueId, SsaOperation> _definitions = method.Blocks.Values
            .SelectMany(block => block.Operations)
            .SelectMany(operation => operation.Outputs.Select(output => (output, operation)))
            .GroupBy(pair => pair.output)
            .ToDictionary(group => group.Key, group => group.First().operation);

        private readonly Dictionary<SsaValueId, HashSet<ulong>?> _solved = [];

        public IReadOnlyCollection<ulong>? Of(SsaValueId root)
        {
            if (_solved.TryGetValue(root, out var known))
            {
                return known;
            }

            // 往回的依赖切片；不可求的定义直接定为 null。
            var slice = new List<SsaValueId>();
            var inSlice = new HashSet<SsaValueId>();
            var pending = new Stack<SsaValueId>();
            pending.Push(root);
            while (pending.Count != 0)
            {
                var value = pending.Pop();
                if (!inSlice.Add(value))
                {
                    continue;
                }

                slice.Add(value);
                if (constants.ContainsKey(value) || !_definitions.TryGetValue(value, out var definition))
                {
                    continue;
                }

                foreach (var input in Traced(value, definition))
                {
                    pending.Push(input);
                }
            }

            var state = slice.ToDictionary(value => value, value => constants.TryGetValue(value, out var constant)
                ? new HashSet<ulong> { constant }
                : _definitions.TryGetValue(value, out var definition) && Evaluable(value, definition) ? new HashSet<ulong>() : null);
            for (var changed = true; changed;)
            {
                changed = false;
                foreach (var value in slice)
                {
                    if (state[value] is not { } current || constants.ContainsKey(value))
                    {
                        continue;
                    }

                    var next = Evaluate(value, _definitions[value], state);
                    if (next is null || next.Count > MaximumIndexValues)
                    {
                        if (next is not null && Environment.GetEnvironmentVariable("IL2CPP_TRACE_STACKSLOT") == "2")
                        {
                            Console.Error.WriteLine($"[ssx-cut] {method.Method}\t{value} 值太多：{string.Join(",", next.Take(12).Select(bits => $"0x{bits:X}"))}\t{Describe(method, value, constants, 3)}");
                        }

                        state[value] = null;
                        changed = true;
                    }
                    else if (!next.IsSubsetOf(current))
                    {
                        current.UnionWith(next);
                        if (current.Count > MaximumIndexValues)
                        {
                            state[value] = null;
                        }

                        changed = true;
                    }
                }
            }

            foreach (var (value, set) in state)
            {
                _solved.TryAdd(value, set);
            }

            // IL2CPP_TRACE_STACKSLOT=2：切片里求不出的那几个值（没有前驱是求不出的那种，即断点）。
            if (state[root] is null && Environment.GetEnvironmentVariable("IL2CPP_TRACE_STACKSLOT") == "2")
            {
                foreach (var value in slice.Where(value => state[value] is null
                    && (!_definitions.TryGetValue(value, out var definition) || !Traced(value, definition).Any(input => state.TryGetValue(input, out var inner) && inner is null))))
                {
                    var definition = _definitions.GetValueOrDefault(value);
                    Console.Error.WriteLine(
                        $"[ssx-cut] {method.Method}\t{value}\t{definition?.Opcode.ToString() ?? "无定义"}/{definition?.Attributes?.GetValueOrDefault("mnemonic")}"
                        + $"\t{(definition is null ? string.Empty : string.Join(",", definition.Inputs))}");
                }
            }

            return state[root];
        }

        private IEnumerable<SsaValueId> Traced(SsaValueId value, SsaOperation operation) =>
            operation.Opcode == MachineOpcode.Phi
                ? operation.PhiInputs.Select(input => input.Value)
                : operation.Opcode == MachineOpcode.Load
                    ? Reload(value, operation)?.Writers ?? []
                    : Evaluable(value, operation) ? operation.Inputs : [];

        private bool Evaluable(SsaValueId value, SsaOperation operation) =>
            operation.Opcode is MachineOpcode.Phi
            || operation.Opcode == MachineOpcode.Load && Reload(value, operation) is not null
            || operation.Outputs.Length == 1
                && operation.MemoryOutput is null
                && operation.Opcode is MachineOpcode.Copy or MachineOpcode.BitCast or MachineOpcode.ZeroExtend or MachineOpcode.SignExtend
                    or MachineOpcode.Truncate or MachineOpcode.Add or MachineOpcode.Subtract
                && operation.Attributes?.GetValueOrDefault("vector-splat") != "true";

        private readonly StackReloadAnalysis _reloadAnalysis = new(method, stack);

        private StackReload? Reload(SsaValueId value, SsaOperation load) => _reloadAnalysis.Reload(value, load);

        private HashSet<ulong>? Evaluate(SsaValueId defined, SsaOperation operation, IReadOnlyDictionary<SsaValueId, HashSet<ulong>?> state)
        {
            if (operation.Opcode == MachineOpcode.Load)
            {
                if (Reload(defined, operation) is not { } reload)
                {
                    return null;
                }

                var width = method.Values.TryGetValue(defined, out var output) ? output.Width : 64;
                var loaded = new HashSet<ulong>();
                foreach (var writer in reload.Writers)
                {
                    if (!state.TryGetValue(writer, out var written) || written is null)
                    {
                        return null;
                    }

                    foreach (var bits in written)
                    {
                        var bytes = reload.Size * 8;
                        var stored = bytes < 64 ? bits & ((1UL << bytes) - 1) : bits;
                        if (reload.Signed && bytes < 64 && (stored >> (bytes - 1) & 1) != 0)
                        {
                            stored |= ~0UL << bytes;
                        }

                        loaded.Add(width is > 0 and < 64 ? stored & ((1UL << width) - 1) : stored);
                    }
                }

                return loaded;
            }

            if (operation.Opcode == MachineOpcode.Phi)
            {
                var union = new HashSet<ulong>();
                foreach (var input in operation.PhiInputs)
                {
                    if (!state.TryGetValue(input.Value, out var set) || set is null)
                    {
                        return null;
                    }

                    union.UnionWith(set);
                }

                return union;
            }

            var inputs = new List<HashSet<ulong>>();
            foreach (var input in operation.Inputs)
            {
                if (!state.TryGetValue(input, out var set) || set is null)
                {
                    return null;
                }

                inputs.Add(set);
            }

            if (inputs.Any(set => set.Count == 0))
            {
                return [];
            }

            var result = new HashSet<ulong>();
            if (inputs.Count == 1)
            {
                foreach (var value in inputs[0])
                {
                    if (!TryEvaluateIndex(operation, [value], out var evaluated))
                    {
                        return null;
                    }

                    result.Add(evaluated);
                }

                return result;
            }

            if (inputs.Count != 2 || inputs[0].Count * inputs[1].Count > MaximumIndexValues * MaximumIndexValues)
            {
                return null;
            }

            foreach (var left in inputs[0])
            {
                foreach (var right in inputs[1])
                {
                    if (!TryEvaluateIndex(operation, [left, right], out var evaluated))
                    {
                        return null;
                    }

                    result.Add(evaluated);
                }
            }

            return result;
        }

        /// <summary>搬运 / 加宽 / 截断 / 加减的一次求值，结果按输出宽度截断；加减的第二源带移位 / 扩展修饰时按修饰算，说不清的修饰与取反不算。</summary>
        private bool TryEvaluateIndex(SsaOperation operation, IReadOnlyList<ulong> inputs, out ulong value)
        {
            value = 0;
            var width = method.Values.TryGetValue(operation.Outputs[0], out var output) ? output.Width : 64;
            ulong Mask(ulong bits, int bitWidth) => bitWidth is > 0 and < 64 ? bits & ((1UL << bitWidth) - 1) : bits;
            switch (operation.Opcode)
            {
                case MachineOpcode.Copy or MachineOpcode.BitCast or MachineOpcode.Truncate when inputs.Count == 1:
                    value = Mask(inputs[0], width);
                    return true;
                case MachineOpcode.ZeroExtend when inputs.Count == 1:
                    var zeroSrcBits = (operation.Attributes?.GetValueOrDefault("mnemonic") ?? string.Empty).ToLowerInvariant() switch
                    {
                        "uxtb" => 8,
                        "uxth" => 16,
                        "uxtw" => 32,
                        _ => method.Values.TryGetValue(operation.Inputs[0], out var zeroInput) ? zeroInput.Width : width
                    };
                    value = Mask(Mask(inputs[0], zeroSrcBits), width);
                    return true;
                case MachineOpcode.SignExtend when inputs.Count == 1:
                    var signSrcBits = (operation.Attributes?.GetValueOrDefault("mnemonic") ?? string.Empty).ToLowerInvariant() switch
                    {
                        "sxtb" => 8,
                        "sxth" => 16,
                        "sxtw" => 32,
                        _ => method.Values.TryGetValue(operation.Inputs[0], out var signInput) ? signInput.Width : width
                    };
                    var bits = Mask(inputs[0], signSrcBits);
                    if (signSrcBits is > 0 and < 64 && (bits >> (signSrcBits - 1) & 1) != 0)
                    {
                        bits |= ~0UL << signSrcBits;
                    }

                    value = Mask(bits, width);
                    return true;
                case MachineOpcode.MultiplySubtract:
                    return false;
                case MachineOpcode.Add or MachineOpcode.Subtract when inputs.Count == 2:
                    var opMnemonic = operation.Attributes?.GetValueOrDefault("mnemonic") ?? string.Empty;
                    if (operation.Attributes?.GetValueOrDefault("invert-rhs") == "true"
                        || opMnemonic.Equals("mneg", StringComparison.OrdinalIgnoreCase)
                        || opMnemonic.Equals("smnegl", StringComparison.OrdinalIgnoreCase)
                        || opMnemonic.Equals("umnegl", StringComparison.OrdinalIgnoreCase)
                        || opMnemonic.Equals("msub", StringComparison.OrdinalIgnoreCase)
                        || opMnemonic.Equals("smsubl", StringComparison.OrdinalIgnoreCase)
                        || opMnemonic.Equals("umsubl", StringComparison.OrdinalIgnoreCase))
                    {
                        return false;
                    }

                    var second = inputs[1];
                    if (RegisterOperandModifier.Has(operation))
                    {
                        if (!RegisterOperandModifier.TryParse(operation, out var modifier))
                        {
                            return false;
                        }

                        second = RegisterOperandModifier.Apply(second, modifier, width);
                    }

                    value = Mask(operation.Opcode == MachineOpcode.Add ? unchecked(inputs[0] + second) : unchecked(inputs[0] - second), width);
                    return true;
                default:
                    return false;
            }
        }
    }

    private const int MaximumIndexValues = 8;

    /// <summary>诊断：值的定义链（几层），常量带值。</summary>
    private static string Describe(SsaMethod method, SsaValueId value, IReadOnlyDictionary<SsaValueId, ulong> constants, int depth)
    {
        if (constants.TryGetValue(value, out var bits))
        {
            return $"=0x{bits:X}";
        }

        var producer = method.Blocks.Values.SelectMany(block => block.Operations).FirstOrDefault(operation => operation.Outputs.Contains(value));
        if (producer is null)
        {
            return $"[{(method.Values.TryGetValue(value, out var info) ? info.Variable : "?")} 无定义]";
        }

        if (depth <= 0)
        {
            return $"[{producer.Opcode}]";
        }

        var inputs = producer.Opcode == MachineOpcode.Phi
            ? producer.PhiInputs.Select(input => $"{input.Predecessor.Id}:{input.Value}{Describe(method, input.Value, constants, depth - 1)}")
            : producer.Inputs.Select(input => $"{input}{Describe(method, input, constants, depth - 1)}");
        return $"[{producer.Opcode}/{producer.Attributes?.GetValueOrDefault("mnemonic")} {(method.Values.TryGetValue(value, out var named) ? named.Variable : "?")}({string.Join(",", inputs)})]";
    }

    /// <summary>按寻址模式的扩展把下标寄存器的位串解成元素号；负数或大得离谱的当作没算出来。</summary>
    private static long? IndexValue(ulong raw, IndexedStackAccess access)
    {
        var element = access.SignExtendedWord
            ? (long)(int)(uint)raw
            : access.ZeroExtendedWord
                ? (long)(uint)raw
                : unchecked((long)raw);
        // 负下标也照算：它碰到的是基址下方那几格，安不安全与别的落点一样由「碰到的范围不盖已提升的格」判。路径不敏感的值集
        // 常带一个不可行的 -1（IL2CPP ExceptionSupportStack 的 `m_Storage[m_count - 1]` 在 m_count = 0 那条路上），以前因此整组退回保守，
        // 保守区间一直伸到下一个对象，紧跟的 m_count 跟着不提升，异常簿记留成帧上的读写（HttpWebRequest.RunWithTimeoutWorker）。
        return element is > -IndexedStackIndexLimit and < IndexedStackIndexLimit ? element : null;
    }
}
