using System.Collections.Immutable;
using System.Globalization;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Analysis;

public static partial class StackSlotAnalyzer
{
    /// <summary>
    /// 推断结果：可用地址、被合流判为歧义的地址、曾经推断出过地址的值、块级 sp 出口（诊断用），
    /// 经寄存器跨块合流后跟不住的栈偏移（按逃逸算），以及寄存器合流不自洽（整方法不提升）。
    /// </summary>
    private sealed record StackAddressInference(
        Dictionary<ValueId, StackAddress> Addresses,
        HashSet<ValueId> Ambiguous,
        HashSet<ValueId> EverKnown,
        Dictionary<BlockId, StackAddress?> BlockOut,
        HashSet<long> MergedOffsets,
        bool Unresolved);

    private static StackAddressInference InferStackAddresses(MachineMethod method, Func<ulong, string, bool>? calleeReads = null)
    {
        var abi = TargetAbiDescriptor.For(method.Abi);
        var registers = BuildBlockRegisters(method, abi);
        var result = new Dictionary<ValueId, StackAddress>();
        var everKnown = new HashSet<ValueId>();
        SeedEntryStackPointer(method, abi, result, everKnown);

        var operations = method.Blocks.Values.SelectMany(block => block.Operations).ToArray();
        var constants = CollectKnownConstants(method);
        var ambiguous = new HashSet<ValueId>();
        var blockOut = new Dictionary<BlockId, StackAddress?>();
        var blockExceptionOut = new Dictionary<BlockId, StackAddress?>();
        var ordinaryPreds = BuildOrdinaryPredecessors(method);
        var limit = operations.Length + 2 * method.Blocks.Count + 8;
        var assignedLiveIns = new HashSet<ValueId>();
        var changed = true;
        for (var iteration = 0; changed && iteration <= limit; ++iteration)
        {
            changed = false;
            changed |= InferOperationAddresses(method, abi, operations, result, everKnown, constants);
            changed |= PropagateStackPointerAcrossBlocks(
                method,
                abi,
                result,
                blockOut,
                blockExceptionOut,
                ordinaryPreds,
                everKnown,
                ambiguous);
            var entries = RegisterAddressesAtEntry(method, registers, ordinaryPreds, result);
            foreach (var (block, flow) in registers)
            {
                foreach (var (register, liveIn) in flow.LiveIns)
                {
                    if (entries.TryGetValue((block, register), out var entry)
                        && entry.Exact is { } address
                        && result.TryAdd(liveIn, address))
                    {
                        assignedLiveIns.Add(liveIn);
                        everKnown.Add(liveIn);
                        changed = true;
                    }
                }
            }
        }

        foreach (var id in ambiguous)
        {
            result.Remove(id);
        }

        // 收敛后按最终地址再合流一次：没给地址的 live-in，它可能指向的那些栈偏移经这个跟不住的值被访问，全按逃逸算。
        // 地址只增不改，给过地址的 live-in 应当仍被所有前驱一致地给出；不然从它派生的值都不可信，整方法不提升。
        var final = RegisterAddressesAtEntry(method, registers, ordinaryPreds, result);
        var unresolved = false;
        var merged = new HashSet<long>();
        foreach (var (block, flow) in registers)
        {
            foreach (var (register, liveIn) in flow.LiveIns)
            {
                if (!final.TryGetValue((block, register), out var entry))
                {
                    continue;
                }

                if (assignedLiveIns.Contains(liveIn))
                {
                    unresolved |= entry.Exact != result[liveIn];
                }
                else if (!result.ContainsKey(liveIn)
                    && !OnlyIgnoredCallInputs(method, abi, method.Blocks[block], liveIn, calleeReads))
                {
                    merged.UnionWith(entry.Candidates.Select(candidate => candidate.Offset));
                    if (entry.Candidates.Count != 0 && Environment.GetEnvironmentVariable("IL2CPP_TRACE_STACKSLOT") == "3")
                    {
                        var uses = method.Blocks[block].Operations
                            .Where(operation => operation.Inputs.Contains(liveIn))
                            .Select(operation => $"{operation.Id}:{operation.Opcode}/{operation.Attributes.GetValueOrDefault("mnemonic")}@{Array.IndexOf(operation.Inputs.ToArray(), liveIn)}");
                        Console.Error.WriteLine(
                            $"[ssm] {method.Method}\tblock={block.Id}\t{register}\tcandidates=[{string.Join(",", entry.Candidates.Select(candidate => candidate.Offset))}]\tuses=[{string.Join(" ", uses)}]");
                    }
                }
            }
        }

        return new StackAddressInference(result, ambiguous, everKnown, blockOut, merged, unresolved);
    }

    /// <summary>块内寄存器流：寄存器在块里写之前被读到的 live-in 值、块尾最后一次写出的值、块里写过它的全部值（异常边用）。</summary>
    private sealed record BlockRegisters(
        Dictionary<string, ValueId> LiveIns,
        Dictionary<string, ValueId> LastWrites,
        Dictionary<string, List<ValueId>> Writes);

    /// <summary>提升按块读寄存器（<c>BeginBlock</c> 清空寄存器表），同一块里一个寄存器至多一个 live-in 值。sp 另有一套块级传播，不在这里。</summary>
    private static Dictionary<BlockId, BlockRegisters> BuildBlockRegisters(MachineMethod method, TargetAbiDescriptor abi)
    {
        var result = new Dictionary<BlockId, BlockRegisters>();
        foreach (var block in method.Blocks.Values)
        {
            var flow = new BlockRegisters([], [], []);
            foreach (var operation in block.Operations)
            {
                foreach (var input in operation.Inputs)
                {
                    if (method.Values.TryGetValue(input, out var value)
                        && value.Kind == MachineValueKind.RegisterInput
                        && value.Register is { Length: > 0 } register
                        && !IsStackPointer(abi, register))
                    {
                        flow.LiveIns.TryAdd(register, input);
                    }
                }

                foreach (var output in operation.Outputs)
                {
                    if (method.Values.TryGetValue(output, out var value)
                        && value.Register is { Length: > 0 } register
                        && !IsStackPointer(abi, register))
                    {
                        flow.LastWrites[register] = output;
                        if (!flow.Writes.TryGetValue(register, out var writes))
                        {
                            flow.Writes[register] = writes = [];
                        }

                        writes.Add(output);
                    }
                }
            }

            result[block.Id] = flow;
        }

        return result;
    }

    /// <summary>块边界上一个寄存器里的栈地址：恰好是 <see cref="Exact"/>，或可能是 <see cref="Candidates"/> 中任一个（也可能不是栈地址）。</summary>
    private sealed class RegisterAddress(StackAddress? exact, ImmutableHashSet<StackAddress> candidates)
        : IEquatable<RegisterAddress>
    {
        public static readonly RegisterAddress None = new(null, []);

        public StackAddress? Exact { get; } = exact;

        public ImmutableHashSet<StackAddress> Candidates { get; } = candidates;

        public static RegisterAddress Of(StackAddress address) => new(address, [address]);

        public RegisterAddress Join(RegisterAddress other) =>
            Exact is { } left && other.Exact == left
                ? this
                : new RegisterAddress(null, Candidates.Union(other.Candidates));

        public bool Equals(RegisterAddress? other) =>
            other is not null && Exact == other.Exact && Candidates.SetEquals(other.Candidates);

        public override bool Equals(object? obj) => Equals(obj as RegisterAddress);

        public override int GetHashCode() => HashCode.Combine(Exact, Candidates.Count);
    }

    /// <summary>
    /// 非 sp 寄存器里的栈地址跨块（<c>add x19, sp, #0x40</c> 提到循环外；两条路上各算一个 <c>add x9, sp, #c</c>、在汇合块里经它读）。
    /// 后继块读到的是一个新的 live-in，本来没有地址：经它的读写落不到槽上，传给调用也不算逃逸，槽照样被提升，
    /// 写进去的值成了没人读的死值。这里按普通前驱的块尾值合流：都给出同一个地址时 live-in 就是它；
    /// 不一致（或有一条路上不是栈地址）时它可能指向其中任一个。异常边上块里任一处的值都可能是抛出时的值。
    /// 只跟踪确实装过栈地址的寄存器；入口块的寄存器是调用方的值，不是本帧的地址。
    /// </summary>
    private static Dictionary<(BlockId Block, string Register), RegisterAddress> RegisterAddressesAtEntry(
        MachineMethod method,
        Dictionary<BlockId, BlockRegisters> registers,
        Dictionary<BlockId, List<(BlockId Source, ControlFlowEdgeKind Kind)>> ordinaryPreds,
        IReadOnlyDictionary<ValueId, StackAddress> addresses)
    {
        var tracked = registers.Values
            .SelectMany(flow => flow.Writes.Where(pair => pair.Value.Any(addresses.ContainsKey)).Select(pair => pair.Key)
                .Concat(flow.LiveIns.Where(pair => addresses.ContainsKey(pair.Value)).Select(pair => pair.Key)))
            .ToHashSet(StringComparer.Ordinal);
        var entries = new Dictionary<(BlockId Block, string Register), RegisterAddress>();
        if (tracked.Count == 0)
        {
            return entries;
        }

        RegisterAddress ValueOf(ValueId value) =>
            addresses.TryGetValue(value, out var address) ? RegisterAddress.Of(address) : RegisterAddress.None;

        RegisterAddress? Outgoing(BlockId source, string register, ControlFlowEdgeKind kind)
        {
            var flow = registers[source];
            var incoming = entries.GetValueOrDefault((source, register));
            if (kind == ControlFlowEdgeKind.Exception)
            {
                if (flow.Writes.TryGetValue(register, out var writes))
                {
                    foreach (var write in writes)
                    {
                        incoming = incoming is null ? ValueOf(write) : incoming.Join(ValueOf(write));
                    }
                }

                return incoming;
            }

            return flow.LastWrites.TryGetValue(register, out var last) ? ValueOf(last) : incoming;
        }

        var blocks = method.Blocks.Keys.OrderBy(id => id.Id).ToArray();
        var changed = true;
        var maxRounds = Math.Max(64, blocks.Length * 4);
        var rounds = 0;
        while (changed && ++rounds <= maxRounds)
        {
            DecompilerCancellation.ThrowIfCancellationRequested();
            changed = false;
            foreach (var block in blocks)
            {
                foreach (var register in tracked)
                {
                    var joined = block == method.EntryBlock ? RegisterAddress.None : null;
                    if (ordinaryPreds.TryGetValue(block, out var preds))
                    {
                        foreach (var (source, kind) in preds)
                        {
                            if (registers.ContainsKey(source) && Outgoing(source, register, kind) is { } outgoing)
                            {
                                joined = joined is null ? outgoing : joined.Join(outgoing);
                            }
                        }
                    }

                    if (joined is not null
                        && (!entries.TryGetValue((block, register), out var previous) || !previous.Equals(joined)))
                    {
                        entries[(block, register)] = joined;
                        changed = true;
                    }
                }
            }
        }

        return entries;
    }

    private static Dictionary<BlockId, List<(BlockId Source, ControlFlowEdgeKind Kind)>> BuildOrdinaryPredecessors(
        MachineMethod method)
    {
        var result = new Dictionary<BlockId, List<(BlockId Source, ControlFlowEdgeKind Kind)>>();
        foreach (var block in method.Blocks.Values)
        {
            foreach (var edge in block.Successors)
            {
                if (!IsOrdinarySuccessor(edge)
                    || edge.Target is not { } target
                    || !method.Blocks.ContainsKey(target))
                {
                    continue;
                }

                if (!result.TryGetValue(target, out var list))
                {
                    result[target] = list = [];
                }

                list.Add((block.Id, edge.Kind));
            }
        }

        return result;
    }

    private static void SeedEntryStackPointer(
        MachineMethod method,
        TargetAbiDescriptor abi,
        Dictionary<ValueId, StackAddress> addresses,
        HashSet<ValueId> everKnown)
    {
        if (!method.Blocks.TryGetValue(method.EntryBlock, out var entry))
        {
            return;
        }

        foreach (var id in StackPointerLiveIns(method, abi, entry))
        {
            if (addresses.TryAdd(id, new StackAddress("sp", 0)))
            {
                everKnown.Add(id);
            }
        }
    }

    /// <summary>收集方法内常量值及其纯常量合成链（如 <c>movz/movk/add/orr</c> 构造的 &gt;4095 大栈帧偏移）。</summary>
    private static Dictionary<ValueId, ulong> CollectKnownConstants(MachineMethod method)
    {
        var constants = new Dictionary<ValueId, ulong>();
        foreach (var (id, val) in method.Values)
        {
            if (val.Constant is { } raw)
            {
                constants[id] = raw;
            }
        }

        foreach (var block in method.Blocks.Values)
        {
            foreach (var op in block.Operations)
            {
                if (op.Outputs.Length != 1 || constants.ContainsKey(op.Outputs[0]))
                {
                    continue;
                }

                if (RegisterOperandModifier.Has(op, method.Abi))
                {
                    continue;
                }

                var mnemonic = op.Attributes.GetValueOrDefault("mnemonic") ?? op.Mnemonic;
                var isMulSub = op.Opcode == MachineOpcode.MultiplySubtract
                    || string.Equals(mnemonic, "mneg", StringComparison.OrdinalIgnoreCase)
                    || string.Equals(mnemonic, "smnegl", StringComparison.OrdinalIgnoreCase)
                    || string.Equals(mnemonic, "umnegl", StringComparison.OrdinalIgnoreCase)
                    || string.Equals(mnemonic, "msub", StringComparison.OrdinalIgnoreCase)
                    || string.Equals(mnemonic, "smsubl", StringComparison.OrdinalIgnoreCase)
                    || string.Equals(mnemonic, "umsubl", StringComparison.OrdinalIgnoreCase);
                var invertRhs = IsTrue(op, "invert-rhs");
                ulong? evaluated = op.Opcode switch
                {
                    MachineOpcode.Copy when op.Inputs.Length == 1 && constants.TryGetValue(op.Inputs[0], out var c) => c,
                    MachineOpcode.Add when op.Inputs.Length == 2 && !invertRhs && constants.TryGetValue(op.Inputs[0], out var a) && constants.TryGetValue(op.Inputs[1], out var b) => unchecked(a + b),
                    MachineOpcode.Subtract when op.Inputs.Length == 2 && !invertRhs && !isMulSub && constants.TryGetValue(op.Inputs[0], out var a) && constants.TryGetValue(op.Inputs[1], out var b) => unchecked(a - b),
                    MachineOpcode.MultiplySubtract or MachineOpcode.Subtract when isMulSub && op.Inputs.Length == 2 && constants.TryGetValue(op.Inputs[0], out var a) && constants.TryGetValue(op.Inputs[1], out var b) =>
                        string.Equals(mnemonic, "smnegl", StringComparison.OrdinalIgnoreCase)
                            ? unchecked(0UL - (unchecked((ulong)(long)(int)(uint)a) * unchecked((ulong)(long)(int)(uint)b)))
                            : string.Equals(mnemonic, "umnegl", StringComparison.OrdinalIgnoreCase)
                                ? unchecked(0UL - ((a & 0xFFFF_FFFFUL) * (b & 0xFFFF_FFFFUL)))
                                : unchecked(0UL - (a * b)),
                    MachineOpcode.MultiplySubtract or MachineOpcode.Subtract when (op.Opcode == MachineOpcode.MultiplySubtract || isMulSub) && op.Inputs.Length == 3 && constants.TryGetValue(op.Inputs[0], out var a) && constants.TryGetValue(op.Inputs[1], out var b) && constants.TryGetValue(op.Inputs[2], out var acc) =>
                        string.Equals(mnemonic, "smsubl", StringComparison.OrdinalIgnoreCase)
                            ? unchecked(acc - (unchecked((ulong)(long)(int)(uint)a) * unchecked((ulong)(long)(int)(uint)b)))
                            : string.Equals(mnemonic, "umsubl", StringComparison.OrdinalIgnoreCase)
                                ? unchecked(acc - ((a & 0xFFFF_FFFFUL) * (b & 0xFFFF_FFFFUL)))
                                : unchecked(acc - (a * b)),
                    MachineOpcode.Or when op.Inputs.Length == 2 && constants.TryGetValue(op.Inputs[0], out var a) && constants.TryGetValue(op.Inputs[1], out var b) => invertRhs ? a | ~b : a | b,
                    MachineOpcode.And when op.Inputs.Length == 2 && constants.TryGetValue(op.Inputs[0], out var a) && constants.TryGetValue(op.Inputs[1], out var b) => invertRhs ? a & ~b : a & b,
                    MachineOpcode.ShiftLeft when op.Inputs.Length == 2 && constants.TryGetValue(op.Inputs[0], out var a) && constants.TryGetValue(op.Inputs[1], out var b) && b < 64 => a << (int)b,
                    _ => null
                };
                if (evaluated is { } result)
                {
                    constants[op.Outputs[0]] = result;
                }
            }
        }

        return constants;
    }

    private static bool InferOperationAddresses(
        MachineMethod method,
        TargetAbiDescriptor abi,
        IReadOnlyList<MachineOperation> operations,
        Dictionary<ValueId, StackAddress> addresses,
        HashSet<ValueId> everKnown,
        IReadOnlyDictionary<ValueId, ulong> constants)
    {
        var changed = false;
        foreach (var operation in operations)
        {
            if (operation.Outputs.Length == 0)
            {
                continue;
            }

            foreach (var output in operation.Outputs)
            {
                var inferred = InferAddress(
                    method,
                    abi,
                    operation,
                    output,
                    method.Values,
                    addresses,
                    constants);
                if (inferred is not null && addresses.TryAdd(output, inferred.Value))
                {
                    everKnown.Add(output);
                    changed = true;
                }
            }
        }

        return changed;
    }

    private static bool PropagateStackPointerAcrossBlocks(
        MachineMethod method,
        TargetAbiDescriptor abi,
        Dictionary<ValueId, StackAddress> addresses,
        Dictionary<BlockId, StackAddress?> blockOut,
        Dictionary<BlockId, StackAddress?> blockExceptionOut,
        Dictionary<BlockId, List<(BlockId Source, ControlFlowEdgeKind Kind)>> ordinaryPreds,
        HashSet<ValueId> everKnown,
        HashSet<ValueId> ambiguous)
    {
        var changed = false;
        foreach (var block in method.Blocks.Values.OrderBy(item => item.Id.Id))
        {
            // 1) 入口 sp：entry 视作帧基准；其余块 join 普通前驱的出口或异常前驱调用点前的 sp。
            //    ⊥（前驱尚未分析）不参与 join，只是等待——否则循环回边会让
            //    互依赖的两个块永远「前驱未知」而互相锁死。⊤（前驱已判定未知
            //    或两条路径给出不同地址）才污染本块入口。
            var spInKnown = false;
            var spIn = default(StackAddress);
            var conflict = false;
            if (block.Id == method.EntryBlock)
            {
                spIn = new StackAddress("sp", 0);
                spInKnown = true;
            }
            else if (ordinaryPreds.TryGetValue(block.Id, out var preds))
            {
                foreach (var (pred, kind) in preds)
                {
                    if (pred == block.Id)
                    {
                        continue;
                    }

                    var outMap = kind == ControlFlowEdgeKind.Exception ? blockExceptionOut : blockOut;
                    if (!outMap.TryGetValue(pred, out var outgoingValue))
                    {
                        // 前驱尚未落定（⊥）：循环回边首次不提供新信息，不参与 join。
                        continue;
                    }

                    if (outgoingValue is not { } outgoing)
                    {
                        // 前驱的出口 sp 已判定不可知（⊤）→ 本块入口同样不可知。
                        conflict = true;
                    }
                    else if (!spInKnown)
                    {
                        spIn = outgoing;
                        spInKnown = true;
                    }
                    else if (spIn != outgoing)
                    {
                        conflict = true;
                    }
                }
            }

            if (spInKnown && !conflict)
            {
                foreach (var liveIn in StackPointerLiveIns(method, abi, block))
                {
                    if (!addresses.ContainsKey(liveIn))
                    {
                        addresses[liveIn] = spIn;
                        everKnown.Add(liveIn);
                        changed = true;
                    }
                }
            }
            else if (conflict)
            {
                // 冲突出现时收回已回填的值：同一 live-in 在不同路径上指向不同地址，
                // 不能当成单一常量偏移继续用（沿用 ambiguous 的保守语义）。
                foreach (var liveIn in StackPointerLiveIns(method, abi, block))
                {
                    if (addresses.Remove(liveIn))
                    {
                        ambiguous.Add(liveIn);
                        changed = true;
                    }
                }
            }
            else
            {
                // 没有任何落定的前驱（全部还在等待）：本轮不动，等下一轮。
                continue;
            }

            // 2) 出口 sp 与异常点 sp：按块内操作顺序追踪运行中的 sp，记录每次 Call/TailCall 前的 sp；
            //    若块内不含调用（如合成测试块），仅在无 sp 写且入口可知时保留入口 sp。
            StackAddress? outgoingResult;
            var runningKnown = spInKnown && !conflict;
            var runningSp = spIn;
            var sawCall = false;
            var callConflict = false;
            StackAddress? callSp = null;
            var hasWrite = false;
            var lastWriteKnown = false;
            var lastWrite = default(StackAddress);
            foreach (var operation in block.Operations)
            {
                if (operation.Opcode is MachineOpcode.Call or MachineOpcode.TailCall)
                {
                    sawCall = true;
                    if (!runningKnown)
                    {
                        callConflict = true;
                    }
                    else if (callSp is null)
                    {
                        callSp = runningSp;
                    }
                    else if (callSp.Value != runningSp)
                    {
                        callConflict = true;
                    }
                }

                foreach (var output in operation.Outputs)
                {
                    if (!method.Values.TryGetValue(output, out var value)
                        || !IsStackPointer(abi, value.Register))
                    {
                        continue;
                    }

                    hasWrite = true;
                    if (addresses.TryGetValue(output, out var written))
                    {
                        lastWriteKnown = true;
                        lastWrite = written;
                        runningKnown = true;
                        runningSp = written;
                    }
                    else
                    {
                        lastWriteKnown = false;
                        runningKnown = false;
                    }
                }
            }

            if (!hasWrite)
            {
                outgoingResult = spInKnown && !conflict ? spIn : null;
            }
            else
            {
                outgoingResult = lastWriteKnown ? lastWrite : null;
            }

            StackAddress? exceptionResult = sawCall
                ? (!callConflict && callSp is { } knownCallSp ? knownCallSp : null)
                : (!hasWrite && spInKnown && !conflict ? spIn : null);

            // 3) 更新块级出口表与异常出口表。
            if (!blockOut.TryGetValue(block.Id, out var previous) || previous != outgoingResult)
            {
                blockOut[block.Id] = outgoingResult;
                changed = true;
            }

            if (!blockExceptionOut.TryGetValue(block.Id, out var prevException) || prevException != exceptionResult)
            {
                blockExceptionOut[block.Id] = exceptionResult;
                changed = true;
            }
        }

        return changed;
    }

    private static IEnumerable<ValueId> StackPointerLiveIns(
        MachineMethod method,
        MachineBasicBlock block) =>
        StackPointerLiveIns(method, TargetAbiDescriptor.For(method.Abi), block);

    private static IEnumerable<ValueId> StackPointerLiveIns(
        MachineMethod method,
        TargetAbiDescriptor abi,
        MachineBasicBlock block)
    {
        var seen = new HashSet<ValueId>();
        foreach (var operation in block.Operations)
        {
            foreach (var input in operation.Inputs)
            {
                if (!seen.Add(input)
                    || !method.Values.TryGetValue(input, out var value)
                    || value.Kind != MachineValueKind.RegisterInput
                    || !IsStackPointer(abi, value.Register))
                {
                    continue;
                }

                yield return input;
            }
        }
    }

    /// <summary>sp 传播可见的后继边。间接分支（跳转表分发）不改变 sp；异常边进入的
    /// landing pad 由 unwinder 把 sp 恢复到调用点的值，同一帧内同样是可推导的常量偏移。</summary>
    private static bool IsOrdinarySuccessor(ControlFlowEdge edge) =>
        edge.Kind is ControlFlowEdgeKind.FallThrough
            or ControlFlowEdgeKind.True
            or ControlFlowEdgeKind.False
            or ControlFlowEdgeKind.Direct
            or ControlFlowEdgeKind.Indirect
            or ControlFlowEdgeKind.Exception;

    private static StackAddress? InferAddress(
        MachineMethod method,
        TargetAbiDescriptor abi,
        MachineOperation operation,
        ValueId output,
        IReadOnlyDictionary<ValueId, MachineValue> values,
        IReadOnlyDictionary<ValueId, StackAddress> addresses,
        IReadOnlyDictionary<ValueId, ulong> constants)
    {
        if (values.TryGetValue(output, out var outputValue)
            && IsStackPointer(abi, outputValue.Register)
            && IsTrue(operation, "writeback"))
        {
            var addressIndex = TryInt(operation, out var configured, "addressInput", "address.input")
                ? configured
                : 0;
            if (addressIndex >= 0
                && addressIndex < operation.Inputs.Length
                && addresses.TryGetValue(operation.Inputs[addressIndex], out var writebackBasis)
                && TryLong(operation, out var update, "writeback-offset")
                && SafeNumerics.TryAddInt64(writebackBasis.Offset, update, out var updatedOffset))
            {
                return writebackBasis with
                {
                    Offset = updatedOffset
                };
            }
        }

        if (operation.Inputs.Length == 0)
        {
            return null;
        }

        if (operation.Opcode is MachineOpcode.Copy or MachineOpcode.BitCast)
        {
            // record struct 的 GetValueOrDefault 在 miss 时返回 StackAddress(Base:null)，
            // 而不是 null——那会把一个"栈地址"凭空安到普通寄存器拷贝上（例如 mov x20, this）。
            // 只有源确实是已知栈地址时才传播。
            return addresses.TryGetValue(operation.Inputs[0], out var copied)
                ? copied
                : null;
        }

        if (operation.Opcode == MachineOpcode.Select
            && operation.Inputs.Length >= 3
            && addresses.TryGetValue(operation.Inputs[1], out var trueAddr)
            && addresses.TryGetValue(operation.Inputs[2], out var falseAddr)
            && trueAddr == falseAddr)
        {
            return trueAddr;
        }

        if (operation.Opcode is not (MachineOpcode.Add or MachineOpcode.Subtract or MachineOpcode.Address))
        {
            return null;
        }

        var opMnemonic = operation.Attributes.GetValueOrDefault("mnemonic") ?? operation.Mnemonic;
        if (string.Equals(opMnemonic, "mneg", StringComparison.OrdinalIgnoreCase)
            || string.Equals(opMnemonic, "smnegl", StringComparison.OrdinalIgnoreCase)
            || string.Equals(opMnemonic, "umnegl", StringComparison.OrdinalIgnoreCase)
            || string.Equals(opMnemonic, "msub", StringComparison.OrdinalIgnoreCase)
            || string.Equals(opMnemonic, "smsubl", StringComparison.OrdinalIgnoreCase)
            || string.Equals(opMnemonic, "umsubl", StringComparison.OrdinalIgnoreCase)
            || IsTrue(operation, "invert-rhs"))
        {
            return null;
        }

        RegisterOperandModifier.Modifier? operandModifier = null;
        if (RegisterOperandModifier.Has(operation, method.Abi))
        {
            if (!RegisterOperandModifier.TryParse(operation, out var parsedModifier, method.Abi))
            {
                return null;
            }

            operandModifier = parsedModifier;
        }

        // 只有「栈地址 ± 常量」还是栈地址。两栈指针相减（`&b - &a`）得到整数距离而非栈地址；
        // `常量 - &a` 同样不是栈地址；寄存器变址（`add x10, x9, x11`）也不可当成位移 0。
        StackAddress? basis = null;
        long displacement = 0;
        var addressCount = 0;
        for (var i = 0; i < operation.Inputs.Length; i++)
        {
            var input = operation.Inputs[i];
            if (addresses.TryGetValue(input, out var address))
            {
                addressCount++;
                if (addressCount > 1 || (operation.Opcode == MachineOpcode.Subtract && i != 0))
                {
                    return null;
                }

                basis = address;
            }
            else if (constants.TryGetValue(input, out var bits))
            {
                if (operandModifier is { } mod && i == operation.Inputs.Length - 1)
                {
                    bits = RegisterOperandModifier.Apply(bits, mod, abi.PointerBits);
                }

                displacement = unchecked((long)bits);
            }
            else
            {
                return null;
            }
        }

        if (basis is null)
        {
            return null;
        }

        try
        {
            return basis.Value with
            {
                Offset = operation.Opcode == MachineOpcode.Subtract
                    ? checked(basis.Value.Offset - displacement)
                    : checked(basis.Value.Offset + displacement)
            };
        }
        catch (OverflowException)
        {
            return null;
        }
    }

    private static StackAccess? TryCreateAccess(
        MachineMethod method,
        BlockId block,
        MachineOperation operation,
        IReadOnlyDictionary<ValueId, StackAddress> addresses)
    {
        var addressIndex = TryInt(operation, out var configured, "addressInput", "address.input")
            ? configured
            : 0;
        ValueId? addressValue = addressIndex >= 0 && addressIndex < operation.Inputs.Length
            ? operation.Inputs[addressIndex]
            : null;
        StackAddress? address = addressValue is { } id && addresses.TryGetValue(id, out var known)
            ? known
            : null;
        if (TryLong(operation, out var explicitOffset, "stackOffset", "spOffset"))
        {
            address = new StackAddress("sp", explicitOffset);
        }

        if (address is null)
        {
            return null;
        }

        if (TryLong(operation, out var displacement, "displacement", "memory.displacement"))
        {
            if (!SafeNumerics.TryAddInt64(address.Value.Offset, displacement, out var shifted))
            {
                return null;
            }

            address = address.Value with
            {
                Offset = shifted
            };
        }

        // 寄存器变址（<c>ldr x0, [x9, x8, lsl #3]</c>）：常量下标照算，否则落在对象里哪一格不知道，不归到基址那格上。
        if (IndexedOffset(method, operation) is var (indexed, constant))
        {
            if (!constant || !SafeNumerics.TryAddInt64(address.Value.Offset, indexed, out var indexedOffset))
            {
                return null;
            }

            address = address.Value with { Offset = indexedOffset };
        }

        var size = AccessSize(method, operation, addressIndex);
        if (size <= 0)
        {
            return null;
        }

        int? valueIndex = null;
        if (operation.Opcode == MachineOpcode.Store)
        {
            valueIndex = TryInt(operation, out var configuredValue, "valueInput", "value.input")
                ? configuredValue
                : Enumerable.Range(0, operation.Inputs.Length)
                    .LastOrDefault(index => index != addressIndex, -1);
            if (valueIndex < 0)
            {
                valueIndex = null;
            }
        }

        return new StackAccess(
            operation.Id,
            block,
            operation.Opcode == MachineOpcode.Load ? StackAccessKind.Load : StackAccessKind.Store,
            new StackSlot(address.Value.Base, address.Value.Offset, size),
            addressIndex,
            valueIndex,
            addressValue,
            IsTrue(operation, "volatile")
            || IsTrue(operation, "atomic")
            || IsTrue(operation, "compound"));
    }

    /// <summary>访存的寄存器变址部分：没有变址时为 null；下标是常量时给出 <c>常量 &lt;&lt; shift</c>，否则 Constant=false。</summary>
    private static (long Offset, bool Constant)? IndexedOffset(MachineMethod method, MachineOperation operation)
    {
        if (!TryInt(operation, out var indexInput, "indexInput"))
        {
            return null;
        }

        if (indexInput < 0
            || indexInput >= operation.Inputs.Length
            || !method.Values.TryGetValue(operation.Inputs[indexInput], out var index)
            || index.Constant is not { } bits)
        {
            return (0, false);
        }

        var extended = TryAttribute(operation, "index-extend", out var extendKind)
            ? extendKind.ToLowerInvariant() switch
            {
                "uxtw" => bits & 0xFFFF_FFFFUL,
                "sxtw" => unchecked((ulong)(long)(int)bits),
                "sxtx" => bits,
                _ => bits
            }
            : bits;
        var shift = TryInt(operation, out var configured, "index-shift") ? configured : 0;
        return shift is >= 0 and < 64 ? (unchecked((long)(extended << shift)), true) : (0, false);
    }

    /// <summary>
    /// 基址是已知栈地址、下标不是常量的访存：对象从 <c>基址 + 位移</c> 起，按哪一格读写不知道。
    /// 这是那个对象的地址逃逸（与把它传给调用同理），不是「整方法的栈都归不了槽」。
    /// </summary>
    private static long? IndexedStackObject(
        MachineMethod method,
        MachineOperation operation,
        IReadOnlyDictionary<ValueId, StackAddress> addresses)
    {
        if (IndexedOffset(method, operation) is not (_, false))
        {
            return null;
        }

        var addressIndex = TryInt(operation, out var configured, "addressInput", "address.input")
            ? configured
            : 0;
        if (addressIndex < 0
            || addressIndex >= operation.Inputs.Length
            || !addresses.TryGetValue(operation.Inputs[addressIndex], out var address))
        {
            return null;
        }

        if (!TryLong(operation, out var displacement, "displacement", "memory.displacement"))
        {
            return address.Offset;
        }

        return SafeNumerics.TryAddInt64(address.Offset, displacement, out var shifted)
            ? shifted
            : null;
    }

    private static int AccessSize(MachineMethod method, MachineOperation operation, int addressIndex)
    {
        if (TryInt(operation, out var size, "size", "accessSize", "memory.size"))
        {
            return size;
        }

        if (TryInt(operation, out var width, "width", "widthBits"))
        {
            return Math.Max(1, (width + 7) / 8);
        }

        var value = operation.Opcode == MachineOpcode.Load
            ? operation.Outputs.FirstOrDefault()
            : operation.Inputs.Where((_, index) => index != addressIndex).LastOrDefault();
        return method.Values.TryGetValue(value, out var machineValue)
            ? Math.Max(1, (machineValue.Width + 7) / 8)
            : 0;
    }

    private static void MarkEscapes(
        MachineMethod method,
        MachineOperation operation,
        IReadOnlyDictionary<ValueId, StackAddress> addresses,
        ISet<long> escapedOffsets,
        IReadOnlySet<ValueId> allocations,
        Func<ulong, string, bool>? calleeReads,
        Func<ulong, string, PointerExtent?>? calleeExtent = null,
        Dictionary<long, long>? knownEscapes = null)
    {
        HashSet<ValueId>? usedValues = null;
        MarkEscapes(method, operation, addresses, escapedOffsets, allocations, calleeReads, calleeExtent, knownEscapes, ref usedValues);
    }

    private static void MarkEscapes(
        MachineMethod method,
        MachineOperation operation,
        IReadOnlyDictionary<ValueId, StackAddress> addresses,
        ISet<long> escapedOffsets,
        IReadOnlySet<ValueId> allocations,
        Func<ulong, string, bool>? calleeReads,
        Func<ulong, string, PointerExtent?>? calleeExtent,
        Dictionary<long, long>? knownEscapes,
        ref HashSet<ValueId>? usedValues)
    {
        if (operation.Opcode == MachineOpcode.Subtract && operation.Outputs.Any(allocations.Contains))
        {
            return;
        }

        var abi = TargetAbiDescriptor.For(method.Abi);
        for (var index = 0; index < operation.Inputs.Length; ++index)
        {
            if (!addresses.TryGetValue(operation.Inputs[index], out var address)
                || CalleeIgnores(method, abi, operation, index, calleeReads))
            {
                continue;
            }

            var isAddressOperand = operation.Opcode is MachineOpcode.Load or MachineOpcode.Store
                && index == (TryInt(operation, out var configured, "addressInput", "address.input")
                    ? configured
                    : 0);
            // 地址运算只在结果仍是跟踪中的栈地址时不算逃逸；结果跟不住（寄存器变址）时，经它的访问落不到槽上。
            var isAddressArithmetic = operation.Opcode is MachineOpcode.Add
                    or MachineOpcode.Subtract
                    or MachineOpcode.Address
                    or MachineOpcode.Copy
                    or MachineOpcode.BitCast
                && operation.Outputs.Any(addresses.ContainsKey);
            if (!isAddressOperand && !isAddressArithmetic)
            {
                if (knownEscapes is not null
                    && CalleeExtent(method, abi, operation, index, address, calleeExtent, ref usedValues) is { } extent)
                {
                    knownEscapes[address.Offset] = Math.Max(knownEscapes.GetValueOrDefault(address.Offset), extent);
                    continue;
                }

                escapedOffsets.Add(address.Offset);
            }
        }
    }

    /// <summary>
    /// 帧地址经传参寄存器交给直接调用、被调方经它碰到哪儿按机器码说得清（<see cref="PointerExtent"/>）时，那段的长度（相对交出去的地址）。
    /// 被调方可能把它原样从返回值寄存器带回、而这次调用的那颗结果有人用：调用方之后还会经它访问，不认。
    /// </summary>
    private static long? CalleeExtent(
        MachineMethod method,
        TargetAbiDescriptor abi,
        MachineOperation operation,
        int index,
        StackAddress address,
        Func<ulong, string, PointerExtent?>? calleeExtent,
        ref HashSet<ValueId>? usedValues)
    {
        if (calleeExtent is null
            || operation.Opcode is not MachineOpcode.Call
            || operation.Attributes.GetValueOrDefault("target") is not { Length: > 2 } text
            || !text.StartsWith("0x", StringComparison.OrdinalIgnoreCase)
            || !ulong.TryParse(text.AsSpan(2), NumberStyles.AllowHexSpecifier, CultureInfo.InvariantCulture, out var target)
            || target == 0
            || index < 0
            || index >= operation.Inputs.Length
            || !method.Values.TryGetValue(operation.Inputs[index], out var value)
            || ArgumentRegister(abi, value.Register) is not { } register
            || !abi.IsGeneralPurposeRegister(register)
            || calleeExtent(target, register) is not { } extent)
        {
            return null;
        }

        if (extent.MayReturn)
        {
            usedValues ??= [.. method.Blocks.Values.SelectMany(block => block.Operations).SelectMany(item => item.Inputs)];
            foreach (var output in operation.Outputs)
            {
                if (!method.Values.TryGetValue(output, out var result)
                    || !abi.TryClassifyRegister(result.Register, out var retInfo)
                    || retInfo.Domain != AbiRegisterDomain.Integer)
                {
                    continue;
                }

                long? returnedExtent = null;
                if (string.Equals(retInfo.CanonicalName, abi.IntReturnRegister, StringComparison.OrdinalIgnoreCase))
                {
                    returnedExtent = extent.InX0;
                }
                else if (abi.SecondIntReturnRegister is not null
                    && string.Equals(retInfo.CanonicalName, abi.SecondIntReturnRegister, StringComparison.OrdinalIgnoreCase))
                {
                    returnedExtent = extent.InX1;
                }

                if (returnedExtent is not null && usedValues.Contains(output))
                {
                    return null;
                }
            }
        }

        if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_STACKSLOT") == "3")
        {
            Console.Error.WriteLine($"[ssk] {method.Method}\t{operation.Id} → 0x{target:X} {register} 帧位移 {address.Offset} 被调方碰到 {extent.Bytes}");
        }

        return extent.Bytes;
    }

    private static bool CalleeIgnores(
        MachineMethod method,
        TargetAbiDescriptor abi,
        MachineOperation operation,
        int index,
        Func<ulong, string, bool>? calleeReads)
    {
        if (calleeReads is null
            || operation.Opcode is not (MachineOpcode.Call or MachineOpcode.TailCall)
            || operation.Attributes.GetValueOrDefault("target") is not { Length: > 2 } text
            || !text.StartsWith("0x", StringComparison.OrdinalIgnoreCase)
            || !ulong.TryParse(text.AsSpan(2), NumberStyles.AllowHexSpecifier, CultureInfo.InvariantCulture, out var target)
            || target == 0
            || index < 0
            || index >= operation.Inputs.Length
            || !method.Values.TryGetValue(operation.Inputs[index], out var value)
            || ArgumentRegister(abi, value.Register) is not { } register)
        {
            return false;
        }

        var ignored = !calleeReads(target, register);
        if (ignored && Environment.GetEnvironmentVariable("IL2CPP_TRACE_STACKSLOT") == "3")
        {
            Console.Error.WriteLine($"[ssc] {method.Method}\t{operation.Id} → 0x{target:X} 不读 {register}");
        }

        return ignored;
    }

    /// <summary>传参寄存器的规范名；别的名字不是传参寄存器，返回 null。</summary>
    private static string? ArgumentRegister(TargetAbiDescriptor abi, string? register) =>
        abi.CanonicalArgumentRegister(register);

    /// <summary>块里读到这颗 live-in 的全是直接调用、且都落在被调方不读的传参寄存器上：它可能是哪颗栈地址都没人经它访问。</summary>
    private static bool OnlyIgnoredCallInputs(
        MachineMethod method,
        TargetAbiDescriptor abi,
        MachineBasicBlock block,
        ValueId liveIn,
        Func<ulong, string, bool>? calleeReads)
    {
        if (calleeReads is null)
        {
            return false;
        }

        var any = false;
        foreach (var operation in block.Operations)
        {
            for (var index = 0; index < operation.Inputs.Length; index++)
            {
                if (operation.Inputs[index] != liveIn)
                {
                    continue;
                }

                if (!CalleeIgnores(method, abi, operation, index, calleeReads))
                {
                    return false;
                }

                any = true;
            }
        }

        return any;
    }

    private static HashSet<ValueId> DynamicAllocationResults(MachineMethod method)
    {
        var abi = TargetAbiDescriptor.For(method.Abi);
        var result = new HashSet<ValueId>();
        var definitions = new Dictionary<ValueId, MachineOperation>();
        foreach (var operation in method.Blocks.Values.SelectMany(block => block.Operations))
        {
            foreach (var output in operation.Outputs)
            {
                definitions[output] = operation;
            }
        }

        foreach (var operation in method.Blocks.Values.SelectMany(block => block.Operations))
        {
            if (!operation.Outputs.Any(output => method.Values.TryGetValue(output, out var value) && IsStackPointer(abi, value.Register)))
            {
                continue;
            }

            // 写 sp 的这一条自己就是减法，或者把减法的结果原样搬进 sp。
            var current = operation;
            for (var depth = 0; depth < 4 && current is not null; ++depth)
            {
                if (current.Opcode == MachineOpcode.Subtract)
                {
                    result.UnionWith(current.Outputs);
                    break;
                }

                if (current.Opcode is not (MachineOpcode.Copy or MachineOpcode.BitCast) || current.Inputs.Length != 1)
                {
                    break;
                }

                current = definitions.GetValueOrDefault(current.Inputs[0]);
            }
        }

        return result;
    }

    /// <summary>
    /// 每次动态栈分配之前的 sp 在帧上的位移：分配出来的新对象占 [新 sp, 旧 sp)，伸不过旧 sp。逃逸对象的保守区间算到下一个边界为止，
    /// 不把它算作边界的话，stackalloc 出来的一小块（`Span&lt;int&gt; s = stackalloc int[4]`，地址存进 Span 局部即逃逸）一路伸进固定帧，
    /// 帧里的溢出格全都不提升（System.Numerics FormatProvider.NumberToStringFormat：152i 起读格式串写成 `((int[])p)[i - 16]`）。
    /// </summary>
    private static HashSet<long> AllocationBoundaries(
        MachineMethod method,
        IReadOnlyDictionary<ValueId, StackAddress> addresses,
        IReadOnlySet<ValueId> allocations)
    {
        var result = new HashSet<long>();
        foreach (var operation in method.Blocks.Values.SelectMany(block => block.Operations))
        {
            if (operation.Opcode == MachineOpcode.Subtract
                && operation.Outputs.Any(allocations.Contains)
                && operation.Inputs.Length > 0
                && addresses.TryGetValue(operation.Inputs[0], out var before))
            {
                result.Add(before.Offset);
            }
        }

        return result;
    }

    private static bool Overlaps(StackSlot left, StackSlot right) =>
        left != right
        && string.Equals(left.Base, right.Base, StringComparison.Ordinal)
        && left.Offset < right.End
        && right.Offset < left.End;

    private static bool IsStackPointer(TargetAbiDescriptor abi, string? register) =>
        abi.IsStackPointerRegister(register);

    /// <summary>带写回（pre/post-index）的内存操作提升后只保留数据部分，会吞掉它的基址写回
    /// 输出（无论是 <c>sp</c> 还是指向栈槽的游标寄存器如 <c>ldr x8, [x19], #8</c>），导致后续地址步进丢失。
    /// 这类带写回输出的访问必须保持内存形式，所在槽也随之不提升。</summary>
    private static bool IsPromotionBlocked(MachineMethod method, MachineOperation operation)
    {
        if (!IsTrue(operation, "writeback"))
        {
            return false;
        }

        // 任何带写回的 Store 有输出即基址写回输出；带写回的 Load 除数据输出外还有基址写回输出（Outputs.Length > dataOutputs）。
        var expectedDataOutputs = operation.Opcode == MachineOpcode.Store
            ? 0
            : (IsTrue(operation, "pair") ? 2 : 1);
        if (operation.Outputs.Length > expectedDataOutputs)
        {
            return true;
        }

        var abi = TargetAbiDescriptor.For(method.Abi);
        foreach (var output in operation.Outputs)
        {
            if (method.Values.TryGetValue(output, out var value)
                && IsStackPointer(abi, value.Register))
            {
                return true;
            }
        }

        return false;
    }

    private static bool HasStackAttribute(MachineOperation operation) =>
        operation.Attributes.Keys.Any(key => key.Contains("stack", StringComparison.OrdinalIgnoreCase)
            || key.Contains("spOffset", StringComparison.OrdinalIgnoreCase));

    private static bool IsTrue(MachineOperation operation, string key) =>
        TryAttribute(operation, key, out var text)
        && (bool.TryParse(text, out var value) ? value : text == "1");

    private static bool TryInt(MachineOperation operation, out int value, params string[] keys)
    {
        foreach (var key in keys)
        {
            if (TryAttribute(operation, key, out var text)
                && int.TryParse(text, NumberStyles.Integer, CultureInfo.InvariantCulture, out value))
            {
                return true;
            }
        }

        value = 0;
        return false;
    }

    private static bool TryLong(MachineOperation operation, out long value, params string[] keys)
    {
        foreach (var key in keys)
        {
            if (TryAttribute(operation, key, out var text)
                && long.TryParse(text, NumberStyles.Integer, CultureInfo.InvariantCulture, out value))
            {
                return true;
            }
        }

        value = 0;
        return false;
    }

    private static bool TryAttribute(MachineOperation operation, string key, out string value)
    {
        var pair = operation.Attributes.FirstOrDefault(
            item => string.Equals(item.Key, key, StringComparison.OrdinalIgnoreCase));
        value = pair.Value;
        return pair.Key is not null;
    }

    private readonly record struct StackAddress(string Base, long Offset);
}
