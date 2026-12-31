using System.Collections.Immutable;
using Khymics.Decompiler.Binary;

namespace Khymics.Decompiler.Disassembly;

/// <summary>
/// 带控制流的原生函数体：从入口顺着每条路走得到的指令，按地址排，地址就是它们在镜像里的地址（体内跳转的目标因此原样可用，
/// 并入时整体平移）。函数自己的帧去掉了：开帧 / 收帧 / 存取被调方保存寄存器的指令换成 <c>nop</c>（地址留着给跳转落脚）；
/// <c>ret</c> 换成 <c>b <see cref="ReturnTarget"/></c>；尾跳（去别的函数的 <c>b X</c>、<c>br xN</c>）拆成「调用」「返回」两条，分占原地址槽的前三个字节和最后一个字节。
/// 条件分支有一侧直通不返回的函数的（运行时抛异常），那一侧去掉：这种异常是 C# 操作自带的，源码里没有这个分支。
/// </summary>
public sealed record NativeFlow(ulong Entry, ImmutableArray<DecodedInstruction> Body)
{
    /// <summary>体里「返回」的去向记号：并入时换成回到调用点之后。</summary>
    public const ulong ReturnTarget = 0xFFFF_FFFF_FFFF_FF00;
}

/// <summary>
/// 不在方法表里的小原生函数（<c>il2cpp_codegen_*</c> helper 与 <c>vm::Field</c> 一类的编译产物）自己的机器码：直线体，去掉了它自己的帧。
/// 调用点按运行期事实特化时（<see cref="InstructionSubstitution.InlinedBody"/>）把调用换成这段体，体里读运行时结构的指令再按同一套事实定下来——
/// helper 做了什么由它的机器码说，不靠调用点实参的样子猜它是哪一个 helper。
/// <para>
/// 只收说得清的体：从入口顺着走，只有普通指令和直接调用，以 <c>ret</c> 或尾跳 <c>b X</c> 结束（尾跳即「调 X 再返回」）；只有一条 <c>b X</c> 的蹦床跟到 X。
/// 栈只用来开帧、存取被调方保存的寄存器（AAPCS64 6.1.1：x19–x28、x29、x30）：这些指令去掉，并入时体里的 x19–x28 改名成调用方没有的虚拟寄存器，
/// 效果与「存起来、用完恢复」相同。别的用法（栈上的局部、条件分支、间接跳转、PC 相对寻址、向量的被调方保存寄存器）一律不收。
/// </para>
/// </summary>
public sealed class ImageNativeBodyResolver(
    IBinaryImage image,
    IInstructionDecoder decoder,
    IMethodBoundaryProvider methods,
    ImmutableHashSet<ulong> noReturn)
{
    public ImageNativeBodyResolver(
        ElfImage image,
        IInstructionDecoder decoder,
        IMethodBoundaryProvider methods,
        ImmutableHashSet<ulong> noReturn)
        : this((IBinaryImage)image, decoder, methods, noReturn)
    {
    }
    private const int MaximumInstructions = 40;
    private const int MaximumTrampolines = 4;
    private const int MaximumCalls = 3;

    private readonly Dictionary<ulong, ImmutableArray<DecodedInstruction>> _bodies = [];
    private readonly Lock _gate = new();

    /// <summary><paramref name="target"/> 处的函数的直线体（不含结尾的 <c>ret</c>；尾跳已换成 <c>bl</c>）；不收的为 default。空体（函数只有一条 <c>ret</c>）是空数组。</summary>
    public ImmutableArray<DecodedInstruction> BodyOf(ulong target)
    {
        lock (_gate)
        {
            if (!_bodies.TryGetValue(target, out var body))
            {
                body = Decode(target);
                _bodies[target] = body;
            }

            return body;
        }
    }

    private ImmutableArray<DecodedInstruction> Decode(ulong target)
    {
        if (image.Architecture != BinaryArchitecture.AArch64)
        {
            return default;
        }

        for (var hop = 0; hop <= MaximumTrampolines; hop++)
        {
            if (noReturn.Contains(target)
                || methods.TryGetMethod(target, out var boundary) && boundary.StartAddress == target)
            {
                return default;
            }

            ImmutableArray<DecodedInstruction> decoded;
            try
            {
                var bytes = image.ReadBytes(target, (MaximumInstructions + 1) * 4);
                decoded = decoder.Decode(bytes.Span, target, MaximumInstructions + 1).Instructions;
            }
            catch (Exception exception) when (exception is InvalidDataException or ArgumentException)
            {
                return default;
            }

            // 只有一条 `b X`：蹦床，函数就是 X。
            if (decoded.Length > 0
                && Arm64InstructionClassifier.Classify(decoded[0]) == Arm64FlowInstructionKind.DirectBranch
                && Arm64InstructionClassifier.GetTarget(decoded[0]) is { } next)
            {
                target = next;
                continue;
            }

            return Straight(decoded);
        }

        return default;
    }

    private static readonly bool Traced = Environment.GetEnvironmentVariable("IL2CPP_TRACE_NATIVEBODY") == "1";

    private const int MaximumFlowInstructions = 96;
    private const int MaximumFlowCalls = 8;

    /// <summary>体的指令都在入口之后这么远以内（并入时每个体占一段这么大的合成地址）。</summary>
    public const ulong MaximumFlowSpan = 0x1000;

    private readonly Dictionary<ulong, NativeFlow?> _flows = [];

    /// <summary><paramref name="target"/> 处的函数带控制流的体（<see cref="NativeFlow"/>）；说不清的（栈上有局部、PC 相对寻址、太大、跳到入口之前）为空。</summary>
    public NativeFlow? FlowOf(ulong target)
    {
        lock (_gate)
        {
            if (!_flows.TryGetValue(target, out var flow))
            {
                flow = DecodeFlow(target, out var stopped);
                _flows[target] = flow;
                if (Traced)
                {
                    Console.Error.WriteLine(flow is null
                        ? $"[native-flow] 0x{target:X} 不收：停在 0x{stopped:X}"
                        : $"[native-flow] 0x{target:X} 收：{flow.Body.Length} 条\n" + string.Join("\n", flow.Body.Select(item => $"    0x{item.Address:X} {item.Mnemonic} {item.OperandText}")));
                }
            }

            return flow;
        }
    }

    private bool IsMethodStart(ulong address) =>
        methods.TryGetMethod(address, out var boundary) && boundary.StartAddress == address;

    private DecodedInstruction? One(ulong address)
    {
        try
        {
            var bytes = image.ReadBytes(address, 4);
            var decoded = decoder.Decode(bytes.Span, address, 1).Instructions;
            return decoded.Length >= 1 ? decoded[0] : null;
        }
        catch (Exception exception) when (exception is InvalidDataException or ArgumentException)
        {
            return null;
        }
    }

    private NativeFlow? DecodeFlow(ulong target, out ulong stopped)
    {
        if (image.Architecture != BinaryArchitecture.AArch64)
        {
            stopped = target;
            return null;
        }

        for (var hop = 0; ; hop++)
        {
            stopped = target;
            if (hop > MaximumTrampolines || noReturn.Contains(target) || IsMethodStart(target) || One(target) is not { } first)
            {
                return null;
            }

            if (Arm64InstructionClassifier.Classify(first) == Arm64FlowInstructionKind.DirectBranch
                && Arm64InstructionClassifier.GetTarget(first) is { } next)
            {
                target = next;
                continue;
            }

            break;
        }

        var entry = target;
        var kept = new SortedDictionary<ulong, DecodedInstruction>();
        var spAt = new Dictionary<ulong, long>();
        var pending = new Stack<(ulong Address, long SpDelta, bool Restored, uint WrittenMask)>();
        pending.Push((entry, 0, false, 0u));
        var savedOffsets = new Dictionary<int, long>();
        var calls = 0;
        while (pending.TryPop(out var state))
        {
            var (at, spDelta, restored, writtenMask) = state;
            for (; ; at += 4)
            {
                if (spAt.TryGetValue(at, out var existingDelta))
                {
                    if (existingDelta != spDelta)
                    {
                        stopped = at;
                        return null;
                    }

                    break;
                }

                stopped = at;
                if (at < entry || at - entry >= MaximumFlowSpan || kept.Count >= MaximumFlowInstructions || One(at) is not { } instruction)
                {
                    return null;
                }

                spAt[at] = spDelta;
                var kind = Arm64InstructionClassifier.Classify(instruction);
                var to = Arm64InstructionClassifier.GetTarget(instruction);
                if (kind == Arm64FlowInstructionKind.Return)
                {
                    if (spDelta != 0)
                    {
                        return null;
                    }

                    kept[at] = Jump(at, 4, NativeFlow.ReturnTarget);
                    break;
                }

                if (kind == Arm64FlowInstructionKind.DirectBranch)
                {
                    if (to is not { } tail)
                    {
                        return null;
                    }

                    if (noReturn.Contains(tail))
                    {
                        kept[at] = AsCall(instruction);
                        break;
                    }

                    if (restored || tail < entry || tail - entry >= MaximumFlowSpan || IsMethodStart(tail))
                    {
                        // 尾调用：调 X，X 的返回就是本函数的返回。
                        if (spDelta != 0 || ++calls > MaximumFlowCalls)
                        {
                            return null;
                        }

                        kept[at] = AsCall(instruction) with { Size = 3 };
                        kept[at + 3] = Jump(at + 3, 1, NativeFlow.ReturnTarget);
                        break;
                    }

                    kept[at] = instruction;
                    pending.Push((tail, spDelta, restored, writtenMask));
                    break;
                }

                if (kind == Arm64FlowInstructionKind.IndirectBranch)
                {
                    // 经寄存器的尾调用（跳转表要 PC 相对寻址，那种体在下面就不收）。
                    if (spDelta != 0 || ++calls > MaximumFlowCalls)
                    {
                        return null;
                    }

                    kept[at] = instruction with { Mnemonic = "blr", RawWord = null, Bytes = [], Size = 3 };
                    kept[at + 3] = Jump(at + 3, 1, NativeFlow.ReturnTarget);
                    break;
                }

                if (kind == Arm64FlowInstructionKind.Conditional)
                {
                    if (to is not { } taken || taken < entry || taken - entry >= MaximumFlowSpan)
                    {
                        return null;
                    }

                    var (takenTraps, fallTraps) = (Traps(taken), Traps(at + 4));
                    if (takenTraps && fallTraps)
                    {
                        return null;
                    }

                    if (takenTraps)
                    {
                        kept[at] = Nop(at);
                        continue;
                    }

                    pending.Push((taken, spDelta, restored, writtenMask));
                    if (fallTraps)
                    {
                        kept[at] = Jump(at, 4, taken);
                        break;
                    }

                    kept[at] = instruction;
                    continue;
                }

                if (kind == Arm64FlowInstructionKind.DirectCall)
                {
                    if (to is not { } callee)
                    {
                        return null;
                    }

                    kept[at] = instruction;
                    if (noReturn.Contains(callee))
                    {
                        break;
                    }

                    if (++calls > MaximumFlowCalls)
                    {
                        return null;
                    }

                    continue;
                }

                if (kind == Arm64FlowInstructionKind.IndirectCall)
                {
                    if (++calls > MaximumFlowCalls)
                    {
                        return null;
                    }

                    kept[at] = instruction;
                    continue;
                }

                if (Plain(instruction, savedOffsets, writtenMask, ref spDelta, ref restored) is not { } keep)
                {
                    return null;
                }

                if (keep)
                {
                    var (_, writes) = Uses(instruction);
                    foreach (var write in writes)
                    {
                        if (IsCalleeSaved(write))
                        {
                            writtenMask |= 1u << write.Index;
                        }
                    }
                }

                kept[at] = keep ? instruction : Nop(at);
            }
        }

        // 被调方保存的寄存器在体里当临时量用：必须是这个函数自己存过的（并入时改名成调用方没有的虚拟寄存器）。
        foreach (var instruction in kept.Values)
        {
            if (Registers(instruction).Any(register => IsCalleeSaved(register) && !savedOffsets.ContainsKey(register.Index)))
            {
                stopped = instruction.Address;
                return null;
            }
        }

        return new NativeFlow(entry, [.. kept.Values]);
    }

    /// <summary>从 <paramref name="address"/> 起只有普通指令、然后就去了不返回的函数：这一侧是运行时抛异常。</summary>
    private bool Traps(ulong address)
    {
        for (var step = 0; step < 8; step++, address += 4)
        {
            if (One(address) is not { } instruction)
            {
                return false;
            }

            switch (Arm64InstructionClassifier.Classify(instruction))
            {
                case Arm64FlowInstructionKind.Normal:
                    continue;
                case Arm64FlowInstructionKind.DirectCall or Arm64FlowInstructionKind.DirectBranch:
                    return Arm64InstructionClassifier.GetTarget(instruction) is { } to && noReturn.Contains(to);
                default:
                    return false;
            }
        }

        return false;
    }

    /// <summary>一条普通指令：留（true）、是函数自己的帧操作/序言提示去掉（false）、说不清不收（空）。</summary>
    private static bool? Plain(
        DecodedInstruction instruction,
        Dictionary<int, long> savedOffsets,
        uint writtenMask,
        ref long spDelta,
        ref bool restored)
    {
        var mnemonic = instruction.NormalizedMnemonic;
        if (mnemonic is "bti" or "paciasp" or "pacibsp" or "autiasp" or "autibsp" or "xpaclri")
        {
            return false;
        }

        if (mnemonic is "adr" or "adrp" or "svc" or "hvc" or "smc" or "brk" or "hlt" or "udf" or "dc" or "mrs" or "msr"
            || instruction.Operands.Any(operand => operand.Kind is OperandKind.Other or OperandKind.RegisterList)
            || instruction.Operands.Any(operand => operand.Kind == OperandKind.Memory && operand.Memory is not { Base: not null })
            || Registers(instruction).Any(register => register.Class is RegisterClass.Unknown or RegisterClass.System
                || register is { Class: RegisterClass.Vector, Index: >= 8 and <= 15 }))
        {
            return null;
        }

        if (!Registers(instruction).Any(register => register.Class == RegisterClass.StackPointer || IsFramePointer(register)))
        {
            return true;
        }

        if (TryStackAdjustDelta(instruction, out var delta))
        {
            spDelta += delta;
            return false;
        }

        if (IsFrameSetup(instruction))
        {
            return false;
        }

        if (TryProcessSavedRegisters(instruction, savedOffsets, writtenMask, ref spDelta, ref restored))
        {
            return false;
        }

        return null;
    }

    private static DecodedInstruction Jump(ulong address, int size, ulong target) =>
        DecodedInstruction.Create(
            address,
            size,
            "b",
            [Operand.ImmediateValue(unchecked((long)target), $"#0x{target:x}")],
            branchTarget: target,
            operandText: $"#0x{target:x}");

    private static DecodedInstruction Nop(ulong address) =>
        DecodedInstruction.Create(address, 4, "nop", [], operandText: string.Empty);

    private static DecodedInstruction AsCall(DecodedInstruction branch) =>
        branch with { Mnemonic = "bl", RawWord = null, Bytes = [] };

    private ImmutableArray<DecodedInstruction> Straight(ImmutableArray<DecodedInstruction> decoded)
    {
        var body = Collect(decoded, out var stopped);
        if (Traced)
        {
            Console.Error.WriteLine(body.IsDefault
                ? $"[native-body] 0x{(decoded.Length > 0 ? decoded[0].Address : 0):X} 不收：停在 {(stopped is null ? "末尾（没走到 ret）" : $"0x{stopped.Address:X} {stopped.Mnemonic} {stopped.OperandText}")}"
                : $"[native-body] 0x{(decoded.Length > 0 ? decoded[0].Address : 0):X} 收：{body.Length} 条");
        }

        return body;
    }

    private ImmutableArray<DecodedInstruction> Collect(ImmutableArray<DecodedInstruction> decoded, out DecodedInstruction? stopped)
    {
        stopped = null;
        var body = ImmutableArray.CreateBuilder<DecodedInstruction>();
        var calls = 0;
        var savedOffsets = new Dictionary<int, long>();
        var writtenMask = 0u;
        var spDelta = 0L;
        var restored = false;
        foreach (var instruction in decoded)
        {
            stopped = instruction;
            var mnemonic = instruction.NormalizedMnemonic;
            switch (Arm64InstructionClassifier.Classify(instruction))
            {
                case Arm64FlowInstructionKind.Return:
                    return spDelta == 0 ? body.ToImmutable() : default;
                case Arm64FlowInstructionKind.DirectBranch when Arm64InstructionClassifier.GetTarget(instruction) is { } tail:
                    // 尾跳：调 X，X 的返回就是本函数的返回。
                    if (spDelta != 0 || ++calls > MaximumCalls || noReturn.Contains(tail))
                    {
                        return default;
                    }

                    body.Add(instruction with { Mnemonic = "bl", RawWord = null, Bytes = [] });
                    return body.ToImmutable();
                case Arm64FlowInstructionKind.DirectCall when Arm64InstructionClassifier.GetTarget(instruction) is { } callee:
                    if (++calls > MaximumCalls || noReturn.Contains(callee))
                    {
                        return default;
                    }

                    body.Add(instruction);
                    continue;
                case Arm64FlowInstructionKind.Normal:
                    break;
                default:
                    return default;
            }

            if (mnemonic is "bti" or "paciasp" or "pacibsp" or "autiasp" or "autibsp" or "xpaclri")
            {
                continue;
            }

            if (mnemonic is "adr" or "adrp" or "svc" or "hvc" or "smc" or "brk" or "hlt" or "udf" or "dc" or "mrs" or "msr"
                || instruction.Operands.Any(operand => operand.Kind is OperandKind.Other or OperandKind.RegisterList)
                || instruction.Operands.Any(operand => operand.Kind == OperandKind.Memory && operand.Memory is not { Base: not null })
                || Registers(instruction).Any(register => register.Class is RegisterClass.Unknown or RegisterClass.System
                    || register is { Class: RegisterClass.Vector, Index: >= 8 and <= 15 }))
            {
                return default;
            }

            var touchesStack = Registers(instruction).Any(register => register.Class == RegisterClass.StackPointer);
            var touchesFrame = Registers(instruction).Any(IsFramePointer);
            if (touchesStack || touchesFrame)
            {
                // 开帧 / 收帧、立帧指针、按精确槽位存取被调方保存的寄存器：去掉。栈的其它用法（含错误偏移读写）一律不收。
                if (TryStackAdjustDelta(instruction, out var delta))
                {
                    spDelta += delta;
                    continue;
                }

                if (IsFrameSetup(instruction))
                {
                    continue;
                }

                if (TryProcessSavedRegisters(instruction, savedOffsets, writtenMask, ref spDelta, ref restored))
                {
                    continue;
                }

                return default;
            }

            // 被调方保存的寄存器在体里当临时量用：必须先存过，而且先写后读（读到调用方的值的不是这种体）。
            var (reads, writes) = Uses(instruction);
            foreach (var read in reads)
            {
                if (IsCalleeSaved(read) && (writtenMask & (1u << read.Index)) == 0)
                {
                    return default;
                }
            }

            foreach (var write in writes)
            {
                if (IsCalleeSaved(write))
                {
                    if (!savedOffsets.ContainsKey(write.Index))
                    {
                        return default;
                    }

                    writtenMask |= 1u << write.Index;
                }
            }

            body.Add(instruction);
            if (body.Count > MaximumInstructions)
            {
                return default;
            }
        }

        stopped = null;
        return default;
    }

    /// <summary>这条指令提到的全部寄存器（寄存器操作数、访存的基址与变址）。</summary>
    public static IEnumerable<Register> Registers(DecodedInstruction instruction)
    {
        foreach (var operand in instruction.Operands)
        {
            if (operand.Register is { } register)
            {
                yield return register;
            }

            if (operand.Memory is { } memory)
            {
                if (memory.Base is { } @base)
                {
                    yield return @base;
                }

                if (memory.Index is { } index)
                {
                    yield return index;
                }
            }
        }
    }

    /// <summary>x19–x28：被调方保存、体里可以当临时量用的通用寄存器。</summary>
    public static bool IsCalleeSaved(Register register) =>
        register is { Class: RegisterClass.GeneralPurpose, Index: >= 19 and <= 28 };

    private static bool IsFramePointer(Register register) =>
        register is { Class: RegisterClass.GeneralPurpose, Index: 29 };

    private static bool TryStackAdjustDelta(DecodedInstruction instruction, out long delta)
    {
        delta = 0;
        if (instruction.NormalizedMnemonic is not ("sub" or "add")
            || instruction.Operands is not [{ Register.Class: RegisterClass.StackPointer }, { Register.Class: RegisterClass.StackPointer }, { Immediate: { } amount }])
        {
            return false;
        }

        delta = instruction.NormalizedMnemonic == "sub" ? -amount : amount;
        return true;
    }

    /// <summary><c>mov x29, sp</c> / <c>add x29, sp, #k</c>：立帧指针。</summary>
    private static bool IsFrameSetup(DecodedInstruction instruction) =>
        instruction.NormalizedMnemonic is "mov" or "add"
        && instruction.Operands.Length >= 2
        && instruction.Operands[0].Register is { } target && IsFramePointer(target)
        && instruction.Operands[1].Register is { Class: RegisterClass.StackPointer }
        && instruction.Operands.Skip(2).All(operand => operand.Immediate is not null);

    /// <summary>
    /// 校验向 / 从 <c>[sp, #k]</c> 存取的被调方保存 64 位通用寄存器（x19–x30）与序言保存槽位的精确偏移一致，并更新 <paramref name="spDelta"/>。
    /// 若保存已修改的寄存器或从不匹配的栈槽加载（如真正的栈局部变量或入参/出参），返回 false 拒绝内联，防止静默删指令。
    /// </summary>
    private static bool TryProcessSavedRegisters(
        DecodedInstruction instruction,
        Dictionary<int, long> savedOffsets,
        uint writtenMask,
        ref long spDelta,
        ref bool restored)
    {
        var mnemonic = instruction.NormalizedMnemonic;
        var at = instruction.Operands.IndexOf(instruction.Operands.FirstOrDefault(operand => operand.Kind == OperandKind.Memory)!);
        if (mnemonic is not ("str" or "stp" or "stur" or "ldr" or "ldp" or "ldur")
            || at < 1
            || instruction.Operands[at].Memory is not { Base.Class: RegisterClass.StackPointer, Index: null } memory
            || instruction.Operands.Skip(at + 1).Any(operand => operand.Kind != OperandKind.Immediate))
        {
            return false;
        }

        var registers = instruction.Operands[..at].Select(operand => operand.Register).ToArray();
        if (!registers.All(register => register is { Class: RegisterClass.GeneralPurpose, Width: 64, Index: >= 19 and <= 30 }))
        {
            return false;
        }

        var nextSpDelta = spDelta;
        long accessBase;
        if (memory.PostIndexed)
        {
            var postDelta = memory.Displacement;
            if (postDelta == 0 && at + 1 < instruction.Operands.Length && instruction.Operands[at + 1].Immediate is { } trailing)
            {
                postDelta = trailing;
            }

            accessBase = spDelta;
            nextSpDelta = spDelta + postDelta;
        }
        else if (memory.WriteBack)
        {
            nextSpDelta = spDelta + memory.Displacement;
            accessBase = nextSpDelta;
        }
        else
        {
            accessBase = spDelta + memory.Displacement;
        }

        var isStore = mnemonic is "str" or "stp" or "stur";
        if (isStore)
        {
            for (var lane = 0; lane < registers.Length; lane++)
            {
                var regIndex = registers[lane]!.Index;
                var slotOffset = accessBase + (lane * 8L);
                if ((writtenMask & (1u << regIndex)) != 0)
                {
                    return false;
                }

                if (savedOffsets.TryGetValue(regIndex, out var existing) && existing != slotOffset)
                {
                    return false;
                }
            }

            for (var lane = 0; lane < registers.Length; lane++)
            {
                savedOffsets[registers[lane]!.Index] = accessBase + (lane * 8L);
            }
        }
        else
        {
            for (var lane = 0; lane < registers.Length; lane++)
            {
                var regIndex = registers[lane]!.Index;
                var slotOffset = accessBase + (lane * 8L);
                if (!savedOffsets.TryGetValue(regIndex, out var expected) || expected != slotOffset)
                {
                    return false;
                }
            }

            if (registers.Any(register => register!.Index == 30))
            {
                restored = true;
            }
        }

        spDelta = nextSpDelta;
        return true;
    }

    /// <summary>
    /// 一条普通指令读、写哪些寄存器（A64 汇编的操作数次序）：存数、释放存储、比较与屏障类只读；成对加载读写前两颗；
    /// LSE 原子（<c>ldadd*</c>/<c>swp*</c> 等）首操作数只读、次操作数写；<c>cas*</c> 首操作数读写、次操作数只读；
    /// 部分更新目的寄存器的（<c>movk</c>、<c>bfi</c>、<c>mla</c>、<c>bsl</c>……）目的也算读；带回写的访存，基址既读又写。
    /// </summary>
    private static (List<Register> Reads, List<Register> Writes) Uses(DecodedInstruction instruction)
    {
        var reads = new List<Register>();
        var writes = new List<Register>();
        var mnemonic = instruction.NormalizedMnemonic;

        var isLseSwapOrOp = IsLseLoadOpOrSwap(mnemonic);
        var isCas = IsCompareAndSwap(mnemonic);
        var destinations = mnemonic switch
        {
            "str" or "strb" or "strh" or "stur" or "sturb" or "sturh" or "stp" or "stnp"
                or "stlr" or "stlrb" or "stlrh" or "stlur" or "stlurb" or "stlurh"
                or "cmp" or "cmn" or "tst" or "ccmp" or "ccmn" or "ccmpe" or "ccmne"
                or "fcmp" or "fcmpe" or "fccmp" or "fccmpe"
                or "prfm" or "prfum" or "dmb" or "dsb" or "isb" or "clrex"
                or "setf8" or "setf16" or "rmif" or "cfinv" or "axflag" or "xaflag"
                or "nop" or "hint" or "yield" or "wfe" or "wfi" or "sev" or "sevl"
                or "bti" or "paciasp" or "pacibsp" or "autiasp" or "autibsp" or "xpaclri" => 0,
            "ldp" or "ldpsw" or "ldnp" or "ldxp" or "ldaxp" => 2,
            _ => 1
        };
        var updates = mnemonic is "movk" or "bfi" or "bfxil" or "bfm" or "bfc"
            or "mla" or "mls" or "fmla" or "fmls" or "bsl" or "bif" or "bit"
            or "sli" or "sri" or "usra" or "ssra" or "saba" or "uaba" or "sabal" or "uabal"
            or "smlal" or "umlal" or "smlsl" or "umlsl" or "sdot" or "udot"
            or "xtn2" or "shrn2" or "rshrn2" or "sqxtn2" or "uqxtn2" or "sqxtun2"
            or "tbx" or "ins"
            or "pacia" or "pacib" or "pacda" or "pacdb" or "autia" or "autib" or "autda" or "autdb" or "xpaci" or "xpacd";
        var seen = 0;
        foreach (var operand in instruction.Operands)
        {
            if (operand.Register is { } register)
            {
                if (isLseSwapOrOp)
                {
                    // ldadd*/swp* Rs, Rt, [Xn]: Rs(0) is read, Rt(1) is written.
                    if (seen == 1)
                    {
                        writes.Add(register);
                    }
                    else
                    {
                        reads.Add(register);
                    }
                }
                else if (isCas)
                {
                    // cas* Rs, Rt, [Xn]: Rs(0) is read & written, Rt(1) is read (casp* has 2+2).
                    var isPair = mnemonic.StartsWith("casp", StringComparison.Ordinal);
                    if (seen < (isPair ? 2 : 1))
                    {
                        reads.Add(register);
                        writes.Add(register);
                    }
                    else
                    {
                        reads.Add(register);
                    }
                }
                else if (seen < destinations)
                {
                    writes.Add(register);
                    if (updates)
                    {
                        reads.Add(register);
                    }
                }
                else
                {
                    reads.Add(register);
                }

                seen++;
            }

            if (operand.Memory is { } memory)
            {
                if (memory.Base is { } @base)
                {
                    reads.Add(@base);
                    if (memory.WriteBack || memory.PostIndexed)
                    {
                        writes.Add(@base);
                    }
                }

                if (memory.Index is { } index)
                {
                    reads.Add(index);
                }
            }
        }

        return (reads, writes);
    }

    private static bool IsLseLoadOpOrSwap(string mnemonic) =>
        mnemonic.StartsWith("ldadd", StringComparison.Ordinal)
        || mnemonic.StartsWith("ldclr", StringComparison.Ordinal)
        || mnemonic.StartsWith("ldeor", StringComparison.Ordinal)
        || mnemonic.StartsWith("ldset", StringComparison.Ordinal)
        || mnemonic.StartsWith("ldsmax", StringComparison.Ordinal)
        || mnemonic.StartsWith("ldsmin", StringComparison.Ordinal)
        || mnemonic.StartsWith("ldumax", StringComparison.Ordinal)
        || mnemonic.StartsWith("ldumin", StringComparison.Ordinal)
        || mnemonic.StartsWith("swp", StringComparison.Ordinal);

    private static bool IsCompareAndSwap(string mnemonic) =>
        mnemonic is "cas" or "casa" or "casl" or "casal"
            or "casb" or "casab" or "caslb" or "casalb"
            or "cash" or "casah" or "caslh" or "casalh"
            or "casp" or "caspa" or "caspl" or "caspal";
}
