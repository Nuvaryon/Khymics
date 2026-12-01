using System.Collections.Concurrent;
using System.Collections.Immutable;
using Khymics.Decompiler.Disassembly;

namespace Khymics.Decompiler.Binary;

/// <summary>
/// 一个函数是否把入口时的 <c>x0</c> 原样返回：所有到达 <c>ret</c> 的路径上，<c>x0</c> 装的都是入口那颗值。
/// 在函数自己的控制流上做数据流：追踪哪些寄存器 / 栈格装着入口 <c>x0</c>，寄存器拷贝与栈上的溢出 / 恢复传递它，
/// <c>bl</c> 按 AAPCS64 破坏 <c>x0–x18</c> 与 <c>x30</c>（<c>x19–x28</c> 由被调方保存），不返回的调用截断路径。
/// 函数范围取自 eh_frame 的 FDE。只看机器码本身，不认函数名、不按 Unity 版本分支：
/// 例如 2021–6000 的 <c>ClassInlines::InitFromCodegenSlow(klass)</c> 返回 klass，这里证得出来；
/// 2020 的同名函数返回 bool，这里证不出来。证不出来一律为假。
/// </summary>
public sealed class FirstArgumentReturn
{
    private const int InstructionBudget = 600;

    private readonly Func<ulong, DecodedInstruction?> _decode;
    private readonly Func<ulong, (ulong Start, ulong End)?> _function;
    private readonly IReadOnlySet<ulong> _noReturn;
    private readonly ConcurrentDictionary<ulong, bool> _cache = new();
    private readonly ConcurrentDictionary<ulong, DecodedInstruction?> _instructions = new();

    /// <param name="decode">取一条指令（读不到为空）。</param>
    /// <param name="function">包含该地址的函数的 [起, 止)（取不到为空）。</param>
    /// <param name="noReturn">不返回的函数入口。</param>
    public FirstArgumentReturn(
        Func<ulong, DecodedInstruction?> decode,
        Func<ulong, (ulong Start, ulong End)?> function,
        IReadOnlySet<ulong> noReturn)
    {
        _decode = decode;
        _function = function;
        _noReturn = noReturn;
    }

    /// <summary>按镜像构造：指令从 ELF 读、用给定解码器解，函数范围取 eh_frame 的 FDE。</summary>
    public static FirstArgumentReturn ForImage(ElfImage image, IInstructionDecoder decoder, IReadOnlySet<ulong> noReturn)
    {
        var functions = EhFrameReader.Parse(image).Fdes.OrderBy(fde => fde.StartAddress).ToImmutableArray();
        return new FirstArgumentReturn(
            address =>
            {
                try
                {
                    var decoded = decoder.Decode(image.ReadBytes(address, 4).Span, address, 1);
                    return decoded.Success && !decoded.Instructions.IsDefaultOrEmpty ? decoded.Instructions[0] : null;
                }
                catch (InvalidDataException)
                {
                    return null;
                }
            },
            address => Containing(functions, address) is { } fde ? (fde.StartAddress, fde.EndAddress) : null,
            noReturn);
    }

    private readonly AsyncLocal<HashSet<ulong>?> _inProgress = new();

    public bool Holds(ulong function)
    {
        if (_cache.TryGetValue(function, out var known))
        {
            return known;
        }

        // 用每调用链的递归环检测集合替代提前往共享 _cache 写入 false，避免并发线程读到过时的假结果。
        var active = _inProgress.Value;
        var owned = active is null;
        active ??= [];
        if (owned)
        {
            _inProgress.Value = active;
        }

        if (!active.Add(function))
        {
            return false;
        }

        try
        {
            var result = Analyze(function);
            _cache[function] = result;
            return result;
        }
        finally
        {
            active.Remove(function);
            if (owned)
            {
                _inProgress.Value = null;
            }
        }
    }

    /// <summary>数据流状态：装着入口 x0 的寄存器（位图）、栈格（相对入口 sp 的位移）、当前 sp 相对入口的位移，以及栈地址是否已逃逸。</summary>
    private readonly record struct State(uint Registers, ImmutableHashSet<long> Slots, long Sp, bool StackEscaped = false)
    {
        public State Meet(State other) =>
            new(Registers & other.Registers, Slots.Intersect(other.Slots), Sp, StackEscaped || other.StackEscaped);
    }

    private bool Analyze(ulong entry)
    {
        if (_function(entry) is not { } range)
        {
            return false;
        }

        var states = new Dictionary<ulong, State>();
        var work = new Stack<ulong>();
        states[entry] = new State(1u, ImmutableHashSet<long>.Empty, 0);
        work.Push(entry);
        var budget = InstructionBudget;
        var returned = false;
        while (work.Count > 0)
        {
            if (--budget < 0)
            {
                return false;
            }

            var address = work.Pop();
            var state = states[address];
            if (Decode(address) is not { } instruction)
            {
                return false;
            }

            var mnemonic = instruction.NormalizedMnemonic;
            var operands = instruction.Operands;
            var next = instruction.NextAddress;
            switch (mnemonic)
            {
                case "ret" or "retaa" or "retab":
                    if ((state.Registers & 1u) == 0)
                    {
                        return false;
                    }

                    returned = true;
                    continue;
                case "br" or "braa" or "brab" or "braaz" or "brabz":
                    return false;
                case "b" when instruction.BranchTarget is { } target:
                    if (target >= range.Start && target < range.End)
                    {
                        Flow(target, state);
                        continue;
                    }

                    // 尾调用：结果就是被调方的返回值。
                    if ((state.Registers & 1u) == 0 || !Holds(target))
                    {
                        return false;
                    }

                    returned = true;
                    continue;
                case "bl" or "blr" or "blraa" or "blrab" or "blraaz" or "blrabz":
                    if (instruction.BranchTarget is { } callee && _noReturn.Contains(callee))
                    {
                        continue;
                    }

                    // x0–x18 与 lr 被调用破坏；若栈地址已逃逸（如传入出参/局部指针），被调方可能改写栈槽，必须清空栈槽事实。
                    Flow(next, state with
                    {
                        Registers = state.Registers & ~0x4007FFFFu,
                        Slots = state.StackEscaped ? ImmutableHashSet<long>.Empty : state.Slots
                    });
                    continue;
                case "svc" or "hvc" or "smc":
                    return false;
            }

            if (mnemonic.StartsWith("b.", StringComparison.Ordinal)
                || mnemonic.StartsWith("bc.", StringComparison.Ordinal)
                || mnemonic is "cbz" or "cbnz" or "tbz" or "tbnz")
            {
                if (instruction.BranchTarget is not { } branch)
                {
                    return false;
                }

                // 条件外部尾调用（如 `b.eq other_func`）：绝不能静默忽略函数外分支！
                if (branch < range.Start || branch >= range.End)
                {
                    if ((state.Registers & 1u) == 0 || !Holds(branch))
                    {
                        return false;
                    }

                    returned = true;
                }
                else
                {
                    Flow(branch, state);
                }

                Flow(next, state);
                continue;
            }

            if (Transfer(instruction, mnemonic, operands, state) is not { } after)
            {
                return false;
            }

            Flow(next, after);
        }

        return returned;

        void Flow(ulong target, State incoming)
        {
            if (target < range.Start || target >= range.End)
            {
                return;
            }

            if (!states.TryGetValue(target, out var existing))
            {
                states[target] = incoming;
                work.Push(target);
                return;
            }

            if (existing.Sp != incoming.Sp)
            {
                // 同一点上 sp 不一致：不是编译器正常产出的形状，按证不出来处理（置空让 ret 处失败）。
                states[target] = existing with { Registers = 0, Slots = ImmutableHashSet<long>.Empty };
                work.Push(target);
                return;
            }

            var merged = existing.Meet(incoming);
            if (merged.Registers != existing.Registers
                || merged.Slots.Count != existing.Slots.Count
                || merged.StackEscaped != existing.StackEscaped)
            {
                states[target] = merged;
                work.Push(target);
            }
        }
    }

    private static readonly HashSet<string> NoDestination = new(StringComparer.Ordinal)
    {
        "cmp", "cmn", "tst", "fcmp", "fcmpe", "ccmp", "ccmn", "fccmp", "fccmpe",
        "nop", "dmb", "dsb", "isb", "prfm", "prfum", "hint", "bti",
        "clrex", "yield", "sev", "sevl", "wfe", "wfi", "msr",
        "setf8", "setf16", "rmif", "cfinv", "axflag", "xaflag"
    };

    private static bool IsPureFullWidthLoad(string mnemonic) =>
        mnemonic is "ldr" or "ldur" or "ldp" or "ldnp"
            or "ldar" or "ldapr" or "ldapur" or "ldlar"
            or "ldxr" or "ldaxr" or "ldxp" or "ldaxp";

    private static bool IsLseAtomicMemory(string mnemonic) =>
        mnemonic.StartsWith("cas", StringComparison.Ordinal)
        || mnemonic.StartsWith("swp", StringComparison.Ordinal)
        || mnemonic.StartsWith("ldadd", StringComparison.Ordinal)
        || mnemonic.StartsWith("stadd", StringComparison.Ordinal)
        || mnemonic.StartsWith("ldclr", StringComparison.Ordinal)
        || mnemonic.StartsWith("stclr", StringComparison.Ordinal)
        || mnemonic.StartsWith("ldeor", StringComparison.Ordinal)
        || mnemonic.StartsWith("steor", StringComparison.Ordinal)
        || mnemonic.StartsWith("ldset", StringComparison.Ordinal)
        || mnemonic.StartsWith("stset", StringComparison.Ordinal)
        || mnemonic.StartsWith("ldsmax", StringComparison.Ordinal)
        || mnemonic.StartsWith("stsmax", StringComparison.Ordinal)
        || mnemonic.StartsWith("ldsmin", StringComparison.Ordinal)
        || mnemonic.StartsWith("stsmin", StringComparison.Ordinal)
        || mnemonic.StartsWith("ldumax", StringComparison.Ordinal)
        || mnemonic.StartsWith("stumax", StringComparison.Ordinal)
        || mnemonic.StartsWith("ldumin", StringComparison.Ordinal)
        || mnemonic.StartsWith("stumin", StringComparison.Ordinal);

    private static State? Transfer(DecodedInstruction instruction, string mnemonic, ImmutableArray<Operand> operands, State state)
    {
        if (mnemonic is "paciasp" or "pacibsp" or "autiasp" or "autibsp" or "xpaclri")
        {
            return state with { Registers = state.Registers & ~(1u << 30) };
        }

        if (mnemonic is "pacia1716" or "pacib1716" or "autia1716" or "autib1716")
        {
            return state with { Registers = state.Registers & ~(1u << 17) };
        }

        // 栈指针本身的调整：sub/add sp, sp, #imm。
        if (mnemonic is "sub" or "add"
            && operands is [{ Register: { Class: RegisterClass.StackPointer } }, { Register: { Class: RegisterClass.StackPointer } }, { Immediate: { } amount }])
        {
            return state with { Sp = state.Sp + (mnemonic == "sub" ? -amount : amount) };
        }

        var memoryIndex = -1;
        for (var index = 0; index < operands.Length; index++)
        {
            if (operands[index].Kind == OperandKind.Memory)
            {
                memoryIndex = index;
                break;
            }
        }

        if (memoryIndex >= 0 && operands[memoryIndex].Memory is { } memory)
        {
            var data = operands.Take(memoryIndex).Where(operand => operand.Register is not null).Select(operand => operand.Register!).ToList();
            var isLse = IsLseAtomicMemory(mnemonic);
            var isStore = mnemonic.StartsWith("st", StringComparison.Ordinal);
            var isPureLoad = !isStore && !isLse && IsPureFullWidthLoad(mnemonic);
            var onStack = memory.Base is { Class: RegisterClass.StackPointer } && memory.Index is null;
            var postAmount = memory.PostIndexed && memoryIndex + 1 < operands.Length && operands[memoryIndex + 1].Immediate is { } post ? post : 0;
            var sp = state.Sp;
            long address = 0;
            if (onStack)
            {
                address = memory.PostIndexed ? sp : sp + memory.Displacement;
            }

            var registers = state.Registers;
            var slots = state.Slots;
            if (isLse)
            {
                // LSE 原子指令既修改内存又可能写回旧值寄存器（cas 写 operands[0]，ldadd/swp 写 operands[1]）：
                // 绝不当普通加载恢复入口 x0，且对可能别名的栈槽保守失效。
                if (mnemonic.StartsWith("cas", StringComparison.Ordinal))
                {
                    var count = mnemonic.StartsWith("casp", StringComparison.Ordinal) ? 2 : 1;
                    for (var i = 0; i < count && i < data.Count; i++)
                    {
                        if (data[i].Class == RegisterClass.GeneralPurpose && data[i].Index is >= 0 and <= 30)
                        {
                            registers &= ~(1u << data[i].Index);
                        }
                    }
                }
                else if (!isStore && data.Count >= 2 && data[1].Class == RegisterClass.GeneralPurpose && data[1].Index is >= 0 and <= 30)
                {
                    registers &= ~(1u << data[1].Index);
                }

                slots = ImmutableHashSet<long>.Empty;
                return new State(registers, slots, sp, state.StackEscaped);
            }

            var isExclusiveStore = mnemonic.StartsWith("stxr", StringComparison.Ordinal)
                || mnemonic.StartsWith("stlxr", StringComparison.Ordinal)
                || mnemonic is "stxp" or "stlxp";
            var dataStart = 0;
            if (isExclusiveStore && data.Count >= 1)
            {
                // stxr/stlxr/stxp/stlxp 的 operands[0] 是状态寄存器 Ws（写入 0/1），必须失效其追踪位。
                var status = data[0];
                if (status.Class == RegisterClass.GeneralPurpose && status.Index is >= 0 and <= 30)
                {
                    registers &= ~(1u << status.Index);
                }

                dataStart = 1;
            }

            for (var index = dataStart; index < data.Count; index++)
            {
                var register = data[index];
                var wide = register.Class == RegisterClass.GeneralPurpose && register.Width == 64;
                var widthBytes = Math.Max(register.Width / 8, 1);
                var dataOrdinal = index - dataStart;
                if (isStore)
                {
                    if (!onStack)
                    {
                        // 非 sp 基址的写（如 `[x29, #-8]` 或经逃逸栈指针写入）可能覆盖已追踪栈槽，保守失效。
                        if (memory.Base is { Index: 29 } || state.StackEscaped)
                        {
                            slots = ImmutableHashSet<long>.Empty;
                        }

                        continue;
                    }

                    var slot = address + dataOrdinal * widthBytes;
                    // 任何与 [slot, slot + widthBytes) 重叠的 8 字节栈槽（例如 str w1, [sp, #12] 覆盖 [sp, #8] 高半部）都必须失效。
                    var overlapBuilder = slots.ToBuilder();
                    foreach (var existing in slots)
                    {
                        if (existing < slot + widthBytes && existing + 8 > slot)
                        {
                            overlapBuilder.Remove(existing);
                        }
                    }

                    if (wide && Bit(registers, register))
                    {
                        overlapBuilder.Add(slot);
                    }

                    slots = overlapBuilder.ToImmutable();
                }
                else if (register.Class == RegisterClass.GeneralPurpose && register.Index is >= 0 and <= 30)
                {
                    // 只有纯 64 位整宽加载（非 ldrsw/ldrsb/ldrsh/ldrb/ldrh/ldpsw 等窄/符号扩展加载）才能恢复入口 x0！
                    var slot = address + dataOrdinal * widthBytes;
                    registers = onStack && wide && isPureLoad && slots.Contains(slot)
                        ? registers | (1u << register.Index)
                        : registers & ~(1u << register.Index);
                }
            }

            // 写回改 sp：前变址 [sp, #d]! 先改，后变址 [sp], #d 后改。
            if (onStack && (memory.WriteBack || memory.PostIndexed))
            {
                sp += memory.PostIndexed ? postAmount : memory.Displacement;
            }
            else if (memory.WriteBack || memory.PostIndexed)
            {
                // 基址寄存器被改写：不再装入口 x0。
                if (memory.Base is { Class: RegisterClass.GeneralPurpose } basis)
                {
                    registers &= ~(1u << basis.Index);
                }
            }

            return new State(registers, slots, sp, state.StackEscaped);
        }

        if (NoDestination.Contains(mnemonic) || operands.Length == 0)
        {
            return state;
        }

        if (operands[0].Register is not { } destination)
        {
            return state;
        }

        if (destination.Class == RegisterClass.StackPointer)
        {
            // 别的方式改 sp（mov sp, x29 一类）：跟不住。
            return null;
        }

        if (destination.Class != RegisterClass.GeneralPurpose || destination.Index is < 0 or > 30)
        {
            return state;
        }

        // 取栈指针地址存入非帧指针寄存器（如 `add x1, sp, #8` / `mov x0, sp`）：标记栈地址可能逃逸到别名存储或被调方。
        var escaped = state.StackEscaped
            || (destination.Index != 29
                && operands.Skip(1).Any(op => op.Register?.Class == RegisterClass.StackPointer));

        var cleared = state.Registers & ~(1u << destination.Index);
        if (mnemonic == "mov"
            && destination.Width == 64
            && operands.Length == 2
            && operands[1].Register is { Class: RegisterClass.GeneralPurpose, Width: 64 } source
            && Bit(state.Registers, source))
        {
            return state with { Registers = cleared | (1u << destination.Index), StackEscaped = escaped };
        }

        return state with { Registers = cleared, StackEscaped = escaped };
    }

    private static bool Bit(uint registers, Register register) =>
        register.Class == RegisterClass.GeneralPurpose
        && register.Index is >= 0 and <= 30
        && (registers & (1u << register.Index)) != 0;

    private static EhFrameFde? Containing(ImmutableArray<EhFrameFde> functions, ulong address)
    {
        var low = 0;
        var high = functions.Length - 1;
        while (low <= high)
        {
            var middle = (low + high) / 2;
            var fde = functions[middle];
            if (fde.Contains(address))
            {
                return fde;
            }

            if (address < fde.StartAddress)
            {
                high = middle - 1;
            }
            else
            {
                low = middle + 1;
            }
        }

        return null;
    }

    private DecodedInstruction? Decode(ulong address) =>
        _instructions.GetOrAdd(address, _decode);
}
