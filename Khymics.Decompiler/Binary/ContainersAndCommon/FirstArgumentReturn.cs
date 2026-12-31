using System.Collections.Concurrent;
using System.Collections.Immutable;
using Khymics.Decompiler.Disassembly;

namespace Khymics.Decompiler.Binary;

public sealed record FirstArgumentReturnAbi(
    int ArgumentRegisterIndex,
    int ReturnRegisterIndex,
    int PointerWidthBits,
    uint CallerSavedMask,
    int FramePointerIndex,
    int InstructionAlignmentBytes)
{
    public static FirstArgumentReturnAbi Aapcs64 { get; } = new(
        ArgumentRegisterIndex: 0,
        ReturnRegisterIndex: 0,
        PointerWidthBits: 64,
        CallerSavedMask: 0x4007FFFFu, // x0..x18 + x30
        FramePointerIndex: 29,
        InstructionAlignmentBytes: 4);

    public static FirstArgumentReturnAbi Aapcs32 { get; } = new(
        ArgumentRegisterIndex: 0,
        ReturnRegisterIndex: 0,
        PointerWidthBits: 32,
        CallerSavedMask: 0x500Fu, // r0..r3 + r12 + lr(r14)
        FramePointerIndex: 11,
        InstructionAlignmentBytes: 2);

    public static FirstArgumentReturnAbi SysVX64 { get; } = new(
        ArgumentRegisterIndex: 7, // rdi
        ReturnRegisterIndex: 0,   // rax
        PointerWidthBits: 64,
        CallerSavedMask: 0x0FC7u, // rax,rcx,rdx,rsi,rdi,r8..r11
        FramePointerIndex: 5,     // rbp
        InstructionAlignmentBytes: 1);

    public static FirstArgumentReturnAbi Win64 { get; } = new(
        ArgumentRegisterIndex: 1, // rcx
        ReturnRegisterIndex: 0,   // rax
        PointerWidthBits: 64,
        CallerSavedMask: 0x0F07u, // rax,rcx,rdx,r8..r11
        FramePointerIndex: 5,     // rbp
        InstructionAlignmentBytes: 1);

    public static FirstArgumentReturnAbi ForImage(IBinaryImage image) =>
        (image.Architecture, image.Format) switch
        {
            (BinaryArchitecture.Arm32, _) => Aapcs32,
            (BinaryArchitecture.X64, BinaryFormat.Pe) => Win64,
            (BinaryArchitecture.X64, _) => SysVX64,
            _ => Aapcs64
        };
}

/// <summary>
/// 一个函数是否把入口时的首参原样返回：所有到达 <c>ret</c> 的路径上，返回寄存器装的都是入口那颗值。
/// 在函数自己的控制流上做数据流：追踪哪些寄存器 / 栈格装着入口首参，寄存器拷贝与栈上的溢出 / 恢复传递它，
/// 调用按 ABI 破坏 caller-saved 寄存器，不返回的调用截断路径。
/// </summary>
public sealed class FirstArgumentReturn
{
    private const int InstructionBudget = 600;

    private readonly Func<ulong, DecodedInstruction?> _decode;
    private readonly Func<ulong, (ulong Start, ulong End)?> _function;
    private readonly IReadOnlySet<ulong> _noReturn;
    private readonly FirstArgumentReturnAbi _abi;
    private readonly ConcurrentDictionary<ulong, bool> _cache = new();
    private readonly ConcurrentDictionary<ulong, DecodedInstruction?> _instructions = new();

    /// <param name="decode">取一条指令（读不到为空）。</param>
    /// <param name="function">包含该地址的函数的 [起, 止)（取不到为空）。</param>
    /// <param name="noReturn">不返回的函数入口。</param>
    public FirstArgumentReturn(
        Func<ulong, DecodedInstruction?> decode,
        Func<ulong, (ulong Start, ulong End)?> function,
        IReadOnlySet<ulong> noReturn)
        : this(decode, function, noReturn, null)
    {
    }

    public FirstArgumentReturn(
        Func<ulong, DecodedInstruction?> decode,
        Func<ulong, (ulong Start, ulong End)?> function,
        IReadOnlySet<ulong> noReturn,
        FirstArgumentReturnAbi? abi)
    {
        _decode = decode;
        _function = function;
        _noReturn = noReturn;
        _abi = abi ?? FirstArgumentReturnAbi.Aapcs64;
    }

    /// <summary>按任意镜像构造：指令从 <see cref="IBinaryImage"/> 读、用给定解码器解，函数范围取自展开表/函数起始表。</summary>
    public static FirstArgumentReturn ForImage(
        IBinaryImage image,
        IInstructionDecoder decoder,
        IReadOnlySet<ulong> noReturn,
        FirstArgumentReturnAbi? abi = null)
    {
        ArgumentNullException.ThrowIfNull(image);
        ArgumentNullException.ThrowIfNull(decoder);
        ArgumentNullException.ThrowIfNull(noReturn);

        var resolvedAbi = abi ?? FirstArgumentReturnAbi.ForImage(image);
        var functions = image.EnumerateFunctionBounds()
            .OrderBy(bound => bound.StartAddress)
            .ToImmutableArray();
        var fetchSize = resolvedAbi.InstructionAlignmentBytes >= 4 ? 4 : 15;

        return new FirstArgumentReturn(
            address =>
            {
                ReadOnlyMemory<byte> code;
                if (!image.TryReadBytes(address, fetchSize, out code))
                {
                    if (fetchSize <= 4 || !TryReadMaxPrefix(image, address, fetchSize, out code))
                    {
                        return null;
                    }
                }

                var decoded = decoder.Decode(code.Span, address, 1);
                return decoded.Success && !decoded.Instructions.IsDefaultOrEmpty ? decoded.Instructions[0] : null;
            },
            address => Containing(functions, address) is { } bound ? (bound.StartAddress, bound.EndAddress) : null,
            noReturn,
            resolvedAbi);
    }

    private static bool TryReadMaxPrefix(IBinaryImage image, ulong address, int maxBytes, out ReadOnlyMemory<byte> bytes)
    {
        for (var size = maxBytes; size >= 1; size--)
        {
            if (image.TryReadBytes(address, size, out bytes))
            {
                return true;
            }
        }

        bytes = ReadOnlyMemory<byte>.Empty;
        return false;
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

    /// <summary>数据流状态：装着入口首参的寄存器（位图）、栈格（相对入口 sp 的位移）、当前 sp 相对入口的位移，以及栈地址是否已逃逸。</summary>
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

        var argMask = 1u << _abi.ArgumentRegisterIndex;
        var retMask = 1u << _abi.ReturnRegisterIndex;
        var states = new Dictionary<ulong, State>();
        var work = new Stack<ulong>();
        states[entry] = new State(argMask, ImmutableHashSet<long>.Empty, 0);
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
                    if ((state.Registers & retMask) == 0)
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
                    if ((state.Registers & argMask) == 0 || !Holds(target))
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

                    // caller-saved 寄存器被调用破坏；若栈地址已逃逸（如传入出参/局部指针），被调方可能改写栈槽，必须清空栈槽事实。
                    Flow(next, state with
                    {
                        Registers = state.Registers & ~_abi.CallerSavedMask,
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
                    if ((state.Registers & argMask) == 0 || !Holds(branch))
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

            if (Transfer(mnemonic, operands, state, _abi) is not { } after)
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
                // 若目标点已处于全空死状态，无需重复入栈消耗预算。
                if (existing.Registers == 0 && existing.Slots.IsEmpty)
                {
                    return;
                }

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

    private static State? Transfer(
        string mnemonic,
        ImmutableArray<Operand> operands,
        State state,
        FirstArgumentReturnAbi abi)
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
                var status = data[0];
                if (status.Class == RegisterClass.GeneralPurpose && status.Index is >= 0 and <= 30)
                {
                    registers &= ~(1u << status.Index);
                }

                dataStart = 1;
            }

            var slotWidth = abi.PointerWidthBits / 8;
            for (var index = dataStart; index < data.Count; index++)
            {
                var register = data[index];
                var wide = register.Class == RegisterClass.GeneralPurpose && register.Width == abi.PointerWidthBits;
                var widthBytes = Math.Max(register.Width / 8, 1);
                var dataOrdinal = index - dataStart;
                if (isStore)
                {
                    if (!onStack)
                    {
                        // 带变址的 SP 存储（如 `[sp, x2]`）、帧指针写（仅限 GP x29，排除 v29）或逃逸栈指针写：清空已追踪栈槽。
                        if (memory.Base is { Class: RegisterClass.StackPointer }
                            || (memory.Base is { Class: RegisterClass.GeneralPurpose } fp && fp.Index == abi.FramePointerIndex)
                            || state.StackEscaped)
                        {
                            slots = ImmutableHashSet<long>.Empty;
                        }

                        continue;
                    }

                    var slot = address + dataOrdinal * widthBytes;
                    var overlapBuilder = slots.ToBuilder();
                    foreach (var existing in slots)
                    {
                        if (existing < slot + widthBytes && existing + slotWidth > slot)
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
                    var slot = address + dataOrdinal * widthBytes;
                    registers = onStack && wide && isPureLoad && slots.Contains(slot)
                        ? registers | (1u << register.Index)
                        : registers & ~(1u << register.Index);
                }
            }

            if (onStack && (memory.WriteBack || memory.PostIndexed))
            {
                sp += memory.PostIndexed ? postAmount : memory.Displacement;
            }
            else if (memory.WriteBack || memory.PostIndexed)
            {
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
            return null;
        }

        if (destination.Class != RegisterClass.GeneralPurpose || destination.Index is < 0 or > 30)
        {
            return state;
        }

        var escaped = state.StackEscaped
            || (destination.Index != abi.FramePointerIndex
                && operands.Skip(1).Any(op => op.Register?.Class == RegisterClass.StackPointer));

        var cleared = state.Registers & ~(1u << destination.Index);
        if (destination.Width == abi.PointerWidthBits
            && TryGetCopySource(mnemonic, operands, abi.PointerWidthBits, out var source)
            && Bit(state.Registers, source))
        {
            return state with { Registers = cleared | (1u << destination.Index), StackEscaped = escaped };
        }

        return state with { Registers = cleared, StackEscaped = escaped };
    }

    private static bool TryGetCopySource(
        string mnemonic,
        ImmutableArray<Operand> operands,
        int pointerWidthBits,
        out Register source)
    {
        if (mnemonic == "mov"
            && operands.Length == 2
            && operands[1].Register is { Class: RegisterClass.GeneralPurpose } movSource
            && movSource.Width == pointerWidthBits)
        {
            source = movSource;
            return true;
        }

        if (mnemonic == "orr" && operands.Length == 3)
        {
            if (operands[1].Register is { IsZero: true }
                && operands[2].Register is { Class: RegisterClass.GeneralPurpose } orrRight
                && orrRight.Width == pointerWidthBits)
            {
                source = orrRight;
                return true;
            }

            if (operands[2].Register is { IsZero: true }
                && operands[1].Register is { Class: RegisterClass.GeneralPurpose } orrLeft
                && orrLeft.Width == pointerWidthBits)
            {
                source = orrLeft;
                return true;
            }
        }

        if (mnemonic is "add" or "sub"
            && operands.Length == 3
            && operands[1].Register is { Class: RegisterClass.GeneralPurpose } arithSource
            && arithSource.Width == pointerWidthBits
            && operands[2].Immediate is 0)
        {
            source = arithSource;
            return true;
        }

        source = null!;
        return false;
    }

    private static bool Bit(uint registers, Register register) =>
        register.Class == RegisterClass.GeneralPurpose
        && register.Index is >= 0 and <= 30
        && (registers & (1u << register.Index)) != 0;

    private static BinaryFunctionBounds? Containing(ImmutableArray<BinaryFunctionBounds> functions, ulong address)
    {
        var low = 0;
        var high = functions.Length - 1;
        while (low <= high)
        {
            var middle = (low + high) / 2;
            var bound = functions[middle];
            if (bound.Contains(address))
            {
                return bound;
            }

            if (address < bound.StartAddress)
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
