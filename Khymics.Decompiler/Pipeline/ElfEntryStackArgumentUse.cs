using System.Collections.Concurrent;
using System.Collections.Immutable;
using Khymics.Decompiler.Binary;
using Khymics.Decompiler.Disassembly;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Pipeline;

/// <summary>
/// 按机器码判被调函数读不读它入口栈上的实参区（AAPCS64 的 NSAA 区，相对入口 sp 的 [offset, offset + size)）。
///
/// 从入口顺着控制流往下走，带着 sp 和「由 sp 算出来的寄存器」（帧指针 <c>mov x29, sp</c>、大帧里的公共基址 <c>add x8, sp, #0x1000</c>）
/// 相对入口 sp 的偏移；没由 sp 算出来的寄存器（省略帧指针的代码里 x29 也是）是普通指针，经它的访存不在本帧上。
/// 以这些寄存器为基址的读落进这一段就是读了；把指向入参区（偏移 ≥ 0）的地址算进寄存器也算读（取址交给调用、<c>memcpy</c> 的源）。
/// 派生寄存器拿去做别的运算（按下标算地址）说不清落在哪，也算读。
/// <c>bl</c> / <c>blr</c> 时 sp 已经低于入口（开了帧），被调方的入参区在本帧里，够不着这一段；sp 还在入口时被调方读的就是这一段，当读了。
/// 调用之后 x0–x18 不再是原来的值。<c>b</c> 接着往目标走（尾调用的被调方读的就是这一段）。抛异常从调用点进落地点：调用点落在
/// LSDA 的调用点区间里，就带着调用时的状态再从落地点走一遍。
/// 被调方已证不返回（<see cref="NoReturnAnalysis"/>）时调用之后没有下一条：编译器在那里不放收尾，紧跟着的是别的函数，不能接着走。
/// 走到 ABI 声明为不返回的导入（<c>__cxa_throw</c>、<c>abort</c>、<c>__stack_chk_fail</c>……）的 PLT 桩也到此为止：那几个函数的原型是 ABI 定的，
/// 实参全在寄存器里，不读栈传实参。
/// 间接跳转、sp 改成算不出的值、解不出的指令、指令看多了：都当读了。答案只在「哪条路都没读」时为 false。
///
/// 只按编码与 LSDA 判，不看 Unity 版本、方法名。
/// </summary>
internal sealed class ElfEntryStackArgumentUse(
    ElfImage image,
    IInstructionDecoder decoder,
    IExceptionRegionProvider? exceptionRegions,
    IReadOnlyDictionary<ulong, NoReturnProof>? noReturn = null,
    int maximumInstructions = 16384,
    Func<ulong, int?>? incomingStackSize = null) : IEntryStackArgumentUse
{
    private const int StackPointer = 31;

    /// <summary>一次解码多少条（按地址缓存；数据混在代码里时 capstone 在那里停下，下次从下一处再解）。</summary>
    private const int DecodeChunk = 32;

    private readonly ElfImage _image = image ?? throw new ArgumentNullException(nameof(image));
    private readonly IInstructionDecoder _decoder = decoder ?? throw new ArgumentNullException(nameof(decoder));
    private readonly ConcurrentDictionary<ulong, DecodedInstruction?> _instructions = new();
    private readonly ConcurrentDictionary<(ulong Target, int Offset, int Size), bool> _answers = new();

    /// <summary>IL2CPP_TRACE_STACKARGUSE=1：每个问到的入口打一行结果与原因。</summary>
    private static readonly bool s_trace = Environment.GetEnvironmentVariable("IL2CPP_TRACE_STACKARGUSE") == "1";

    /// <summary>
    /// 派生寄存器相对入口 sp 的偏移，闭区间。加减立即数是精确的（两端相等）；按位置位（<c>orr #m</c>，至多加 m）、
    /// 向下对齐（<c>and #~(2^k-1)</c>，至多减 2^k-1）只知道落在哪一段。
    /// </summary>
    private readonly record struct Span(long Lo, long Hi)
    {
        public Span Shift(long delta) => new(Lo + delta, Hi + delta);

        public override string ToString() => Lo == Hi ? Lo.ToString(System.Globalization.CultureInfo.InvariantCulture) : $"{Lo}..{Hi}";
    }

    /// <summary>
    /// 一条路上的状态：sp 相对入口 sp 的偏移（null 是说不清），和由 sp 算出来的通用寄存器（下标 → 偏移）。
    /// </summary>
    private sealed record State(long? Sp, ImmutableSortedDictionary<int, Span> Derived)
    {
        public string Key => $"{Sp}|{string.Join(",", Derived.Select(entry => $"{entry.Key}:{entry.Value}"))}";
    }

    public bool ReadsIncoming(ulong target, int offset, int size) =>
        offset < 0 || size <= 0 || _answers.GetOrAdd((target, offset, size), key =>
        {
            var reads = Scan(key.Target, key.Offset, key.Size, out var why);
            if (s_trace)
            {
                Console.Error.WriteLine($"[stack-arg-use] 0x{key.Target:X} [{key.Offset}, {key.Offset + key.Size}) 读={reads} {why}");
            }

            return reads;
        });

    private bool Scan(ulong entry, int offset, int size, out string why)
    {
        why = string.Empty;
        var entries = new List<ulong> { entry };
        var seen = new HashSet<(ulong, string)>();
        var pending = new Stack<(ulong Address, State State)>();
        pending.Push((entry, new State(0, ImmutableSortedDictionary<int, Span>.Empty)));
        var count = 0;
        while (pending.TryPop(out var path))
        {
            var (address, state) = path;
            while (true)
            {
                if (!seen.Add((address, state.Key)))
                {
                    break;
                }

                if (++count > maximumInstructions)
                {
                    why = "指令太多";
                    return true;
                }

                if (noReturn is not null && noReturn.TryGetValue(address, out var proof) && proof == NoReturnProof.AbiNoReturnImport)
                {
                    break;
                }

                if (Instruction(address) is not { RawWord: { } word } instruction)
                {
                    why = $"解不出@0x{address:X}";
                    return true;
                }

                var mnemonic = instruction.NormalizedMnemonic;
                var next = Memory(instruction) is { } memory
                    ? Access(instruction, mnemonic, memory, state, offset, size, out why)
                    : Arithmetic(instruction, mnemonic, word, state, out why);
                if (next is null)
                {
                    return true;
                }

                state = next;
                switch (mnemonic)
                {
                    case "ret" or "retaa" or "retab" or "brk" or "udf" or "hlt":
                        break;
                    case "b" when instruction.BranchTarget is { } target:
                        // sp 回到入口时跳出去的是尾调用：若目标的 AAPCS64 签名已证明其入栈实参区不超过 offset（例如全寄存器传参 = 0），
                        // 被调方绝不可能读取调用方入参区 [offset, offset + size)，这条尾调用路直接终止。
                        if (state.Sp == 0)
                        {
                            if (incomingStackSize?.Invoke(target) is { } targetStackBytes && targetStackBytes <= offset)
                            {
                                break;
                            }

                            entries.Add(target);
                        }

                        address = target;
                        continue;
                    case "bl" or "blr" or "blraa" or "blraaz" or "blrab" or "blrabz":
                        if (state.Sp is not < 0)
                        {
                            why = $"未开帧就调用@0x{address:X}";
                            return true;
                        }

                        // 调用把 x0–x18 换掉了（AAPCS64 调用方保存），被调方保存的还是原值。
                        state = state with { Derived = state.Derived.RemoveRange(state.Derived.Keys.Where(register => register <= 18)) };
                        foreach (var landingPad in LandingPads(entries, address))
                        {
                            pending.Push((landingPad, state));
                        }

                        if (noReturn is not null && mnemonic == "bl" && instruction.BranchTarget is { } callee && noReturn.ContainsKey(callee))
                        {
                            break;
                        }

                        address = instruction.NextAddress;
                        continue;
                    case "br" or "braa" or "braaz" or "brab" or "brabz":
                        why = $"间接跳转@0x{address:X}";
                        return true;
                    case "cbz" or "cbnz" or "tbz" or "tbnz" when instruction.BranchTarget is { } conditional:
                        pending.Push((conditional, state));
                        address = instruction.NextAddress;
                        continue;
                    case var branch when branch.StartsWith("b.", StringComparison.Ordinal) && instruction.BranchTarget is { } conditional:
                        pending.Push((conditional, state));
                        address = instruction.NextAddress;
                        continue;
                    case "b" or "cbz" or "cbnz" or "tbz" or "tbnz":
                        why = $"跳转目标不明@0x{address:X}";
                        return true;
                    default:
                        if (mnemonic.StartsWith("b.", StringComparison.Ordinal))
                        {
                            why = $"跳转目标不明@0x{address:X}";
                            return true;
                        }

                        address = instruction.NextAddress;
                        continue;
                }

                break;
            }
        }

        return false;
    }

    /// <summary>
    /// 访存：基址是 sp 或派生寄存器时按偏移判这次读落没落进这一段，回写更新基址；读进来的寄存器不再是派生的。
    /// 下标寄存器是派生的（按下标访问栈上的数组）说不清落在哪。
    /// </summary>
    private static State? Access(
        DecodedInstruction instruction,
        string mnemonic,
        (MemoryOperand Memory, long PostIncrement) memory,
        State state,
        int offset,
        int size,
        out string why)
    {
        why = string.Empty;
        var (operand, postIncrement) = memory;
        if (operand.Index is { } index && TryDerivation(index, state, out _))
        {
            why = $"栈地址作下标@0x{instruction.Address:X}";
            return null;
        }

        var load = IsLoad(mnemonic);
        if (operand.Base is { } baseRegister && TryDerivation(baseRegister, state, out var derivation))
        {
            if (derivation is not { } baseSpan)
            {
                why = $"基址偏移不明@0x{instruction.Address:X}";
                return null;
            }

            var address = operand.PostIndexed ? baseSpan : baseSpan.Shift(operand.Displacement);
            if (load)
            {
                var width = AccessSize(instruction, mnemonic);
                if (address.Lo < offset + size && offset < address.Hi + width)
                {
                    why = $"读@0x{instruction.Address:X} {instruction.Mnemonic} {instruction.OperandText}";
                    return null;
                }
            }

            if (operand.WriteBack || operand.PostIndexed)
            {
                state = Assign(state, baseRegister, baseSpan.Shift(operand.PostIndexed ? postIncrement : operand.Displacement));
            }
        }
        else if (operand.WriteBack || operand.PostIndexed)
        {
            // 普通指针回写：那颗寄存器还是普通指针。
        }

        // 读进来的寄存器（目的寄存器排在访存操作数前面）换成了内存里的值。
        if (load)
        {
            foreach (var destination in instruction.Operands.TakeWhile(item => item.Memory is null))
            {
                if (destination.Register is { } register)
                {
                    state = Forget(state, register);
                }
            }
        }

        return state;
    }

    /// <summary>
    /// 不访存的指令：<c>ADD/SUB (immediate)</c> 按编码算（含 <c>lsl #12</c>；<c>mov</c> 到 / 自 sp 是它的别名），源是 sp 或派生寄存器时
    /// 目的成了派生寄存器（指向入参区就是交出去了）；<c>mov xd, xs</c> 抄派生；别的指令读到 sp / 派生寄存器说不清，写到的寄存器不再派生，
    /// 写 sp 的让 sp 说不清。
    /// </summary>
    private static State? Arithmetic(DecodedInstruction instruction, string mnemonic, uint word, State state, out string why)
    {
        why = string.Empty;
        // ADD/SUB (immediate)，64 位、不置标志：sf=1, S=0, 位 28..23 = 100010；编码 31 在这里是 sp。
        if ((word & 0xBF800000) == 0x91000000)
        {
            var rd = (int)(word & 0x1F);
            var rn = (int)((word >> 5) & 0x1F);
            var amount = (long)((word >> 10) & 0xFFF) << ((word & (1u << 22)) != 0 ? 12 : 0);
            var delta = (word & (1u << 30)) != 0 ? -amount : amount;
            var source = rn == StackPointer
                ? state.Sp is { } sp ? new Span(sp, sp) : (Span?)null
                : state.Derived.TryGetValue(rn, out var derived) ? derived : null;
            var fromStack = rn == StackPointer || state.Derived.ContainsKey(rn);
            if (rd == StackPointer)
            {
                return state with { Sp = fromStack && source is { } known && known.Lo == known.Hi ? known.Lo + delta : null };
            }

            if (!fromStack)
            {
                return state with { Derived = state.Derived.Remove(rd) };
            }

            if (source is not { } origin)
            {
                why = $"sp 说不清时取栈地址@0x{instruction.Address:X}";
                return null;
            }

            var result = origin.Shift(delta);
            if (result.Hi >= 0)
            {
                why = $"入参区地址交出@0x{instruction.Address:X} {instruction.Mnemonic} {instruction.OperandText}";
                return null;
            }

            return state with { Derived = state.Derived.SetItem(rd, result) };
        }

        // 比较类、分支没有目的寄存器；存储已另走；其余数据处理指令第一个操作数是目的。
        var branch = IsBranch(mnemonic);
        var destination = branch || mnemonic is "cmp" or "cmn" or "tst" or "ccmp" or "ccmn" or "fcmp" or "fcmpe" or "fccmp" or "fccmpe"
            ? null
            : instruction.Operands.FirstOrDefault()?.Register;
        var sources = instruction.Operands.Skip(destination is null ? 0 : 1).Where(operand => operand.Register is not null).ToList();
        if (mnemonic == "mov" && destination is not null && sources.Count == 1 && TryDerivation(sources[0].Register!, state, out var copied))
        {
            if (copied is not { } value)
            {
                why = $"sp 说不清时取栈地址@0x{instruction.Address:X}";
                return null;
            }

            return Assign(state, destination, value);
        }

        if (mnemonic is "orr" or "and"
            && destination is { Class: RegisterClass.GeneralPurpose, Width: 64 }
            && instruction.Operands.Length == 3
            && instruction.Operands[1].Register is { } masked
            && instruction.Operands[2].Immediate is { } mask
            && TryDerivation(masked, state, out var bounded)
            && bounded is { } within)
        {
            // 置位至多把地址加 mask；清低 k 位（向下对齐）至多减 2^k-1。别的掩码说不清落在哪。
            var cleared = ~unchecked((ulong)mask);
            Span? moved = mnemonic == "orr"
                ? mask is >= 0 and < 1L << 32 ? new Span(within.Lo, within.Hi + mask) : null
                : (cleared & (cleared + 1)) == 0 && cleared < 1UL << 32 ? new Span(within.Lo - (long)cleared, within.Hi) : null;
            if (moved is { } landed)
            {
                if (landed.Hi >= 0)
                {
                    why = $"入参区地址交出@0x{instruction.Address:X} {instruction.Mnemonic} {instruction.OperandText}";
                    return null;
                }

                return Assign(state, destination, landed);
            }
        }

        if (mnemonic == "csel"
            && destination is { Class: RegisterClass.GeneralPurpose, Width: 64 }
            && sources.Count == 2)
        {
            // 二选一：结果是其中一个来源。派生的来源落在各自那段里，不派生的来源是普通指针：结果按派生来源的包络算。
            Span? hull = null;
            var known = true;
            foreach (var source in sources)
            {
                if (!TryDerivation(source.Register!, state, out var chosen))
                {
                    continue;
                }

                if (chosen is not { } one)
                {
                    known = false;
                    break;
                }

                hull = hull is { } so ? new Span(Math.Min(so.Lo, one.Lo), Math.Max(so.Hi, one.Hi)) : one;
            }

            if (known && hull is { } selected)
            {
                if (selected.Hi >= 0)
                {
                    why = $"入参区地址交出@0x{instruction.Address:X} {instruction.Mnemonic} {instruction.OperandText}";
                    return null;
                }

                return Assign(state, destination, selected);
            }
        }

        if (sources.Any(operand => TryDerivation(operand.Register!, state, out _)))
        {
            // 无条件分支、返回只是读寄存器跳走，不算用栈地址算东西。
            if (branch && mnemonic is not ("cbz" or "cbnz" or "tbz" or "tbnz"))
            {
                return state;
            }

            why = $"栈地址参与运算@0x{instruction.Address:X} {instruction.Mnemonic} {instruction.OperandText}";
            return null;
        }

        return destination is null ? state : Forget(state, destination);
    }

    private static bool IsBranch(string mnemonic) =>
        mnemonic is "b" or "bl" or "br" or "blr" or "cbz" or "cbnz" or "tbz" or "tbnz"
            or "braa" or "braaz" or "brab" or "brabz" or "blraa" or "blraaz" or "blrab" or "blrabz"
        || mnemonic.StartsWith("b.", StringComparison.Ordinal)
        || mnemonic.StartsWith("ret", StringComparison.Ordinal);

    /// <summary>寄存器是不是由 sp 算出来的；是则给出偏移（sp 本身说不清时偏移为 null）。</summary>
    private static bool TryDerivation(Register register, State state, out Span? offset)
    {
        if (register.Class == RegisterClass.StackPointer)
        {
            offset = state.Sp is { } sp ? new Span(sp, sp) : null;
            return true;
        }

        if (register is { Class: RegisterClass.GeneralPurpose, Index: >= 0 and < 31 } && state.Derived.TryGetValue(register.Index, out var derived))
        {
            offset = derived;
            return true;
        }

        offset = null;
        return false;
    }

    private static State Assign(State state, Register register, Span value) =>
        register.Class == RegisterClass.StackPointer
            ? state with { Sp = value.Lo == value.Hi ? value.Lo : null }
            : register is { Class: RegisterClass.GeneralPurpose, Index: >= 0 and < 31 }
                ? state with { Derived = state.Derived.SetItem(register.Index, value) }
                : state;

    /// <summary>寄存器被别的值盖掉：sp 说不清，通用寄存器不再派生。</summary>
    private static State Forget(State state, Register register) =>
        register.Class == RegisterClass.StackPointer
            ? state with { Sp = null }
            : register is { Class: RegisterClass.GeneralPurpose, Index: >= 0 and < 31 }
                ? state with { Derived = state.Derived.Remove(register.Index) }
                : state;

    /// <summary>访存操作数与后变址的增量（<c>[sp], #16</c> 的 16 在下一个立即数操作数上）。</summary>
    private static (MemoryOperand Memory, long PostIncrement)? Memory(DecodedInstruction instruction)
    {
        for (var index = 0; index < instruction.Operands.Length; index++)
        {
            if (instruction.Operands[index].Memory is not { } memory)
            {
                continue;
            }

            var increment = memory.PostIndexed
                && index + 1 < instruction.Operands.Length
                && instruction.Operands[index + 1].Immediate is { } value
                    ? value
                    : 0;
            return (memory, increment);
        }

        return null;
    }

    /// <summary>读内存的指令：各种 <c>ld*</c>（含原子读改写）；预取不是读值。</summary>
    private static bool IsLoad(string mnemonic) =>
        mnemonic.StartsWith("ld", StringComparison.Ordinal)
        || mnemonic.StartsWith("cas", StringComparison.Ordinal)
        || mnemonic.StartsWith("swp", StringComparison.Ordinal);

    /// <summary>访存字节数：成对的翻倍，多结构读按最宽（4 颗 q）算。</summary>
    private static int AccessSize(DecodedInstruction instruction, string mnemonic)
    {
        if (mnemonic.Length >= 3 && mnemonic[..3] is "ld1" or "ld2" or "ld3" or "ld4")
        {
            return 64;
        }

        var element = mnemonic switch
        {
            _ when mnemonic.Contains("rsb", StringComparison.Ordinal) => 1,
            _ when mnemonic.Contains("rsh", StringComparison.Ordinal) => 2,
            _ when mnemonic.Contains("rsw", StringComparison.Ordinal) || mnemonic == "ldpsw" => 4,
            _ when mnemonic.EndsWith('b') => 1,
            _ when mnemonic.EndsWith('h') => 2,
            _ => instruction.Operands.FirstOrDefault(operand => operand.Kind == OperandKind.Register)?.Register?.Width is > 0 and var bits
                ? Math.Max(1, bits / 8)
                : 16
        };
        var pair = mnemonic.StartsWith("ldp", StringComparison.Ordinal) || mnemonic.StartsWith("ldnp", StringComparison.Ordinal)
            || mnemonic.StartsWith("ldxp", StringComparison.Ordinal) || mnemonic.StartsWith("ldaxp", StringComparison.Ordinal);
        return pair ? element * 2 : element;
    }

    /// <summary>调用点落在哪些 LSDA 调用点区间里（本函数和尾调用跳去的函数的），给出那些区间的落地点。</summary>
    private IEnumerable<ulong> LandingPads(List<ulong> entries, ulong callSite)
    {
        if (exceptionRegions is null)
        {
            yield break;
        }

        foreach (var entry in entries)
        {
            if (!exceptionRegions.TryGetRegions(entry, out var regions))
            {
                continue;
            }

            foreach (var region in regions)
            {
                if (region.LandingPad != 0 && callSite >= region.Start && callSite - region.Start < region.Length)
                {
                    yield return region.LandingPad;
                }
            }
        }
    }

    private DecodedInstruction? Instruction(ulong address)
    {
        if (_instructions.TryGetValue(address, out var cached))
        {
            return cached;
        }

        var bytes = new List<byte>(DecodeChunk * 4);
        for (var index = 0; index < DecodeChunk; index++)
        {
            if (!_image.TryReadUInt32(address + (ulong)(index * 4), out var word))
            {
                break;
            }

            bytes.Add((byte)word);
            bytes.Add((byte)(word >> 8));
            bytes.Add((byte)(word >> 16));
            bytes.Add((byte)(word >> 24));
        }

        ImmutableArray<DecodedInstruction> decoded = bytes.Count == 0 ? [] : _decoder.Decode(bytes.ToArray(), address).Instructions;
        foreach (var instruction in decoded)
        {
            _instructions.TryAdd(instruction.Address, instruction);
        }

        return _instructions.GetOrAdd(address, (DecodedInstruction?)null);
    }
}
