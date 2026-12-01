using System.Collections.Concurrent;
using Khymics.Decompiler.Binary;
using Khymics.Decompiler.Analysis;
using Khymics.Decompiler.Disassembly;

namespace Khymics.Decompiler.Pipeline;

/// <summary>
/// 按机器码判：被调函数经某个传参寄存器（x0–x8）收到的指针 p，它（连同它原样再交给的直接被调方）只碰 [p, p + 范围) 这一段。
///
/// 栈槽分析遇到「帧地址交给调用」只能把那颗对象往上一直算到下一个逃逸地址（被调方按它自己的类型读写，大小这里不知道），
/// 区间里本方法自己的溢出格因此都不提升。被调方实际碰到哪儿是它自己的机器码说了算：从入口顺着控制流走，带着「装着 p + 常数」的寄存器集合——
/// 经它们的立即数位移访存记下末端；<c>add / sub #imm</c>、<c>mov</c> 传下去；直接调用把它交出去时递归问被调方；
/// 写掉的寄存器拿走。指针被当值存起来、交给间接调用或跳转、按寄存器下标访问、做别的运算、往负位移读写，都说不清（null）。
/// <c>ret</c> 时 x0 / x1 还装着它：单看被调方分不出那是不是返回值（void 方法里 x0 留着什么都无所谓），记成「可能原样带回」，
/// 由调用方看这次调用的结果有没有人用再定。
/// 汇合处同一颗寄存器两边位移不同也说不清。只解码 A64 的寄存器与访存编码，与 Unity 版本无关；导入函数（PLT 桩）一律说不清。
/// </summary>
internal sealed class ElfPointerExtent(
    ElfImage image,
    Func<ulong, string?>? importName = null,
    int maximumInstructions = 4096)
{
    public static ElfPointerExtent ForImage(ElfImage image) =>
        new(image, ElfPltSymbols.FromImage(image).GetValueOrDefault);

    private const int MaximumDepth = 8;

    private readonly ElfImage _image = image ?? throw new ArgumentNullException(nameof(image));

    private readonly ConcurrentDictionary<(ulong Target, int Register), PointerExtent?> _answers = new();

    private static readonly bool s_trace = Environment.GetEnvironmentVariable("IL2CPP_TRACE_PTREXTENT") == "1";

    /// <summary><paramref name="register"/> 是传参寄存器名（<c>x0</c>–<c>x8</c>）；不是的、或说不清时为 null。</summary>
    public PointerExtent? Extent(ulong target, string register) =>
        register is { Length: 2 } && register[0] is 'x' or 'w' && register[1] is >= '0' and <= '8'
            ? Extent(target, register[1] - '0')
            : null;

    public PointerExtent? Extent(ulong target, int register) =>
        _answers.GetOrAdd((target, register), key =>
        {
            var why = s_trace ? new List<string>() : null;
            var answer = Scan(key.Target, key.Register, [], why);
            if (why is not null)
            {
                Console.Error.WriteLine($"[ptr-extent] 0x{key.Target:X} x{key.Register} → {(answer is { } known ? $"{known.Bytes}{(known.MayReturn ? $"（可能带回 x0+{known.InX0} x1+{known.InX1}）" : "")}" : "说不清")} {string.Join(" ", why.Take(4))}");
            }

            return answer;
        });

    private PointerExtent? Query(ulong target, int register, HashSet<(ulong, int)> active, List<string>? why)
    {
        if (_answers.TryGetValue((target, register), out var known))
        {
            return known;
        }

        if (active.Count >= MaximumDepth || !active.Add((target, register)))
        {
            why?.Add($"递归@0x{target:X}");
            return null;
        }

        var answer = Scan(target, register, active, why);
        active.Remove((target, register));
        _answers.TryAdd((target, register), answer);
        return answer;
    }

    private PointerExtent? Scan(ulong entry, int register, HashSet<(ulong, int)> active, List<string>? why)
    {
        if (importName?.Invoke(entry) is { } import)
        {
            why?.Add($"导入:{import}");
            return null;
        }

        active.Add((entry, register));
        try
        {
            long end = 0;
            long? inX0 = null;
            long? inX1 = null;
            var count = 0;
            var seen = new Dictionary<ulong, Dictionary<int, long>>();
            var pending = new Stack<(ulong Address, Dictionary<int, long> State)>();
            pending.Push((entry, new Dictionary<int, long> { [register] = 0 }));
            while (pending.TryPop(out var item))
            {
                var (address, state) = item;
                while (state.Count > 0)
                {
                    if (seen.TryGetValue(address, out var before))
                    {
                        // 汇合：两边都带着的寄存器位移要相同；只一边带着的照样带（可能是这颗指针就得按它算）。
                        var merged = new Dictionary<int, long>(before);
                        foreach (var (tracked, offset) in state)
                        {
                            if (merged.TryGetValue(tracked, out var other) && other != offset)
                            {
                                why?.Add($"位移不一致@0x{address:X}");
                                return null;
                            }

                            merged[tracked] = offset;
                        }

                        if (merged.Count == before.Count)
                        {
                            break;
                        }

                        state = merged;
                    }

                    seen[address] = new Dictionary<int, long>(state);
                    if (++count > maximumInstructions)
                    {
                        why?.Add("指令太多");
                        return null;
                    }

                    if (!_image.TryReadUInt32(address, out var word)
                        || Arm64RegisterAccess.Classify(word, address) is not { Flow: not Arm64RegisterFlow.Unknown } access)
                    {
                        why?.Add($"不认识@0x{address:X}");
                        return null;
                    }

                    if (!Step(word, access, state, ref end, ref inX0, ref inX1, active, why))
                    {
                        return null;
                    }

                    switch (access.Flow)
                    {
                        case Arm64RegisterFlow.Next:
                        case Arm64RegisterFlow.Call:
                            address += 4;
                            continue;
                        case Arm64RegisterFlow.ConditionalJump:
                            pending.Push((access.Target, new Dictionary<int, long>(state)));
                            address += 4;
                            continue;
                        case Arm64RegisterFlow.Jump:
                            address = access.Target;
                            continue;
                        case Arm64RegisterFlow.Return:
                        case Arm64RegisterFlow.Trap:
                            state.Clear();
                            continue;
                        default:
                            why?.Add($"间接跳转@0x{address:X}");
                            return null;
                    }
                }
            }

            return new PointerExtent(end, inX0, inX1);
        }
        finally
        {
            active.Remove((entry, register));
        }
    }

    /// <summary>
    /// 一条指令对「装着 p + 位移」的寄存器集合的作用。返回 false 表示说不清（指针逃出了可数的用法）。
    /// </summary>
    private bool Step(
        uint word,
        Arm64RegisterAccess access,
        Dictionary<int, long> state,
        ref long end,
        ref long? inX0,
        ref long? inX1,
        HashSet<(ulong, int)> active,
        List<string>? why)
    {
        var reads = TrackedReads(access.GeneralReads, state);
        if (Memory(word) is { } memory)
        {
            if (memory.Index)
            {
                if (state.ContainsKey(memory.Base))
                {
                    why?.Add("下标访问");
                    return false;
                }
            }
            else if (state.TryGetValue(memory.Base, out var baseOffset))
            {
                var at = baseOffset + (memory.PostIndex ? 0 : memory.Offset);
                if (at < 0)
                {
                    why?.Add("负位移");
                    return false;
                }

                end = Math.Max(end, at + memory.Size);
                if (memory.Writeback)
                {
                    state[memory.Base] = baseOffset + memory.Offset;
                }
            }

            // 指针本身被当数据存出去：别处可以经它访问，说不清。
            if (memory.Store && (state.ContainsKey(memory.Data) || memory.Data2 is { } second && state.ContainsKey(second)))
            {
                why?.Add("指针被存起来");
                return false;
            }

            foreach (var written in Bits(access.GeneralWrites))
            {
                if (!(memory.Writeback && written == memory.Base))
                {
                    state.Remove(written);
                }
            }

            return true;
        }

        if (AddSubImmediate(word) is { } arithmetic)
        {
            if (arithmetic.FlagsOnly)
            {
                return true;
            }

            if (state.TryGetValue(arithmetic.Source, out var sourceOffset))
            {
                state[arithmetic.Destination] = sourceOffset + arithmetic.Delta;
                return true;
            }

            state.Remove(arithmetic.Destination);
            return true;
        }

        if (MoveRegister(word) is var (destination, source))
        {
            if (state.TryGetValue(source, out var moved))
            {
                state[destination] = moved;
            }
            else
            {
                state.Remove(destination);
            }

            return true;
        }

        // 判空（cbz / cbnz）与只设标志的比较不碰内存。
        if (IsCompareOnly(word))
        {
            return true;
        }

        if (access.Flow == Arm64RegisterFlow.Call)
        {
            var comesBack = new Dictionary<int, long>();
            foreach (var (tracked, offset) in state.Where(pair => pair.Key <= 8).ToList())
            {
                if (offset < 0 || Query(access.Target, tracked, active, why) is not { } callee)
                {
                    why?.Add($"被调方说不清@0x{access.Target:X}");
                    return false;
                }

                end = Math.Max(end, offset + callee.Bytes);
                foreach (var (result, delta) in new[] { (0, callee.InX0), (1, callee.InX1) })
                {
                    if (delta is not { } moved)
                    {
                        continue;
                    }

                    if (comesBack.TryGetValue(result, out var other) && other != offset + moved)
                    {
                        why?.Add("几颗指针都可能带回");
                        return false;
                    }

                    comesBack[result] = offset + moved;
                }
            }

            // 调用方保存的寄存器在调用之后不作数了；被调方可能原样带回的在 x0 / x1 里接着算。
            foreach (var clobbered in state.Keys.Where(key => key <= 18 || key == 30).ToList())
            {
                state.Remove(clobbered);
            }

            foreach (var (result, offset) in comesBack)
            {
                state[result] = offset;
            }

            return true;
        }

        if (access.Flow == Arm64RegisterFlow.IndirectCall)
        {
            if (state.Keys.Any(key => key <= 8))
            {
                why?.Add("交给间接调用");
                return false;
            }

            foreach (var clobbered in state.Keys.Where(key => key <= 18 || key == 30).ToList())
            {
                state.Remove(clobbered);
            }

            return true;
        }

        if (access.Flow == Arm64RegisterFlow.Return && (state.ContainsKey(0) || state.ContainsKey(1)))
        {
            foreach (var (result, offset) in state.Where(pair => pair.Key <= 1))
            {
                ref var slot = ref result == 0 ? ref inX0 : ref inX1;
                if (slot is { } other && other != offset)
                {
                    why?.Add("各处带回的位移不一致");
                    return false;
                }

                slot = offset;
            }

            return true;
        }

        if (access.Flow == Arm64RegisterFlow.Jump && importName?.Invoke(access.Target) is not null && state.Count > 0)
        {
            why?.Add("尾调用导入");
            return false;
        }

        if (reads.Count > 0)
        {
            why?.Add($"别的用法 0x{word:X8}");
            return false;
        }

        foreach (var written in Bits(access.GeneralWrites))
        {
            state.Remove(written);
        }

        return true;
    }

    private static List<int> TrackedReads(uint reads, Dictionary<int, long> state) =>
        [.. Bits(reads).Where(state.ContainsKey)];

    private static IEnumerable<int> Bits(uint mask)
    {
        for (var index = 0; index < 31; index++)
        {
            if ((mask & (1u << index)) != 0)
            {
                yield return index;
            }
        }
    }

    private readonly record struct MemoryAccess(int Base, long Offset, int Size, bool Store, int Data, int? Data2, bool Writeback, bool PostIndex, bool Index);

    /// <summary>A64 的寄存器访存：无符号立即数、非缩放 / 前后变址、寄存器下标、成对。</summary>
    private static MemoryAccess? Memory(uint word)
    {
        var rn = (int)((word >> 5) & 0x1F);
        var rt = (int)(word & 0x1F);
        var size = (int)(word >> 30);
        var vector = ((word >> 26) & 1) != 0;
        var opc = (int)((word >> 22) & 3);
        // 无符号立即数位移：size 111 V 01 opc imm12 Rn Rt
        if ((word & 0x3B000000) == 0x39000000)
        {
            var (bytes, store) = ScalarAccess(size, vector, opc);
            if (bytes == 0)
            {
                return null;
            }

            var imm12 = (long)((word >> 10) & 0xFFF);
            return new MemoryAccess(rn, imm12 * bytes, bytes, store, vector ? -1 : rt, null, false, false, false);
        }

        // 非缩放立即数 / 前后变址 / 下标：size 111 V 00 opc ...
        if ((word & 0x3B000000) == 0x38000000)
        {
            var (bytes, store) = ScalarAccess(size, vector, opc);
            if (bytes == 0)
            {
                return null;
            }

            if ((word & 0x00200C00) == 0x00200800)
            {
                return new MemoryAccess(rn, 0, bytes, store, vector ? -1 : rt, null, false, false, true);
            }

            if ((word & 0x00200000) != 0)
            {
                return null;
            }

            var imm9 = (long)(((int)((word >> 12) & 0x1FF) << 23) >> 23);
            var mode = (word >> 10) & 3;
            return mode switch
            {
                0 or 2 => new MemoryAccess(rn, imm9, bytes, store, vector ? -1 : rt, null, false, false, false),
                1 => new MemoryAccess(rn, imm9, bytes, store, vector ? -1 : rt, null, true, true, false),
                _ => new MemoryAccess(rn, imm9, bytes, store, vector ? -1 : rt, null, true, false, false)
            };
        }

        // 成对：opc 101 V idx L imm7 Rt2 Rn Rt（idx 001 后变址、010 位移、011 前变址、000 不分配）
        if ((word & 0x38000000) == 0x28000000)
        {
            var index = (word >> 23) & 7;
            if (index is not (0 or 1 or 2 or 3))
            {
                return null;
            }

            var pairOpc = (int)(word >> 30);
            var bytes = vector
                ? pairOpc switch { 0 => 4, 1 => 8, 2 => 16, _ => 0 }
                : pairOpc switch { 0 => 4, 1 => 4, 2 => 8, _ => 0 };
            if (bytes == 0)
            {
                return null;
            }

            var load = ((word >> 22) & 1) != 0;
            var imm7 = (long)(((int)((word >> 15) & 0x7F) << 25) >> 25) * bytes;
            var rt2 = (int)((word >> 10) & 0x1F);
            return index switch
            {
                1 => new MemoryAccess(rn, imm7, bytes * 2, !load, vector ? -1 : rt, vector ? null : rt2, true, true, false),
                3 => new MemoryAccess(rn, imm7, bytes * 2, !load, vector ? -1 : rt, vector ? null : rt2, true, false, false),
                _ => new MemoryAccess(rn, imm7, bytes * 2, !load, vector ? -1 : rt, vector ? null : rt2, false, false, false)
            };
        }

        return null;
    }

    /// <summary>单寄存器访存的字节数与读写方向；预取等不访存的编码为 0。</summary>
    private static (int Bytes, bool Store) ScalarAccess(int size, bool vector, int opc)
    {
        if (vector)
        {
            var quad = size == 0 && (opc & 2) != 0;
            return (quad ? 16 : 1 << size, (opc & 1) == 0);
        }

        if (size == 3 && opc == 2)
        {
            return (0, false);
        }

        return (1 << size, opc == 0);
    }

    /// <summary><c>add / sub (s) Rd, Rn, #imm{, lsl #12}</c>；Rd 是 zr 的 adds / subs 是只设标志的比较。</summary>
    private static (int Destination, int Source, long Delta, bool FlagsOnly)? AddSubImmediate(uint word)
    {
        if ((word & 0x1F800000) != 0x11000000)
        {
            return null;
        }

        var subtract = ((word >> 30) & 1) != 0;
        var setsFlags = ((word >> 29) & 1) != 0;
        var shift = ((word >> 22) & 1) != 0 ? 12 : 0;
        var imm = (long)((word >> 10) & 0xFFF) << shift;
        var rd = (int)(word & 0x1F);
        var rn = (int)((word >> 5) & 0x1F);
        var is64 = (word >> 31) != 0;
        if (setsFlags && rd == 31)
        {
            return (rd, rn, 0, true);
        }

        // 32 位的地址运算把指针截断了：结果不再是这颗指针。
        return is64 ? (rd, rn, subtract ? -imm : imm, false) : (rd, 32, 0, false);
    }

    /// <summary><c>mov Xd, Xm</c>（orr Xd, xzr, Xm）。</summary>
    private static (int Destination, int Source)? MoveRegister(uint word) =>
        (word & 0xFFE0FFE0) == 0xAA0003E0
            ? ((int)(word & 0x1F), (int)((word >> 16) & 0x1F))
            : null;

    /// <summary>判空跳转（cbz / cbnz）与 Rd 为 zr 的 subs / adds（寄存器形）：只读值、不访存。</summary>
    private static bool IsCompareOnly(uint word) =>
        (word & 0x7E000000) == 0x34000000
        || (word & 0x5F20001F) == 0x4B00001F && ((word >> 29) & 1) != 0;
}
