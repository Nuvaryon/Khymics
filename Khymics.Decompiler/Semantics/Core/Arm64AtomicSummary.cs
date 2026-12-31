using System.Collections.Immutable;
using Khymics.Decompiler.Binary;

namespace Khymics.Decompiler.Semantics;

/// <summary>按实参来源、原子位置、读写宽度和旧值归纳 ARM64 原子函数。不同实现路径必须具有同一摘要。</summary>
internal sealed class Arm64AtomicSummary(
    IBinaryImage image, IReadOnlyDictionary<ulong, ulong> ends, IReadOnlyDictionary<ulong, int> gcMarks)
{
    internal readonly record struct Effect(int Location, int Value, int Expected, int Width, bool MarksReference = false)
    {
        public RuntimeOperation Operation => Expected < 0 ? RuntimeOperation.Exchange : RuntimeOperation.CompareExchange;
        public ImmutableArray<int> Arguments => Expected < 0 ? [Location, Value] : [Location, Value, Expected];

        internal bool Valid => Location is >= 0 and < 8 && Value is >= 0 and < 8 && Location != Value
            && (Expected == None || Expected is >= 0 and < 8 && Expected != Location && Expected != Value);
    }

    private const int None = -1, Old = -2, Page = -3, Flag = -4, Status = -5, Zero = -6, NonZero = -7;
    private readonly record struct Origin(int Id, int Bytes = 8)
    {
        public int Read(int width) => width <= Bytes ? Id : None;
    }

    private sealed class State
    {
        public Origin[] Registers = Enumerable.Range(0, 32).Select(i => new Origin(i == 31 ? Zero : i)).ToArray();
        public Dictionary<int, Origin> Stack = [];
        public int Sp;
        public Effect? Result;
        public (int Left, int Right, int Width)? Comparison;
        public bool? Matched;

        public State Fork() => new()
        {
            Registers = (Origin[])Registers.Clone(), Stack = new(Stack), Sp = Sp, Result = Result,
            Comparison = Comparison, Matched = Matched
        };

        public bool IsOld(int id) => id == Old || Matched == true && id == Result?.Expected;

        public bool ReturnsOld => Result is { Valid: true } e && IsOld(Registers[0].Read(e.Width)) && Sp == 0
            && Enumerable.Range(19, 12).All(i => Registers[i] == new Origin(i));

        public bool? Equal(int a, int b, int width)
        {
            if (a == Zero && b == Zero)
                return true;
            if (a == Zero && b == NonZero || b == Zero && a == NonZero)
                return false;
            if (Result is { } e && e.Width == width && (a == Old && b == e.Expected || b == Old && a == e.Expected))
                return Matched;
            return null;
        }

        public void Clobber()
        {
            Array.Fill(Registers, new Origin(None), 0, 19);
            Registers[30] = new(None);
            Comparison = null;
        }
    }

    private readonly Dictionary<ulong, Effect?> _cache = [];
    private readonly HashSet<ulong> _active = [];

    internal Effect? Analyze(ulong entry)
    {
        if (_cache.TryGetValue(entry, out var cached))
            return cached;
        if (entry > ulong.MaxValue - 256 || _active.Count >= 8 || !_active.Add(entry))
            return null;
        try
        {
            var limit = Math.Min(entry + 256, ends.GetValueOrDefault(entry, ulong.MaxValue));
            var budget = 128;
            return _cache[entry] = Walk(entry, limit, new State(), ref budget);
        }
        finally
        {
            _active.Remove(entry);
        }
    }

    private Effect? Walk(ulong pc, ulong limit, State state, ref int budget)
    {
        var regs = state.Registers;
        ulong retry = 0, mismatch = 0;
        State? unequal = null;
        int baseReg = -1, expectedReg = -1;
        int location = None, expected = None, access = 0, status = -1;
        for (; pc < limit && limit - pc >= 4 && --budget >= 0; pc += 4)
        {
            if (!image.TryReadUInt32(pc, out var w))
                return null;
            int d = (int)(w & 31), n = (int)(w >> 5 & 31), m = (int)(w >> 16 & 31);
            // 原子访存的 size 取 bit 30，整型运算的 sf 取 bit 31。
            bool memory = (w & 0x0A000000u) == 0x08000000u;
            int width = (w & (memory ? 0x40000000u : 0x80000000u)) == 0 ? 4 : 8;
            ulong branch = unchecked(pc + (ulong)(((int)(w << 8) >> 13) * 4));
            if (w == 0xD65F03C0u)
                return baseReg < 0 && state.ReturnsOld ? state.Result : null;
            if (w is 0xD503201Fu or 0xD5033BBFu or 0xD5033FBFu || (w & 0xFFFFFF3Fu) == 0xD503241Fu)
                continue; // nop, dmb, bti
            if (baseReg < 0 && state.Result != null)
            {
                if ((w & 0xFFFFF0FFu) == 0xD503305Fu && state.Matched == false)
                    continue; // clrex on a failed comparison
                if ((w & 0x7F800000u) == 0x52800000u && d != 31 && (w & 0x00600000u) == 0)
                {
                    regs[d] = new((w & 0x001FFFE0u) == 0 ? Zero : NonZero, width);
                    continue;
                }
                if ((w & 0x7FFFFC1Fu) == 0x7100001Fu && n != 31)
                {
                    state.Comparison = (regs[n].Read(width), Zero, width);
                    continue;
                }
            }
            if (baseReg < 0 && (w & 0x7FE0FFE0u) == 0x2A0003E0u && d != 31)
            {
                regs[d] = new(regs[m].Id, Math.Min(regs[m].Bytes, width));
                continue;
            }
            if (status < 0 && mismatch == 0 && (w & 0x7FE0FC1Fu) == 0x6B00001Fu)
            {
                expectedReg = regs[n].Id == Old ? m : n;
                state.Comparison = (regs[n].Read(width), regs[m].Read(width), width);
                continue;
            }
            if (baseReg >= 0)
            {
                if ((w & 0xFF00001Fu) == 0x54000001u && status < 0 && mismatch == 0 && branch > pc && branch < limit
                    && state.Comparison is var (a, b, size) && size == access && (a == Old || b == Old))
                {
                    expected = a == Old ? b : a;
                    if (expected < 0 || expected >= 8)
                        return null;
                    mismatch = branch;
                    unequal = state.Fork();
                    continue;
                }
                if ((w & 0xBFE07C00u) == 0x88007C00u && status < 0 && width == access
                    && regs[n].Read(8) == location && m != 31 && m != n && m != d
                    && m != baseReg && m != expectedReg && regs[m].Id != Old)
                {
                    state.Result = new Effect(location, regs[d].Read(width), expected, access);
                    regs[m] = new(Status, 4);
                    status = m;
                    continue;
                }
                if ((w & 0xFF000000u) != 0x35000000u || d != status || regs[d].Id != Status
                    || branch != retry || mismatch != 0 && mismatch <= pc)
                    return null;
                // 两条边分别证明返回值。比较失败的路径没有执行 stxr，不能继承它写出的状态。
                regs[d] = new(Zero, 4);
                if (unequal != null)
                {
                    unequal.Result = state.Result;
                    unequal.Matched = false;
                    state.Matched = true;
                    var failed = Walk(mismatch, limit, unequal, ref budget);
                    return failed != null && Walk(pc + 4, limit, state, ref budget) == failed ? failed : null;
                }
                // 重试路径只改写旧值和状态寄存器，二者均不得覆盖下一轮的输入。
                baseReg = -1;
                status = -1;
                mismatch = 0;
                state.Comparison = null;
                continue;
            }
            if (state.Result == null && (w & 0xBFFF7C00u) == 0x885F7C00u && d != 31 && d != n)
            {
                baseReg = n;
                expectedReg = -1;
                location = regs[n].Read(8);
                access = width;
                retry = pc;
                regs[d] = new(Old, width);
                state.Comparison = null;
                continue;
            }
            var cas = (w & 0xBFA07C00u) == 0x88A07C00u;
            if (state.Result == null && (cas || (w & 0xBF20FC00u) == 0xB8208000u))
            {
                int output = cas ? m : d;
                if (output == 31)
                    return null;
                state.Result = new Effect(regs[n].Read(8), regs[cas ? d : m].Read(width), cas ? regs[m].Read(width) : None, width);
                regs[output] = new(Old, width);
                continue;
            }
            if ((w & 0x9F000000u) == 0x90000000u && d != 31)
            {
                regs[d] = new(Page);
                continue;
            }
            if ((w & 0xFFC00000u) == 0x39400000u && regs[n].Id == Page && d != 31)
            {
                regs[d] = new(Flag, 4);
                continue;
            }
            if ((w & 0xFE000000u) == 0x34000000u && regs[d].Id == Flag && branch > pc && branch < limit)
            {
                var alternative = Walk(branch, limit, state.Fork(), ref budget);
                return alternative != null && Walk(pc + 4, limit, state, ref budget) == alternative ? alternative : null;
            }
            if ((w & 0x7C000000u) == 0x14000000u)
            {
                var target = unchecked(pc + (ulong)(((int)(w << 6) >> 6) * 4));
                if (state.Result is { } effect)
                {
                    if ((w >> 31) == 0)
                        return target > pc && target < limit ? Walk(target, limit, state, ref budget) : null;
                    if (effect.MarksReference || effect.Width != 8 || !MarksLocation(target, effect.Location, regs))
                        return null;
                    state.Result = effect with { MarksReference = true };
                    state.Clobber();
                    continue;
                }
                if (Analyze(target) is not { } inner)
                    return null;
                state.Result = new Effect(regs[inner.Location].Read(8), regs[inner.Value].Read(inner.Width),
                    inner.Expected < 0 ? None : regs[inner.Expected].Read(inner.Width), inner.Width, inner.MarksReference);
                if ((w >> 31) != 0)
                    state.Clobber();
                regs[0] = new(Old, inner.Width);
                if ((w >> 31) == 0)
                    return state.ReturnsOld ? state.Result : null;
                continue;
            }
            // csel EQ/NE 的相等边可在相等的两个值间替换，不相等边必须仍返回旧值。
            if ((w & 0x7FE0EC00u) == 0x1A800000u && d != 31 && state.Result is { Width: var bytes }
                && width == bytes && state.Comparison is var (left, right, compared))
            {
                bool eq = (w & 0x1000) == 0;
                if (state.Equal(left, right, compared) is { } equal)
                {
                    regs[d] = new(regs[eq == equal ? n : m].Read(width), width);
                    continue;
                }
                var selected = regs[eq ? n : m].Read(width);
                if (compared != bytes || regs[eq ? m : n].Read(width) != Old || selected == None
                    || !(left == Old && right == selected || right == Old && left == selected))
                    return null;
                regs[d] = new(Old, width);
                continue;
            }
            if (!TransferStack(w, state, d, n))
                return null;
        }
        return null;
    }

    private bool MarksLocation(ulong address, int location, Origin[] registers)
    {
        for (var hops = 0; hops < 8; hops++)
        {
            if (gcMarks.TryGetValue(address, out var index))
                return index is >= 0 and < 8 && registers[index].Read(8) == location;
            if (!image.TryReadUInt32(address, out var branch) || (branch >> 26) != 0b000101)
                break;
            address = unchecked(address + (ulong)((int)(branch << 6) >> 4));
        }
        return false;
    }

    private static bool TransferStack(uint w, State s, int first, int basis)
    {
        if (basis != 31)
            return false;

        // sub sp, sp, #imm12 / add sp, sp, #imm12（无移位且目标也是 sp）
        if ((w & 0xFFC003FFu) is 0xD10003FFu or 0x910003FFu)
        {
            var imm = (int)((w >> 10) & 0xFFFu);
            if (imm <= 0 || (imm & 15) != 0)
                return false;
            if ((w & 0x40000000u) != 0)
            {
                s.Sp -= imm;
                return true;
            }

            for (var off = s.Sp; off < s.Sp + imm; off += 8)
                s.Stack.Remove(off);
            s.Sp += imm;
            return s.Sp <= 0;
        }

        // 单寄存器 64 位栈存取：pre-index STR (0xF8000C00) / post-index LDR (0xF8400400)
        if ((w & 0xFFE00C00u) is 0xF8000C00u or 0xF8400400u)
        {
            if (first == 31)
                return false;
            var imm9 = ((int)(w << 11) >> 23);
            if ((imm9 & 15) != 0)
                return false;
            if ((w & 0x00400000u) == 0)
            {
                if (imm9 >= 0)
                    return false;
                s.Sp += imm9;
                s.Stack[s.Sp] = s.Registers[first];
                return true;
            }

            if (imm9 <= 0 || !s.Stack.Remove(s.Sp, out var singlePopped))
                return false;
            s.Sp += imm9;
            s.Registers[first] = singlePopped;
            for (var off = s.Sp - imm9 + 8; off < s.Sp; off += 8)
                s.Stack.Remove(off);
            return s.Sp <= 0;
        }

        // 单寄存器 64 位无符号偏移栈存取：STR Xt, [sp, #uimm] (0xF9000000) / LDR Xt, [sp, #uimm] (0xF9400000)
        if ((w & 0xFFC00000u) is 0xF9000000u or 0xF9400000u)
        {
            if (first == 31)
                return false;
            var byteOff = (int)((w >> 10) & 0xFFFu) * 8;
            if (s.Sp + byteOff >= 0)
                return false;
            if ((w & 0x00400000u) == 0)
            {
                s.Stack[s.Sp + byteOff] = s.Registers[first];
                return true;
            }

            if (!s.Stack.TryGetValue(s.Sp + byteOff, out var loaded))
                return false;
            s.Registers[first] = loaded;
            return true;
        }

        // 成对 64 位栈存取：signed-offset (0xA9000000 / 0xA9400000) 与 pre/post-index (0xA9800000 / 0xA8C00000)
        var pairOp = w & 0xFFC00000u;
        if (pairOp is not (0xA9800000u or 0xA8C00000u or 0xA9000000u or 0xA9400000u))
            return false;
        var second = (int)(w >> 10 & 31);
        int offset = ((int)(w << 10) >> 25) * 8;
        if (first == second || first == 31 || second == 31)
            return false;
        if (pairOp is 0xA9000000u or 0xA9400000u)
        {
            if ((offset & 7) != 0 || s.Sp + offset + 8 >= 0)
                return false;
            if ((w & 0x400000u) == 0)
            {
                s.Stack[s.Sp + offset] = s.Registers[first];
                s.Stack[s.Sp + offset + 8] = s.Registers[second];
                return true;
            }

            if (!s.Stack.TryGetValue(s.Sp + offset, out var sa) || !s.Stack.TryGetValue(s.Sp + offset + 8, out var sb))
                return false;
            s.Registers[first] = sa;
            s.Registers[second] = sb;
            return true;
        }

        if (offset % 16 != 0)
            return false;
        if ((w & 0x400000u) == 0)
        {
            if (offset >= 0)
                return false;
            s.Sp += offset;
            s.Stack[s.Sp] = s.Registers[first];
            s.Stack[s.Sp + 8] = s.Registers[second];
            return true;
        }
        if (offset <= 0 || !s.Stack.Remove(s.Sp, out var a) || !s.Stack.Remove(s.Sp + 8, out var b))
            return false;
        s.Sp += offset;
        s.Registers[first] = a;
        s.Registers[second] = b;
        return s.Sp <= 0;
    }
}
