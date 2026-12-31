using System.Collections.Immutable;
using Khymics.Decompiler.Binary;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 一个小函数入口起的直线轨迹：只沿着不分叉的指令往下走，记下每次 <c>bl</c> / 尾跳 <c>b</c> 的目标与当时
/// 各实参寄存器里装的是什么（原实参第几个、常量地址、零、别的），走到 <c>ret</c>、条件分支、间接跳转或
/// 超出长度就停。
///
/// il2cpp 的 codegen helper 编译出来几乎都是这种形状——<c>b Object::New</c> 的蹦床、
/// <c>str x30; bl X; ldr x30; ret</c> 的包装、<c>mov x0, x1; b X</c> 的换参、
/// <c>bl GetNullReferenceException; mov x1, xzr; bl Exception::Raise</c> 的不返回抛出。
/// 这里只解码这些形状用到的少数编码，别的都算 <see cref="Opaque"/>，宁可少认也不乱认。
/// 与 Unity 版本无关：AArch64 编码是固定的。
/// </summary>
public sealed class HelperBodyTrace
{
    /// <summary>寄存器里装的东西。</summary>
    public abstract record Source
    {
        /// <summary>函数入口时第 <paramref name="Index"/> 个整数实参寄存器（x0..x7）的值。</summary>
        public sealed record Argument(int Index) : Source;

        /// <summary>常量地址（<c>adrp + add</c>），多半是字串。</summary>
        public sealed record Address(ulong Value) : Source;

        public sealed record Zero : Source;

        internal sealed record Result(int CallIndex) : Source;

        public sealed record Unknown : Source;
    }

    /// <summary>一次调用或尾跳：目标与当时 x0..x7 的来源。</summary>
    public sealed record CallSite(ulong Target, ImmutableArray<Source> Arguments, bool IsTail)
    {
        /// <summary>调用之前唯一的指针写入，目标与值均来自入口参数。</summary>
        internal (int Location, int Value)? PointerStore { get; init; }
    }

    /// <summary>入口地址。</summary>
    public ulong Entry { get; }

    /// <summary>按顺序遇到的 <c>bl</c>（含最后一次尾跳，若有）。</summary>
    public ImmutableArray<CallSite> Calls { get; }

    /// <summary>尾跳目标（<c>b X</c>），没有则 null。</summary>
    public ulong? TailTarget { get; }

    /// <summary>直线走到了 <c>ret</c>。</summary>
    public bool Returns { get; }

    /// <summary>遇到条件分支 / 间接跳转 / 不认识的指令而停下，之后的形状不知道。</summary>
    public bool Opaque { get; }

    /// <summary>直线里有向 <c>[x0]</c> 或 <c>[x0, #imm]</c> 的存数（<c>GenericStore</c> 那种 <c>str x1, [x0]</c>）。</summary>
    public bool StoresThroughFirstArgument { get; }

    /// <summary>走到头时 x0 的来源（用于 <c>ret</c> 前 <c>mov x0, x19</c> 一类的传回）。</summary>
    public Source ResultSource { get; }

    /// <summary>不返回：最后一次 bl 之后没有 ret 也没有尾跳（下一条已是别的函数）。只有 Opaque 为 false 时有意义。</summary>
    public bool EndsAfterCall => !Returns && TailTarget is null && !Opaque && Calls.Length > 0;

    /// <summary>
    /// 体只有内存屏障（<c>dmb</c> / <c>dsb</c> / <c>isb</c>）和 <c>ret</c>（可带 paciasp / autiasp / nop）：
    /// <c>il2cpp_codegen_memory_barrier()</c> 编译出来就是 <c>dmb ish; ret</c>，不带任何别的指令。
    /// </summary>
    public bool IsBarrierOnly { get; }

    private HelperBodyTrace(
        ulong entry,
        ImmutableArray<CallSite> calls,
        ulong? tailTarget,
        bool returns,
        bool opaque,
        bool storesThroughFirstArgument,
        Source resultSource,
        bool barrierOnly = false)
    {
        Entry = entry;
        Calls = calls;
        TailTarget = tailTarget;
        Returns = returns;
        Opaque = opaque;
        StoresThroughFirstArgument = storesThroughFirstArgument;
        ResultSource = resultSource;
        IsBarrierOnly = barrierOnly;
    }

    /// <param name="end">函数结束地址（.eh_frame / 符号表给的边界）；走到这里就算掉出函数尾，不算 Opaque。</param>
    /// <param name="maximumInstructions">没有边界时最多看多少条。</param>
    /// <param name="noReturn">
    /// 已知不返回的调用目标（认出的抛出 helper、_Unwind_Resume）。给了它：直线走到对这样一个目标的 <c>bl</c> 就收尾——之后的指令
    /// 是落地点或别的路径（<c>RaiseInvalidCastException</c> 先拼消息串、<c>bl Raise</c> 之后是 std::string 析构的落地点）；
    /// 途中不认识的普通运算 / 访存（<c>orr</c>、<c>tst</c>、<c>csel</c>……不改控制流）只把寄存器全打成不知道、接着走。
    /// 这样走下去没落到不返回的调用上，就照旧交出在第一条不认识的指令处停下的轨迹。
    /// </param>
    public static HelperBodyTrace Read(IBinaryImage image, ulong entry, ulong? end = null, int maximumInstructions = 24, Func<ulong, bool>? noReturn = null) =>
        ReadCore(image, entry, end, maximumInstructions, noReturn, null);

    // 调用点的常量可以证明条件分支，但不能成为同一入口的全局语义。
    // 只允许函数内的栈帧访问，记录每个返回值的生产者。调用本身的副作用由调用方验证。
    internal static HelperBodyTrace ReadForCall(IBinaryImage image, ulong entry, ulong end, Func<int, ulong?> argument) =>
        ReadCore(image, entry, end, 64, null, argument);

    private static HelperBodyTrace ReadCore(IBinaryImage image, ulong entry, ulong? end, int maximumInstructions,
        Func<ulong, bool>? noReturn, Func<int, ulong?>? argument)
    {
        ArgumentNullException.ThrowIfNull(image);
        if (image.Architecture != BinaryArchitecture.AArch64)
        {
            return new HelperBodyTrace(entry, [], null, returns: false, opaque: true, storesThroughFirstArgument: false, new Source.Unknown());
        }

        var frame = argument is null ? null : new SavedFrame();
        var registers = new Source[32];
        for (var index = 0; index < registers.Length; index++)
        {
            registers[index] = index < 8
                ? argument?.Invoke(index) switch
                {
                    0 => new Source.Zero(),
                    { } value => new Source.Address(value),
                    _ => new Source.Argument(index)
                }
                : new Source.Unknown();
        }

        var calls = ImmutableArray.CreateBuilder<CallSite>();
        var stores = false;
        var storeCount = 0;
        (int Location, int Value)? pointerStore = null;
        var barriers = 0;
        var substantive = 0;
        var address = entry;
        var limit = end is { } bound && bound > entry ? Math.Min(maximumInstructions * 4L, (long)(bound - entry)) / 4 : maximumInstructions;
        // 放宽走过不认识的指令之后，没落到不返回的调用上时交的就是它：第一条不认识的指令处严格直线停下的样子。
        HelperBodyTrace? strict = null;
        HelperBodyTrace Finish(HelperBodyTrace reached) => strict ?? reached;
        HelperBodyTrace Incomplete() => new(entry, calls.ToImmutable(), null, false, true, stores, registers[0]);
        for (var count = 0; count < limit; count++, address += 4)
        {
            if (frame is not null && (address < entry || end is null || address >= end || end - address < 4))
                return Incomplete();
            if (!image.TryReadUInt32(address, out var word))
            {
                return Finish(new HelperBodyTrace(entry, calls.ToImmutable(), null, false, true, stores, registers[0]));
            }

            if (word == 0xD65F03C0)
            {
                if (frame is { Balanced: false }) return Incomplete();
                // ret
                return Finish(new HelperBodyTrace(
                    entry,
                    calls.ToImmutable(),
                    null,
                    true,
                    false,
                    stores,
                    registers[0],
                    barrierOnly: barriers > 0 && substantive == 0));
            }

            if (IsBarrier(word))
            {
                if (frame is not null) return Incomplete();
                barriers++;
                continue;
            }

            if (!IsPaciasp(word) && !IsAutiasp(word) && !IsNop(word))
            {
                substantive++;
            }

            if (frame is not null && (word & 0x7E000000u) == 0x34000000u)
            {
                // CBZ / CBNZ，32 位比较只读低半字。
                var tested = (int)(word & 31);
                var testedValue = tested == 31 ? 0UL : registers[tested] switch
                {
                    Source.Zero => 0UL,
                    Source.Address constant => constant.Value,
                    _ => (ulong?)null
                };
                if (testedValue is null) return Incomplete();
                var zero = (word >> 31 == 0 ? (uint)testedValue.Value : testedValue.Value) == 0;
                if (zero == ((word & 0x01000000) == 0))
                {
                    var delta = ((int)(word << 8) >> 13) * 4;
                    if (delta <= 0 || (ulong)delta >= end - address) return Incomplete();
                    address += (ulong)delta - 4;
                }
                continue;
            }

            if (TryBranch(word, address, out var target, out var link))
            {
                if (frame is not null && !link && target >= entry && target < end)
                {
                    if (target <= address) return Incomplete();
                    address = target - 4;
                    continue;
                }
                var site = new CallSite(target, registers.Take(8).ToImmutableArray(), !link)
                {
                    PointerStore = storeCount == 1 ? pointerStore : null
                };
                calls.Add(site);
                if (!link)
                {
                    if (frame is { Balanced: false }) return Incomplete();
                    return Finish(new HelperBodyTrace(entry, calls.ToImmutable(), target, false, false, stores, registers[0]));
                }

                if (noReturn?.Invoke(target) == true)
                {
                    return new HelperBodyTrace(entry, calls.ToImmutable(), null, false, false, stores, registers[0]);
                }

                // 调用返回后 x0 是结果，其余 caller-saved 不再可信。
                for (var index = 0; index < 18; index++)
                {
                    registers[index] = new Source.Unknown();
                }

                if (frame is not null)
                {
                    frame.Written(30);
                    registers[0] = new Source.Result(calls.Count - 1);
                    registers[18] = registers[30] = new Source.Unknown();
                }
                continue;
            }

            if (TryMovRegister(word, out var rd, out var rm))
            {
                if (frame is not null)
                {
                    if (word >> 31 == 0 && rm != 31 || rd == 31) return Incomplete();
                    frame.Written(rd);
                }
                registers[rd] = rm == 31 ? new Source.Zero() : registers[rm];
                continue;
            }

            if (TryAdrp(word, address, out rd, out var page))
            {
                frame?.Written(rd);
                registers[rd] = new Source.Address(page);
                continue;
            }

            if (TryAddImmediate(word, out rd, out var rn, out var immediate))
            {
                if (frame is not null && (rd == 31 || rn == 31 && rd != 29)) return Incomplete();
                frame?.Written(rd);
                registers[rd] = registers[rn] is Source.Address { Value: var basis }
                    ? new Source.Address(basis + immediate)
                    : new Source.Unknown();
                continue;
            }

            if (IsStackSave(word) || IsStackRestore(word) || IsPaciasp(word) || IsAutiasp(word) || IsNop(word))
            {
                if (frame is not null && !IsNop(word) && !frame.Transfer(word, registers))
                    return Incomplete();
                continue;
            }

            if (TryStoreThroughRegister(word, out var baseRegister))
            {
                if (frame is not null) return Incomplete();
                storeCount++;
                if ((word & 0xFFFFFC00u) == 0xF9000000u
                    && registers[baseRegister] is Source.Argument destination
                    && registers[word & 31] is Source.Argument stored)
                    pointerStore = (destination.Index, stored.Index);
                if (baseRegister == 0)
                {
                    stores = true;
                }

                continue;
            }

            if (TryMovImmediate(word, out rd, out var value))
            {
                frame?.Written(rd);
                registers[rd] = value == 0 ? new Source.Zero() : new Source.Unknown();
                continue;
            }

            if (frame is not null) return Incomplete();

            if (TrySubImmediate(word, out rd))
            {
                if (rd < 31)
                {
                    registers[rd] = new Source.Unknown();
                }

                continue;
            }

            if (TryLoadInto(word, out rd))
            {
                registers[rd] = new Source.Unknown();
                continue;
            }

            // 条件分支、间接跳转、比较、别的运算：直线到此为止。
            var stopped = new HelperBodyTrace(entry, calls.ToImmutable(), null, false, true, stores, registers[0]);
            if (noReturn is null || StopsLooseTrace(word))
            {
                return Finish(stopped);
            }

            strict ??= stopped;
            Array.Fill(registers, new Source.Unknown());
        }

        // 走到函数边界：最后一条若是 bl，就是编译器给不返回调用留的收尾；没有边界信息只是看够了长度，形状不知道。
        var fellOffEnd = frame is null && end is { } known && address >= known;
        return Finish(new HelperBodyTrace(entry, calls.ToImmutable(), null, false, !fellOffEnd, stores, registers[0]));
    }

    private sealed class SavedFrame
    {
        private readonly Dictionary<int, int> _slots = [];
        private int _sp;
        private uint _written;

        internal bool Balanced => _sp == 0 && _written == 0 && _slots.Count == 0;
        internal void Written(int index)
        {
            if (index is >= 19 and <= 30) _written |= 1u << index;
        }

        internal bool Transfer(uint word, Source[] registers)
        {
            var restore = IsStackRestore(word);
            if (!restore && !IsStackSave(word)) return false;
            var pair = word >> 30 == 2;
            var update = pair ? (word & 0x00800000) != 0 : true;
            var delta = pair ? ((int)(word << 10) >> 25) * 8 : (int)(word << 11) >> 23;
            if (update && !restore) _sp += delta;
            var offset = _sp + (update ? 0 : delta);
            if (_sp >= 0 || _sp % 16 != 0 || offset < _sp || offset + (pair ? 16 : 8) > 0
                || !TransferWord((int)(word & 31), offset)
                || pair && !TransferWord((int)(word >> 10 & 31), offset + 8))
                return false;
            if (update && restore) _sp += delta;
            return true;

            bool TransferWord(int index, int slot)
            {
                if (index is < 19 or > 30) return false;
                var bit = 1u << index;
                if (!restore) return (_written & bit) == 0 && _slots.TryAdd(slot, index);
                if (!_slots.Remove(slot, out var saved) || saved != index) return false;
                _written &= ~bit;
                registers[index] = new Source.Unknown();
                return true;
            }
        }
    }

    /// <summary>分支 / 异常 / 系统指令组（op0 = 101x）与保留、SVE、未分配的编码（op0 = 00xx）：放宽走也到此为止。</summary>
    private static bool StopsLooseTrace(uint word) => ((word >> 25) & 0xF) is <= 0b0011 or 0b1010 or 0b1011;

    // ------------------------------------------------------------------ 编码

    internal static bool TryBranch(uint word, ulong address, out ulong target, out bool link)
    {
        target = 0;
        link = false;
        var top = word >> 26;
        if (top != 0b000101 && top != 0b100101)
        {
            return false;
        }

        link = top == 0b100101;
        var imm26 = (int)(word & 0x3FFFFFF);
        if ((imm26 & (1 << 25)) != 0)
        {
            imm26 |= unchecked((int)0xFC000000);
        }

        target = unchecked(address + (ulong)((long)imm26 * 4));
        return true;
    }

    /// <summary><c>mov xd, xm</c> = <c>orr xd, xzr, xm</c>（<c>mov xd, xzr</c> 也是这一形）；32 位 <c>mov wd, wm</c> 同样算拷贝。</summary>
    private static bool TryMovRegister(uint word, out int rd, out int rm)
    {
        rd = (int)(word & 0x1F);
        rm = (int)((word >> 16) & 0x1F);
        // ORR (shifted register)：sf 01 01010 shift=00 N=0 Rm imm6=000000 Rn=11111 Rd
        return (word & 0x7FE0FFE0) == 0x2A0003E0;
    }

    /// <summary><c>movz xd/wd, #imm</c>（只用来认 0 常量）。</summary>
    private static bool TryMovImmediate(uint word, out int rd, out ulong value)
    {
        rd = (int)(word & 0x1F);
        value = (word >> 5) & 0xFFFF;
        // MOVZ：sf x0 100101 hw imm16 Rd → 0x52800000 (32) / 0xD2800000 (64)，hw 任意
        return (word & 0x7F800000) == 0x52800000;
    }

    private static bool TryAdrp(uint word, ulong address, out int rd, out ulong page)
    {
        rd = (int)(word & 0x1F);
        page = 0;
        if ((word & 0x9F000000) != 0x90000000)
        {
            return false;
        }

        var immlo = (word >> 29) & 0x3;
        var immhi = (word >> 5) & 0x7FFFF;
        var imm = (long)((immhi << 2) | immlo);
        if ((imm & (1L << 20)) != 0)
        {
            imm |= unchecked((long)0xFFFFFFFFFFE00000);
        }

        page = unchecked((address & ~0xFFFUL) + (ulong)(imm << 12));
        return true;
    }

    /// <summary><c>add xd, xn, #imm12{, lsl #12}</c>。</summary>
    private static bool TryAddImmediate(uint word, out int rd, out int rn, out ulong immediate)
    {
        rd = (int)(word & 0x1F);
        rn = (int)((word >> 5) & 0x1F);
        immediate = (word >> 10) & 0xFFF;
        if ((word & 0xFF800000) != 0x91000000)
        {
            return false;
        }

        if (((word >> 22) & 1) == 1)
        {
            immediate <<= 12;
        }

        return true;
    }

    /// <summary><c>str x30, [sp, #-N]!</c> / <c>stp xa, xb, [sp, #-N]!</c> / <c>stp xa, xb, [sp, #N]</c>：保存寄存器。</summary>
    private static bool IsStackSave(uint word) =>
        (word & 0xFFE00FFF) == 0xF8000FFE // str x30, [sp, #-imm]!
        || (word & 0xFFC003E0) == 0xA98003E0 // stp x, x, [sp, #-imm]!
        || (word & 0xFFC003E0) == 0xA90003E0; // stp x, x, [sp, #imm]

    /// <summary><c>ldr x30, [sp], #N</c> / <c>ldp xa, xb, [sp], #N</c> / <c>ldp xa, xb, [sp, #N]</c>。</summary>
    private static bool IsStackRestore(uint word) =>
        (word & 0xFFE00FFF) == 0xF84007FE // ldr x30, [sp], #imm
        || (word & 0xFFC003E0) == 0xA8C003E0 // ldp x, x, [sp], #imm
        || (word & 0xFFC003E0) == 0xA94003E0; // ldp x, x, [sp, #imm]

    private static bool IsBarrier(uint word) => (word & 0xFFFFF0FF) == 0xD50330BF; // dmb

    private static bool IsPaciasp(uint word) => word == 0xD503233F;

    private static bool IsAutiasp(uint word) => word == 0xD50323BF;

    private static bool IsNop(uint word) => word == 0xD503201F;

    /// <summary><c>str xt, [xn]</c> / <c>str xt, [xn, #imm]</c> / <c>stp xt, xt2, [xn, #imm]</c>（xn 可以是 sp：帧上的临时）。</summary>
    private static bool TryStoreThroughRegister(uint word, out int baseRegister)
    {
        baseRegister = (int)((word >> 5) & 0x1F);
        return (word & 0xFFC00000) == 0xF9000000 // str x, [xn, #imm]
            || (word & 0xFFC00000) == 0xB9000000 // str w, [xn, #imm]
            || (word & 0xFFC00000) == 0xA9000000; // stp x, x, [xn, #imm]
    }

    /// <summary><c>sub xd, xn, #imm</c>（开帧 <c>sub sp, sp, #N</c>）。</summary>
    private static bool TrySubImmediate(uint word, out int rd)
    {
        rd = (int)(word & 0x1F);
        return (word & 0xFF800000) == 0xD1000000;
    }

    /// <summary><c>ldr xt, [xn, #imm]</c> / <c>ldr wt</c> / <c>ldrb</c> / <c>ldrh</c>：目标寄存器的值不再可知。</summary>
    private static bool TryLoadInto(uint word, out int rd)
    {
        rd = (int)(word & 0x1F);
        return (word & 0xFFC00000) == 0xF9400000
            || (word & 0xFFC00000) == 0xB9400000
            || (word & 0xFFC00000) == 0x39400000
            || (word & 0xFFC00000) == 0x79400000;
    }
}
