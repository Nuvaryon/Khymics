using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Metadata;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 机器码同一性：直接调用的目标不在方法指针表里，但它的指令流与表里某个方法一字不差，那就是同一个方法。
/// il2cpp 把小方法写成 C++ inline，编译器没内联时在调用方的编译单元里留一份本地副本，地址不在 metadata 的方法指针表里。
///
/// 比较前把 PC 相对的操作数归一（AArch64 编码本身）：函数内的跳转写成相对函数起点的位移；调用、跳到外面、取页、字面量读
/// 写成绝对地址（两份代码引用同一个全局、调用同一个函数时才相同；各带一份常量池的不算同一）。
/// 函数体从起点线性往后取，到一条返回 / 无条件跳转为止，且此前所有向前的函数内跳转都已落在它之前；遇到间接跳转（跳转表）不比。
/// 只认唯一的一个方法身份；几颗不同的方法代码相同时不猜。元数据懒初始化守卫的实参不比（见 <see cref="IsGuardedInitArgument"/>）。
/// </summary>
public sealed partial class FactDbSemanticAdapters
{
    private const int CodeIdentityLimit = 4096;

    private readonly Dictionary<ulong, ProvenFact<MethodDefinition>[]> _identicalCode = [];
    private Dictionary<uint, List<ulong>>? _methodsByFirstWord;

    private ProvenFact<MethodDefinition>[] MethodsWithIdenticalCode(ulong target)
    {
        if (_identicalCode.TryGetValue(target, out var cached))
        {
            return cached;
        }

        ProvenFact<MethodDefinition>[] result = [];
        if (_readCode is { } read
            && read(target) is { } first
            && NormalizedBody(target, read) is { } body)
        {
            var matches = new List<ProvenFact<MethodDefinition>>();
            var trace = Environment.GetEnvironmentVariable("IL2CPP_TRACE_CODEIDENTITY") == "1";
            foreach (var address in MethodsByFirstWord(read).GetValueOrDefault(FirstWordKey(first)) ?? [])
            {
                if (trace && address != target && NormalizedBody(address, read) is { } probe && !probe.SequenceEqual(body))
                {
                    var at = Enumerable.Range(0, Math.Min(probe.Length, body.Length)).FirstOrDefault(position => probe[position] != body[position], Math.Min(probe.Length, body.Length));
                    Console.Error.WriteLine(
                        $"[codeid] 0x{target:X} vs 0x{address:X} {MethodsAtAddress(address).FirstOrDefault()?.Value.Name}：长度 {body.Length}/{probe.Length}，第 {at} 条起不同"
                        + (at < body.Length && at < probe.Length ? $"（{body[at]} / {probe[at]}）" : string.Empty));
                }

                if (address != target
                    && NormalizedBody(address, read) is { } other
                    && other.SequenceEqual(body))
                {
                    matches.AddRange(MethodsAtAddress(address));
                }
            }

            if (matches.Count > 0
                && matches.Select(match => (match.Value.DeclaringTypeIndex, match.Value.Name, match.Value.Token, match.Value.GenericArity)).Distinct().Count() == 1)
            {
                result = [.. matches];
            }
        }

        _identicalCode[target] = result;
        return result;
    }

    /// <summary>方法指针表按首条指令分桶（PC 相对的首条只按操作码分），同一性只在同桶里比。</summary>
    private Dictionary<uint, List<ulong>> MethodsByFirstWord(Func<ulong, uint?> read)
    {
        if (_methodsByFirstWord is not null)
        {
            return _methodsByFirstWord;
        }

        MethodsAtAddress(0);
        var index = new Dictionary<uint, List<ulong>>();
        foreach (var address in _allMethodsByAddress!.Keys)
        {
            if (read(address) is not { } word)
            {
                continue;
            }

            var key = FirstWordKey(word);
            if (!index.TryGetValue(key, out var bucket))
            {
                index[key] = bucket = [];
            }

            bucket.Add(address);
        }

        return _methodsByFirstWord = index;
    }

    private static uint FirstWordKey(uint word) =>
        PcRelative(word, 0) is { Mask: var mask } ? word & mask : word;

    /// <summary>从 <paramref name="start"/> 起的函数体，PC 相对操作数已归一；取不完整（读不到、超长）返回 null。</summary>
    private static (uint, char, long)[]? NormalizedBody(ulong start, Func<ulong, uint?> read)
    {
        var words = new List<uint>();
        var furthest = start;
        for (var index = 0; index < CodeIdentityLimit; index++)
        {
            var address = start + (ulong)index * 4;
            if (read(address) is not { } word)
            {
                return null;
            }

            words.Add(word);
            if ((word & 0xFFFFFC1Fu) == 0xD61F0000u)
            {
                return null;
            }

            if (PcRelative(word, address) is { Kind: PcRelativeKind.Branch, Target: var forward }
                && forward > address
                && forward < start + CodeIdentityLimit * 4)
            {
                furthest = Math.Max(furthest, forward);
            }

            var ends = (word & 0xFFFFFC1Fu) == 0xD65F0000u || (word & 0xFC000000u) == 0x14000000u;
            if (ends && address >= furthest)
            {
                var end = address + 4;
                return words
                    .Select((item, position) => IsGuardedInitArgument(words, position)
                        ? (0u, 'G', 0L)
                        : Normalize(item, start + (ulong)position * 4, start, end))
                    .ToArray();
            }
        }

        return null;
    }

    /// <summary>
    /// 元数据懒初始化守卫的实参：<c>cbnz w8, L; adrp x0, #p; add|ldr x0, [x0, #q]; bl init</c>。每个编译单元各有一份指向这个方法的使用表项，
    /// 本地副本和本体在这里写的地址、甚至取法都不一样（Vector3.SignedAngle 的两份只差这两句），守卫读的那格标记才是方法自己的，它们是同一格。
    /// </summary>
    private static bool IsGuardedInitArgument(List<uint> words, int position)
    {
        var page = position;
        if (position > 0 && IsAdrpX0(words[position - 1]))
        {
            page = position - 1;
        }
        else if (!IsAdrpX0(words[position]))
        {
            return false;
        }

        return page > 0
            && page + 2 < words.Count
            && (words[page - 1] & 0x7C000000u) == 0x34000000u
            && ((words[page + 1] & 0xFFC003FFu) == 0x91000000u || (words[page + 1] & 0xFFC003FFu) == 0xF9400000u)
            && (words[page + 2] & 0xFC000000u) == 0x94000000u;

        static bool IsAdrpX0(uint word) => (word & 0x9F00001Fu) == 0x90000000u;
    }

    /// <summary>
    /// 候选原体的直接调用能否由副本的直接调用解释：要么副本也调，要么是副本多调的某个被调方自己直接调的（副本没内联那个方法、原体内联了，
    /// 内联就是把那次调用换成被调方自己的那些调用）。只认一层；被调方的调用集合取不出来时不算解释。副本多调的不受限（没内联的小方法）。
    /// </summary>
    internal static bool CallsExplainedByOneLevelOfInlining(HashSet<ulong> candidate, HashSet<ulong> copy, Func<ulong, HashSet<ulong>?> callsOf)
    {
        if (candidate.IsSubsetOf(copy))
        {
            return true;
        }

        var inlinedThere = new HashSet<ulong>();
        foreach (var extra in copy.Where(callee => !candidate.Contains(callee)))
        {
            if (callsOf(extra) is { } nested)
            {
                inlinedThere.UnionWith(nested);
            }
        }

        return candidate.All(callee => copy.Contains(callee) || inlinedThere.Contains(callee));
    }

    /// <summary>
    /// 函数体里直接调用（BL）的目标。知道函数终点（<c>.eh_frame</c> 的 FDE）时取整个 [起点, 终点)：经委托方法指针的尾跳（`br x4`）、
    /// 不返回的抛异常调用都在体内。不知道时按 <see cref="NormalizedBody"/> 的取法线性往后取，遇到间接跳转或取不完整返回 null。
    /// </summary>
    private static HashSet<ulong>? DirectCallTargets(ulong start, Func<ulong, uint?> read, ulong? end)
    {
        var targets = new HashSet<ulong>();
        if (end is { } limit && limit > start && limit - start <= CodeIdentityLimit * 4)
        {
            for (var address = start; address < limit; address += 4)
            {
                if (read(address) is not { } word)
                {
                    return null;
                }

                if (PcRelative(word, address) is { Kind: PcRelativeKind.Call, Target: var callee })
                {
                    targets.Add(callee);
                }
            }

            return targets;
        }

        var furthest = start;
        for (var index = 0; index < CodeIdentityLimit; index++)
        {
            var address = start + (ulong)index * 4;
            if (read(address) is not { } word || (word & 0xFFFFFC1Fu) == 0xD61F0000u)
            {
                return null;
            }

            switch (PcRelative(word, address))
            {
                case { Kind: PcRelativeKind.Call, Target: var callee }:
                    targets.Add(callee);
                    break;
                case { Kind: PcRelativeKind.Branch, Target: var forward } when forward > address && forward < start + CodeIdentityLimit * 4:
                    furthest = Math.Max(furthest, forward);
                    break;
            }

            var ends = (word & 0xFFFFFC1Fu) == 0xD65F0000u || (word & 0xFC000000u) == 0x14000000u;
            if (ends && address >= furthest)
            {
                return targets;
            }
        }

        return null;
    }

    private static (uint, char, long) Normalize(uint word, ulong address, ulong start, ulong end) =>
        PcRelative(word, address) switch
        {
            { Kind: PcRelativeKind.Branch or PcRelativeKind.Address } relative when relative.Target >= start && relative.Target < end =>
                (word & relative.Mask, 'L', (long)(relative.Target - start)),
            { } relative => (word & relative.Mask, 'A', (long)relative.Target),
            null => (word, '-', 0)
        };

    private enum PcRelativeKind
    {
        Branch,
        Call,
        Address,
        Page,
        Literal
    }

    private readonly record struct PcRelativeOperand(uint Mask, ulong Target, PcRelativeKind Kind);

    /// <summary>AArch64 的 PC 相对编码：B / BL、B.cond、CBZ / CBNZ、TBZ / TBNZ、ADR / ADRP、LDR（字面量）。</summary>
    private static PcRelativeOperand? PcRelative(uint word, ulong address)
    {
        if ((word & 0x7C000000u) == 0x14000000u)
        {
            return new PcRelativeOperand(
                0xFC000000u,
                address + (ulong)(SignExtend(word & 0x3FFFFFFu, 26) * 4),
                (word & 0x80000000u) != 0 ? PcRelativeKind.Call : PcRelativeKind.Branch);
        }

        var imm19 = address + (ulong)(SignExtend((word >> 5) & 0x7FFFFu, 19) * 4);
        if ((word & 0xFF000010u) == 0x54000000u || (word & 0x7E000000u) == 0x34000000u)
        {
            return new PcRelativeOperand(0xFF00001Fu, imm19, PcRelativeKind.Branch);
        }

        if ((word & 0x3B000000u) == 0x18000000u)
        {
            return new PcRelativeOperand(0xFF00001Fu, imm19, PcRelativeKind.Literal);
        }

        if ((word & 0x7E000000u) == 0x36000000u)
        {
            return new PcRelativeOperand(0xFFF8001Fu, address + (ulong)(SignExtend((word >> 5) & 0x3FFFu, 14) * 4), PcRelativeKind.Branch);
        }

        if ((word & 0x1F000000u) == 0x10000000u)
        {
            var immediate = SignExtend(((word >> 5) & 0x7FFFFu) << 2 | ((word >> 29) & 3u), 21);
            return (word & 0x80000000u) != 0
                ? new PcRelativeOperand(0x9F00001Fu, (address & ~0xFFFUL) + (ulong)(immediate << 12), PcRelativeKind.Page)
                : new PcRelativeOperand(0x9F00001Fu, address + (ulong)immediate, PcRelativeKind.Address);
        }

        return null;
    }

    private static long SignExtend(uint value, int bits) =>
        (long)((ulong)value << (64 - bits)) >> (64 - bits);
}
