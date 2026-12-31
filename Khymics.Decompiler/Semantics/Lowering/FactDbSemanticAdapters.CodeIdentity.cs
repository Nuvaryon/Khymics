using System.Buffers;
using System.Collections.Concurrent;
using System.Collections.Immutable;
using System.Runtime.CompilerServices;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Metadata;
using Khymics.Decompiler.Model;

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
    private const int StackWordBufferSize = 256;

    private readonly record struct CodeBodySignature(uint FirstWordKey, int WordCount, ulong BodyHash);

    private sealed class CodeIdentitySharedState
    {
        public CodeIdentitySnapshot? Snapshot;
    }

    private sealed record CodeIdentitySnapshot(
        int Version,
        IReadOnlyDictionary<CodeBodySignature, ImmutableArray<ulong>> BySignature,
        IReadOnlyDictionary<uint, ImmutableArray<ulong>>? ByFirstWordForTrace,
        ConcurrentDictionary<ulong, ProvenFact<MethodDefinition>[]> ResolvedCache);

    private static readonly ConditionalWeakTable<FactDb, CodeIdentitySharedState> s_sharedCodeIdentity = new();

    internal void WarmupCodeIdentity()
    {
        if (_abiDescriptor.Architecture == TargetArchitecture.Arm64 && _readCode is { } read)
        {
            _ = EnsureCodeIdentitySnapshot(read, trace: false);
        }
    }

    private ProvenFact<MethodDefinition>[] MethodsWithIdenticalCode(ulong target)
    {
        if (_abiDescriptor.Architecture != TargetArchitecture.Arm64 || _readCode is not { } read)
        {
            return [];
        }

        var trace = Environment.GetEnvironmentVariable("IL2CPP_TRACE_CODEIDENTITY") == "1";
        var snapshot = EnsureCodeIdentitySnapshot(read, trace);
        if (!trace && snapshot.ResolvedCache.TryGetValue(target, out var cached))
        {
            return cached;
        }

        ProvenFact<MethodDefinition>[] result = [];
        var canonicalizer = TargetCanonicalizer;
        if (TryComputeSignature(target, read, canonicalizer, out var targetSig))
        {
            var matches = new List<ProvenFact<MethodDefinition>>();
            if (trace
                && snapshot.ByFirstWordForTrace is not null
                && snapshot.ByFirstWordForTrace.TryGetValue(targetSig.FirstWordKey, out var firstWordMatches)
                && NormalizedBody(target, read, canonicalizer) is { } traceBody)
            {
                foreach (var address in firstWordMatches)
                {
                    if (address != target && NormalizedBody(address, read, canonicalizer) is { } probe && !probe.SequenceEqual(traceBody))
                    {
                        var at = Enumerable.Range(0, Math.Min(probe.Length, traceBody.Length))
                            .FirstOrDefault(position => probe[position] != traceBody[position], Math.Min(probe.Length, traceBody.Length));
                        Console.Error.WriteLine(
                            $"[codeid] 0x{target:X} vs 0x{address:X} {MethodsAtAddress(address).FirstOrDefault()?.Value.Name}：长度 {traceBody.Length}/{probe.Length}，第 {at} 条起不同"
                            + (at < traceBody.Length && at < probe.Length ? $"（{traceBody[at]} / {probe[at]}）" : string.Empty));
                    }
                }
            }

            if (snapshot.BySignature.TryGetValue(targetSig, out var candidates))
            {
                (uint, char, long)[]? body = null;
                foreach (var address in candidates)
                {
                    if (address == target)
                    {
                        continue;
                    }

                    body ??= NormalizedBody(target, read, canonicalizer);
                    if (body is not null
                        && NormalizedBody(address, read, canonicalizer) is { } other
                        && other.SequenceEqual(body))
                    {
                        matches.AddRange(MethodsAtAddress(address));
                    }
                }
            }

            if (matches.Count > 0
                && matches.Select(match => (match.Value.DeclaringTypeIndex, match.Value.Name, match.Value.Token, match.Value.GenericArity)).Distinct().Count() == 1)
            {
                result = [.. matches];
            }
        }

        snapshot.ResolvedCache.TryAdd(target, result);
        return result;
    }

    private CodeIdentitySnapshot EnsureCodeIdentitySnapshot(Func<ulong, uint?> read, bool trace)
    {
        var methodsSnapshot = AllMethodsByAddressSnapshot();
        var state = s_sharedCodeIdentity.GetOrCreateValue(_facts);
        var current = Volatile.Read(ref state.Snapshot);
        if (current is not null
            && current.Version == methodsSnapshot.Version
            && (!trace || current.ByFirstWordForTrace is not null))
        {
            return current;
        }

        var addresses = methodsSnapshot.Map.Keys.ToArray();
        var computed = new (bool Valid, ulong Address, CodeBodySignature Signature)[addresses.Length];
        var canonicalizer = TargetCanonicalizer;
        if (addresses.Length >= 256)
        {
            Parallel.For(
                0,
                addresses.Length,
                i =>
                {
                    var addr = addresses[i];
                    if (TryComputeSignature(addr, read, canonicalizer, out var sig))
                    {
                        computed[i] = (true, addr, sig);
                    }
                });
        }
        else
        {
            for (var i = 0; i < addresses.Length; i++)
            {
                var addr = addresses[i];
                if (TryComputeSignature(addr, read, canonicalizer, out var sig))
                {
                    computed[i] = (true, addr, sig);
                }
            }
        }

        var bySig = new Dictionary<CodeBodySignature, List<ulong>>();
        Dictionary<uint, List<ulong>>? byFirstWord = trace ? new Dictionary<uint, List<ulong>>() : null;
        for (var i = 0; i < computed.Length; i++)
        {
            if (!computed[i].Valid)
            {
                continue;
            }

            var addr = computed[i].Address;
            var sig = computed[i].Signature;
            if (!bySig.TryGetValue(sig, out var bucket))
            {
                bySig[sig] = bucket = [];
            }

            bucket.Add(addr);

            if (byFirstWord is not null)
            {
                if (!byFirstWord.TryGetValue(sig.FirstWordKey, out var fwBucket))
                {
                    byFirstWord[sig.FirstWordKey] = fwBucket = [];
                }

                fwBucket.Add(addr);
            }
        }

        var sigMap = (IReadOnlyDictionary<CodeBodySignature, ImmutableArray<ulong>>)bySig.ToDictionary(
            pair => pair.Key,
            pair => pair.Value.ToImmutableArray());
        var fwMap = byFirstWord is not null
            ? (IReadOnlyDictionary<uint, ImmutableArray<ulong>>)byFirstWord.ToDictionary(
                pair => pair.Key,
                pair => pair.Value.ToImmutableArray())
            : null;
        var built = new CodeIdentitySnapshot(
            methodsSnapshot.Version,
            sigMap,
            fwMap,
            new ConcurrentDictionary<ulong, ProvenFact<MethodDefinition>[]>());
        var prev = Interlocked.CompareExchange(ref state.Snapshot, built, current);
        if (prev is not null
            && prev.Version == methodsSnapshot.Version
            && (!trace || prev.ByFirstWordForTrace is not null))
        {
            return prev;
        }

        Volatile.Write(ref state.Snapshot, built);
        return built;
    }

    private static uint FirstWordKey(uint word) =>
        PcRelative(word, 0) is { Mask: var mask } ? word & mask : word;

    private static bool TryComputeSignature(
        ulong start,
        Func<ulong, uint?> read,
        Func<ulong, ulong>? canonicalizeCall,
        out CodeBodySignature signature)
    {
        signature = default;
        Span<uint> stackWords = stackalloc uint[StackWordBufferSize];
        uint[]? rented = null;
        var words = stackWords;
        try
        {
            var furthest = start;
            for (var index = 0; index < CodeIdentityLimit; index++)
            {
                var address = start + (ulong)index * 4;
                if (read(address) is not { } word)
                {
                    return false;
                }

                if (index == words.Length)
                {
                    rented = ArrayPool<uint>.Shared.Rent(CodeIdentityLimit);
                    stackWords.CopyTo(rented);
                    words = rented;
                }

                words[index] = word;
                if ((word & 0xFFFFFC1Fu) == 0xD61F0000u)
                {
                    return false;
                }

                // Never walk past a noreturn `bl` tail call into the adjacent function's prologue.
                if (index > 0
                    && address > furthest
                    && (words[index - 1] & 0xFC000000u) == 0x94000000u
                    && IsNextFunctionPrologueWord(word))
                {
                    var count = index;
                    var end = address;
                    var span = words[..count];
                    var hash = 14695981039346656037UL;
                    for (var pos = 0; pos < count; pos++)
                    {
                        var (opMask, kindChar, operand) = IsGuardedInitArgument(span, pos)
                            ? (0u, 'G', 0L)
                            : Normalize(span[pos], start + (ulong)pos * 4, start, end, canonicalizeCall);
                        hash = (hash ^ opMask) * 1099511628211UL;
                        hash = (hash ^ kindChar) * 1099511628211UL;
                        hash = (hash ^ unchecked((ulong)operand)) * 1099511628211UL;
                    }

                    signature = new CodeBodySignature(FirstWordKey(span[0]), count, hash);
                    return true;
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
                    var count = index + 1;
                    var end = address + 4;
                    var span = words[..count];
                    var hash = 14695981039346656037UL;
                    for (var pos = 0; pos < count; pos++)
                    {
                        var (opMask, kindChar, operand) = IsGuardedInitArgument(span, pos)
                            ? (0u, 'G', 0L)
                            : Normalize(span[pos], start + (ulong)pos * 4, start, end, canonicalizeCall);
                        hash = (hash ^ opMask) * 1099511628211UL;
                        hash = (hash ^ kindChar) * 1099511628211UL;
                        hash = (hash ^ unchecked((ulong)operand)) * 1099511628211UL;
                    }

                    signature = new CodeBodySignature(FirstWordKey(span[0]), count, hash);
                    return true;
                }
            }

            return false;
        }
        finally
        {
            if (rented is not null)
            {
                ArrayPool<uint>.Shared.Return(rented);
            }
        }
    }

    /// <summary>从 <paramref name="start"/> 起的函数体，PC 相对操作数已归一；取不完整（读不到、超长）返回 null。</summary>
    private static (uint, char, long)[]? NormalizedBody(
        ulong start,
        Func<ulong, uint?> read,
        Func<ulong, ulong>? canonicalizeCall = null)
    {
        Span<uint> stackWords = stackalloc uint[StackWordBufferSize];
        uint[]? rented = null;
        var words = stackWords;
        try
        {
            var furthest = start;
            for (var index = 0; index < CodeIdentityLimit; index++)
            {
                var address = start + (ulong)index * 4;
                if (read(address) is not { } word)
                {
                    return null;
                }

                if (index == words.Length)
                {
                    rented = ArrayPool<uint>.Shared.Rent(CodeIdentityLimit);
                    stackWords.CopyTo(rented);
                    words = rented;
                }

                words[index] = word;
                if ((word & 0xFFFFFC1Fu) == 0xD61F0000u)
                {
                    return null;
                }

                if (index > 0
                    && address > furthest
                    && (words[index - 1] & 0xFC000000u) == 0x94000000u
                    && IsNextFunctionPrologueWord(word))
                {
                    var count = index;
                    var end = address;
                    var span = words[..count];
                    var normalized = new (uint, char, long)[count];
                    for (var pos = 0; pos < count; pos++)
                    {
                        normalized[pos] = IsGuardedInitArgument(span, pos)
                            ? (0u, 'G', 0L)
                            : Normalize(span[pos], start + (ulong)pos * 4, start, end, canonicalizeCall);
                    }

                    return normalized;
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
                    var count = index + 1;
                    var end = address + 4;
                    var span = words[..count];
                    var normalized = new (uint, char, long)[count];
                    for (var pos = 0; pos < count; pos++)
                    {
                        normalized[pos] = IsGuardedInitArgument(span, pos)
                            ? (0u, 'G', 0L)
                            : Normalize(span[pos], start + (ulong)pos * 4, start, end, canonicalizeCall);
                    }

                    return normalized;
                }
            }

            return null;
        }
        finally
        {
            if (rented is not null)
            {
                ArrayPool<uint>.Shared.Return(rented);
            }
        }
    }

    /// <summary>
    /// 元数据懒初始化守卫的实参：<c>cbnz w8, L; adrp x0, #p; add|ldr x0, [x0, #q]; bl init</c>。每个编译单元各有一份指向这个方法的使用表项，
    /// 本地副本和本体在这里写的地址、甚至取法都不一样（Vector3.SignedAngle 的两份只差这两句），守卫读的那格标记才是方法自己的，它们是同一格。
    /// </summary>
    private static bool IsGuardedInitArgument(ReadOnlySpan<uint> words, int position)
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
            && page + 2 < words.Length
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

    private static (uint, char, long) Normalize(
        uint word,
        ulong address,
        ulong start,
        ulong end,
        Func<ulong, ulong>? canonicalizeCall = null) =>
        PcRelative(word, address) switch
        {
            { Kind: PcRelativeKind.Branch or PcRelativeKind.Address } relative when relative.Target >= start && relative.Target < end =>
                (word & relative.Mask, 'L', (long)(relative.Target - start)),
            { Kind: PcRelativeKind.Call } call =>
                (word & call.Mask, 'A', (long)(canonicalizeCall is not null ? canonicalizeCall(call.Target) : call.Target)),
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

    private static bool IsNextFunctionPrologueWord(uint word) =>
        word is 0xD503233Fu // paciasp
            or 0xD50323BFu // pacibsp
            or 0xD503245Fu // bti c
            or 0xD50324DFu // bti jc
            or 0xF81F0FFEu // str x30, [sp, #-16]!
        || (word & 0xFFC07FFFu) == 0xA9807BFDu // stp x29, x30, [sp, #-imm]!
        || (word & 0xFFC003FFu) == 0xA9BF03FEu; // stp x30, xN, [sp, #-16]!

    private static long SignExtend(uint value, int bits) =>
        (long)((ulong)value << (64 - bits)) >> (64 - bits);
}
