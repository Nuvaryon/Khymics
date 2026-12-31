using System.Buffers.Binary;
using System.Collections.Concurrent;
using System.Collections.Immutable;
using Khymics.Decompiler.Disassembly;

namespace Khymics.Decompiler.Binary;

/// <summary>
/// First-principles structural verifier and recovery pass for ELF <c>.plt</c> / <c>.rela.plt</c> stubs:
/// <list type="number">
/// <item>Detects and un-rotates cyclically shifted <c>.rela.plt</c> symbol tables produced by binary protectors
/// using AAPCS64 / IEEE-754 / TLS stack-canary call-site witnesses.</item>
/// <item>Overrides point-poisoned PLT labels (<c>__stack_chk_fail</c> vs returning float math, <c>__cxa_atexit</c> vs <c>memcpy</c>,
/// <c>memset</c> vs <c>__stack_chk_fail</c>) whenever call-site ABI invariants falsify the <c>.rela.plt</c> label.</item>
/// <item>Recovers stripped Itanium C++ EH PLT stubs (<c>__cxa_begin_catch</c>, <c>__cxa_end_catch</c>,
/// <c>__cxa_allocate_exception</c>, <c>__cxa_throw</c>, <c>_Unwind_Resume</c>) from DWARF LSDA landing pads and exception-raise patterns.</item>
/// <item>Exposes standard C/C++ ABI, libc, and libm symbol classification for <c>.dynsym</c> export seeding.</item>
/// </list>
/// </summary>
public static class StructuralPltVerifier
{
    private static readonly ImmutableHashSet<string> StandardAbiAndLibcExact = ImmutableHashSet.Create(
        StringComparer.Ordinal,
        // Itanium C++ ABI & Unwinder
        "__cxa_begin_catch",
        "__cxa_end_catch",
        "__cxa_allocate_exception",
        "__cxa_free_exception",
        "__cxa_throw",
        "__cxa_rethrow",
        "__cxa_get_exception_ptr",
        "__cxa_current_primary_exception",
        "__cxa_decrement_exception_refcount",
        "__cxa_increment_exception_refcount",
        "__cxa_rethrow_primary_exception",
        "__cxa_bad_cast",
        "__cxa_bad_typeid",
        "__cxa_throw_bad_array_new_length",
        "__cxa_throw_bad_new_array_length",
        "__cxa_pure_virtual",
        "__cxa_deleted_virtual",
        "__cxa_call_unexpected",
        "__cxa_guard_acquire",
        "__cxa_guard_release",
        "__cxa_guard_abort",
        "__cxa_atexit",
        "__cxa_finalize",
        "__cxa_demangle",
        "__clang_call_terminate",
        "__gxx_personality_v0",
        "_Unwind_Resume",
        "_Unwind_RaiseException",
        "_Unwind_DeleteException",
        "_Unwind_Resume_or_Rethrow",
        "_ZSt9terminatev",
        // libc memory / string / process / canary
        "memcpy",
        "memmove",
        "memset",
        "memcmp",
        "memchr",
        "strlen",
        "strcmp",
        "strncmp",
        "strcpy",
        "strncpy",
        "strcat",
        "malloc",
        "calloc",
        "realloc",
        "free",
        "posix_memalign",
        "aligned_alloc",
        "abort",
        "exit",
        "_exit",
        "_Exit",
        "quick_exit",
        "__stack_chk_fail",
        "__fortify_fatal",
        "__android_log_assert",
        "__assert2",
        "__assert_fail",
        "longjmp",
        "siglongjmp",
        // libm math
        "acos", "acosf", "acosh", "acoshf",
        "asin", "asinf", "asinh", "asinhf",
        "atan", "atanf", "atan2", "atan2f", "atanh", "atanhf",
        "cbrt", "cbrtf",
        "ceil", "ceilf",
        "copysign", "copysignf",
        "cos", "cosf", "cosh", "coshf",
        "exp", "expf", "exp2", "exp2f", "expm1", "expm1f",
        "fabs", "fabsf",
        "floor", "floorf",
        "fma", "fmaf",
        "fmax", "fmaxf", "fmin", "fminf",
        "fmod", "fmodf",
        "frexp", "frexpf",
        "hypot", "hypotf",
        "ldexp", "ldexpf",
        "log", "logf", "log10", "log10f", "log2", "log2f", "log1p", "log1pf",
        "modf", "modff",
        "nearbyint", "nearbyintf",
        "pow", "powf",
        "remainder", "remainderf",
        "rint", "rintf", "round", "roundf",
        "scalbn", "scalbnf",
        "sin", "sinf", "sincos", "sincosf", "sinh", "sinhf",
        "sqrt", "sqrtf",
        "tan", "tanf", "tanh", "tanhf",
        "trunc", "truncf");

    public static string StripSymbolVersion(string? name)
    {
        if (string.IsNullOrEmpty(name))
        {
            return string.Empty;
        }

        var at = name.IndexOf('@');
        var stripped = at < 0 ? name : name[..at];
        return stripped;
    }

    public static bool IsStandardAbiOrLibcSymbol(string? symbol)
    {
        var clean = StripSymbolVersion(symbol);
        if (string.IsNullOrEmpty(clean))
        {
            return false;
        }

        if (clean.Length > 1 && clean[0] == '_' && StandardAbiAndLibcExact.Contains(clean[1..]))
        {
            return true;
        }

        return StandardAbiAndLibcExact.Contains(clean)
            || clean.StartsWith("__cxa_", StringComparison.Ordinal)
            || clean.StartsWith("_Unwind_", StringComparison.Ordinal)
            || clean.StartsWith("__aeabi_", StringComparison.Ordinal)
            || clean.StartsWith("_ZdlPv", StringComparison.Ordinal)
            || clean.StartsWith("_Znwm", StringComparison.Ordinal)
            || clean.StartsWith("_Znam", StringComparison.Ordinal);
    }

    private sealed class StubWitness
    {
        public int TotalCalls;
        public int StackCanaryFail;
        public int ReturnsFloat;
        public int MemsetZero;
        public int MemcpySmallConstLen;
        public int ModfOutPtr;
        public int SincosOutPtrs;
        public int MidBlockReturning;
        public int AllocToThrowCandidate;
        public readonly ConcurrentDictionary<ulong, int> PairedThrowStubs = new();
        public readonly ConcurrentDictionary<ulong, int> PairedFdeEndThrowStubs = new();
    }

    private readonly record struct PltStubEntry(ulong StubAddress, ulong GotSlot);

    public static Dictionary<ulong, string> VerifyAndRecoverAArch64(
        IBinaryImage image,
        Dictionary<ulong, string> rawPltSymbols)
    {
        ArgumentNullException.ThrowIfNull(image);
        ArgumentNullException.ThrowIfNull(rawPltSymbols);
        if (image.Architecture != BinaryArchitecture.AArch64)
        {
            return rawPltSymbols;
        }

        var pltSections = image.Sections
            .Where(s => s.Name is ".plt" or ".plt.sec" or ".plt.got" && s.Size >= 12)
            .ToArray();
        if (pltSections.Length == 0)
        {
            return rawPltSymbols;
        }

        var allStubs = EnumerateAllAArch64PltStubs(image, pltSections);
        if (allStubs.Count == 0)
        {
            return rawPltSymbols;
        }

        var minStub = ulong.MaxValue;
        var maxStub = 0UL;
        var stubSet = new Dictionary<ulong, int>(allStubs.Count);
        for (var i = 0; i < allStubs.Count; i++)
        {
            var addr = allStubs[i].StubAddress;
            stubSet.TryAdd(addr, i);
            if (addr < minStub) minStub = addr;
            if (addr > maxStub) maxStub = addr;
        }

        // Fast check: only run full call-site witness collection if there are unlabeled PLT stubs
        // OR if there are enough PLT symbols that protector rotation / poisoning could exist.
        var hasUnlabeledStubs = allStubs.Count > rawPltSymbols.Count;
        var hasSuspectLabels = rawPltSymbols.Values.Any(v =>
            v is "__cxa_atexit" or "memset" or "memcpy" or "__stack_chk_fail" or "abort" or "__cxa_throw");
        if (!hasUnlabeledStubs && !hasSuspectLabels)
        {
            return rawPltSymbols;
        }

        var witnesses = CollectCallSiteWitnesses(image, allStubs, stubSet, minStub, maxStub);
        var result = new Dictionary<ulong, string>(rawPltSymbols);

        // 1. Detect and repair cyclic .rela.plt rotation per contiguous .got.plt cluster.
        RepairCyclicGotPltShifts(allStubs, rawPltSymbols, witnesses, result);

        // 2. Point-level ABI invariant sanitization (overrides individual swapped/poisoned labels).
        SanitizePointContradictions(allStubs, witnesses, result);

        // 3. Recover stripped or protector-scrambled Itanium C++ EH stubs (__cxa_allocate_exception, __cxa_throw, __cxa_begin_catch, __cxa_end_catch, _Unwind_Resume).
        RecoverStrippedEhStubs(image, allStubs, stubSet, witnesses, result, hasUnlabeledStubs);

        return result;
    }

    private static List<PltStubEntry> EnumerateAllAArch64PltStubs(
        IBinaryImage image,
        BinarySectionRange[] pltSections)
    {
        var list = new List<PltStubEntry>();
        var seenEntries = new HashSet<ulong>();
        foreach (var plt in pltSections)
        {
            var end = checked(plt.VirtualAddress + plt.Size);
            for (var addr = plt.VirtualAddress; addr + 12 <= end; addr += 4)
            {
                if (!ElfPltSymbols.TryStubSlot(image, plt, addr, out var slot, out var entry))
                {
                    continue;
                }

                // Skip .plt[0] resolver header (which loads .got.plt[2] via ldr x17, [x16, #16] after stp x16, x30, [sp, #-16]!).
                if (entry == plt.VirtualAddress
                    && image.TryReadUInt32(entry, out var firstWord)
                    && (firstWord & 0xFFC003FFu) == 0xA9BF7BF0u)
                {
                    continue;
                }

                if (seenEntries.Add(entry))
                {
                    list.Add(new PltStubEntry(entry, slot));
                }
            }
        }

        list.Sort(static (a, b) => a.GotSlot.CompareTo(b.GotSlot));
        return list;
    }

    private static StubWitness[] CollectCallSiteWitnesses(
        IBinaryImage image,
        List<PltStubEntry> stubs,
        Dictionary<ulong, int> stubIndexByAddr,
        ulong minStub,
        ulong maxStub)
    {
        var witnesses = new StubWitness[stubs.Count];
        for (var i = 0; i < witnesses.Length; i++)
        {
            witnesses[i] = new StubWitness();
        }

        var fdeEnds = new HashSet<ulong>();
        foreach (var fde in EhFrameReader.Parse(image).Fdes)
        {
            if (fde.AddressRange > 0)
            {
                fdeEnds.Add(fde.EndAddress);
            }
        }

        var execRanges = image.ExecutableMemoryRanges;
        foreach (var range in execRanges)
        {
            if (range.FileSize < 16)
            {
                continue;
            }

            // Skip .plt itself when scanning call sites.
            if (range.VirtualAddress >= minStub && range.VirtualAddress + range.FileSize <= maxStub + 32)
            {
                continue;
            }

            const int chunkSize = 4 * 1024 * 1024;
            var totalBytes = (long)Math.Min(range.FileSize & ~3UL, (ulong)long.MaxValue);
            var chunkCount = (int)((totalBytes + chunkSize - 1) / chunkSize);

            if (chunkCount <= 1)
            {
                ScanRangeChunk(image, range.VirtualAddress, (int)totalBytes, stubIndexByAddr, fdeEnds, witnesses);
            }
            else
            {
                System.Threading.Tasks.Parallel.For(0, chunkCount, chunkIdx =>
                {
                    var byteOffset = (long)chunkIdx * chunkSize;
                    var take = (int)Math.Min(chunkSize, totalBytes - byteOffset);
                    ScanRangeChunk(image, range.VirtualAddress + (ulong)byteOffset, take, stubIndexByAddr, fdeEnds, witnesses);
                });
            }
        }

        return witnesses;
    }

    private static void ScanRangeChunk(
        IBinaryImage image,
        ulong chunkStart,
        int chunkBytes,
        Dictionary<ulong, int> stubIndexByAddr,
        HashSet<ulong> fdeEnds,
        StubWitness[] witnesses)
    {
        if (!image.TryReadBytes(chunkStart, chunkBytes, out var memory))
        {
            return;
        }

        var span = memory.Span;
        var wordCount = span.Length / 4;
        for (var i = 0; i < wordCount; i++)
        {
            var word = BinaryPrimitives.ReadUInt32LittleEndian(span.Slice(i * 4, 4));
            var op6 = word >> 26;
            if (op6 is not (0b100101u or 0b000101u)) // bl or b
            {
                continue;
            }

            var isBl = op6 == 0b100101u;
            var pc = chunkStart + (ulong)(i * 4);
            var imm26 = ((long)(int)(word << 6) >> 6) * 4L;
            if (imm26 < 0 && (ulong)(-imm26) > pc)
            {
                continue;
            }

            var target = unchecked(pc + (ulong)imm26);
            if (!stubIndexByAddr.TryGetValue(target, out var stubIdx))
            {
                // Follow 1-hop linker veneer if this bl targets a range-extension veneer to a PLT stub.
                var resolved = VeneerResolver.ResolveTarget(image, target, maxHops: 2);
                if (resolved == target || !stubIndexByAddr.TryGetValue(resolved, out stubIdx))
                {
                    continue;
                }
            }

            var w = witnesses[stubIdx];
            Interlocked.Increment(ref w.TotalCalls);
            if (!isBl)
            {
                continue;
            }

            // Inspect preceding up to 24 instructions within the same function (stopping at any preceding FDE end)
            // for `mrs xN, tpidr_el0` stack-canary check (or hoisted-TLS `[xB, #0x28]` + canary `cmp`/`eor`),
            // and last 6 instructions for immediate register setup:
            var canaryStartBack = Math.Max(0, i - 24);
            var sawStackCanaryMrs = false;
            var sawTlsCanaryOffset28Load = false;
            var sawCanaryCompare = false;
            for (var k = i - 1; k >= canaryStartBack; k--)
            {
                var prevEndAddr = chunkStart + (ulong)((k + 1) * 4);
                if (fdeEnds.Contains(prevEndAddr))
                {
                    break;
                }

                var prevWord = BinaryPrimitives.ReadUInt32LittleEndian(span.Slice(k * 4, 4));
                if ((prevWord & 0xFFFFFFE0u) == 0xD53BD040u)
                {
                    sawStackCanaryMrs = true;
                }

                // ldr xA, [xB, #0x28] (64-bit unsigned offset imm12 == 5 -> byte offset 40 == 0x28)
                if ((prevWord & 0xFFFFFC00u) == 0xF9401400u)
                {
                    sawTlsCanaryOffset28Load = true;
                }

                // cmp xA, xC (`subs xzr, xA, xC`) or eor xA, xB, xC
                if ((prevWord & 0xFFE0FC1Fu) == 0xEB00001Fu || (prevWord & 0xFFE0FC00u) == 0xCA000000u)
                {
                    sawCanaryCompare = true;
                }
            }

            var startBack = Math.Max(0, i - 6);
            var sawW1Zero = false;
            var sawX2SmallImm = false;
            var sawX1NonZeroMove = false;
            var sawX0SpAdd = false;
            var sawX1SpAdd = false;
            var sawFpArg0Setup = false;
            var sawW0SmallAllocSize = false;

            for (var k = startBack; k < i; k++)
            {
                if (fdeEnds.Contains(chunkStart + (ulong)((k + 1) * 4)))
                {
                    sawW1Zero = false;
                    sawX2SmallImm = false;
                    sawX1NonZeroMove = false;
                    sawX0SpAdd = false;
                    sawX1SpAdd = false;
                    sawFpArg0Setup = false;
                    sawW0SmallAllocSize = false;
                }

                var prev = BinaryPrimitives.ReadUInt32LittleEndian(span.Slice(k * 4, 4));

                // mov w1, wzr (0x2A1F03E1) / mov x1, xzr (0xAA1F03E1) / movz w1, #0 (0x52800001)
                if (prev is 0x2A1F03E1u or 0xAA1F03E1u or 0x52800001u or 0xD2800001u)
                {
                    sawW1Zero = true;
                    sawX1NonZeroMove = false;
                }
                else if ((prev & 0x1Fu) == 1u
                    && (((prev & 0x7F000000u) is 0x11000000u or 0x2A000000u or 0x10000000u or 0x51000000u)
                        || (prev & 0xBF400000u) == 0xB9400000u))
                {
                    sawW1Zero = false;
                    sawX1NonZeroMove = true;
                }

                // movz w2/x2, #imm16 (imm > 0 and <= 4096)
                if ((prev & 0x7F80001Fu) == 0x52800002u)
                {
                    var imm16 = (prev >> 5) & 0xFFFFu;
                    if (imm16 is > 0u and <= 4096u)
                    {
                        sawX2SmallImm = true;
                    }
                }

                // add x0, sp, #imm12
                if ((prev & 0xFFC003FFu) == 0x910003E0u)
                {
                    sawX0SpAdd = true;
                }

                // add x1, sp, #imm12
                if ((prev & 0xFFC003FFu) == 0x910003E1u)
                {
                    sawX1SpAdd = true;
                }

                // Scalar FP write to v0/s0/d0 (Rd == 0 in FP/SIMD data processing or scalar FP load Rt == 0)
                if ((prev & 0x1Fu) == 0u && IsScalarFpWrite(prev))
                {
                    sawFpArg0Setup = true;
                }

                // movz w0, #imm16 (4..64 bytes for __cxa_allocate_exception(8) etc.)
                if (k == i - 1 && (prev & 0xFFE0001Fu) == 0x52800000u)
                {
                    var allocBytes = (prev >> 5) & 0xFFFFu;
                    if (allocBytes is 4u or 8u or 16u or 24u or 32u)
                    {
                        sawW0SmallAllocSize = true;
                    }
                }
            }

            var nextWord = i + 1 < wordCount
                ? BinaryPrimitives.ReadUInt32LittleEndian(span.Slice((i + 1) * 4, 4))
                : 0u;
            var isAtFdeEnd = fdeEnds.Contains(pc + 4);
            var followedByNextFuncPrologue = isAtFdeEnd || IsFunctionPrologueWord(nextWord);
            var sawStackCanaryPattern = sawCanaryCompare && (sawStackCanaryMrs || (isAtFdeEnd && sawTlsCanaryOffset28Load));

            if (sawStackCanaryPattern && (followedByNextFuncPrologue || nextWord == 0))
            {
                Interlocked.Increment(ref w.StackCanaryFail);
            }

            if (!followedByNextFuncPrologue && nextWord != 0)
            {
                if (sawFpArg0Setup && ReadsFpResult0(nextWord))
                {
                    Interlocked.Increment(ref w.ReturnsFloat);
                }

                if (!IsBranchOrTrap(nextWord))
                {
                    Interlocked.Increment(ref w.MidBlockReturning);
                }

                if (sawW1Zero && !sawStackCanaryPattern)
                {
                    Interlocked.Increment(ref w.MemsetZero);
                }

                if (sawX2SmallImm && sawX1NonZeroMove && !sawW1Zero)
                {
                    Interlocked.Increment(ref w.MemcpySmallConstLen);
                }

                if (sawFpArg0Setup && sawX0SpAdd)
                {
                    if (sawX1SpAdd)
                    {
                        Interlocked.Increment(ref w.SincosOutPtrs);
                    }
                    else
                    {
                        Interlocked.Increment(ref w.ModfOutPtr);
                    }
                }

                // Detect `mov w0, #8; bl __cxa_allocate_exception; str ..., [x0]; adrp+add x1, typeinfo; mov x2, xzr; bl __cxa_throw`
                if (sawW0SmallAllocSize)
                {
                    var sawStoreAtX0 = false;
                    var sawX2ZeroBeforeThrow = false;
                    var limitFwd = Math.Min(wordCount, i + 10);
                    for (var f = i + 1; f < limitFwd; f++)
                    {
                        var fw = BinaryPrimitives.ReadUInt32LittleEndian(span.Slice(f * 4, 4));
                        // str xN/wN, [x0]
                        if ((fw & 0xBFC003E0u) == 0xB9000000u && ((fw >> 5) & 0x1Fu) == 0u)
                        {
                            sawStoreAtX0 = true;
                        }

                        if (fw is 0xAA1F03E2u or 0x2A1F03E2u or 0xD2800002u or 0x52800002u)
                        {
                            sawX2ZeroBeforeThrow = true;
                        }

                        if ((fw >> 26) == 0b100101u)
                        {
                            var fpc = chunkStart + (ulong)(f * 4);
                            var fimm = ((long)(int)(fw << 6) >> 6) * 4L;
                            if (fimm >= 0 || (ulong)(-fimm) <= fpc)
                            {
                                var ftgt = unchecked(fpc + (ulong)fimm);
                                if (!stubIndexByAddr.ContainsKey(ftgt))
                                {
                                    ftgt = VeneerResolver.ResolveTarget(image, ftgt, maxHops: 2);
                                }

                                if (sawStoreAtX0 && sawX2ZeroBeforeThrow && stubIndexByAddr.ContainsKey(ftgt) && ftgt != target)
                                {
                                    Interlocked.Increment(ref w.AllocToThrowCandidate);
                                    w.PairedThrowStubs.AddOrUpdate(ftgt, 1, static (_, c) => c + 1);
                                    var afterThrowWord = f + 1 < wordCount
                                        ? BinaryPrimitives.ReadUInt32LittleEndian(span.Slice((f + 1) * 4, 4))
                                        : 0u;
                                    if (fdeEnds.Contains(fpc + 4) || IsFunctionPrologueWord(afterThrowWord))
                                    {
                                        w.PairedFdeEndThrowStubs.AddOrUpdate(ftgt, 1, static (_, c) => c + 1);
                                    }
                                }
                            }

                            break;
                        }

                        if (IsBranchOrTrap(fw))
                        {
                            break;
                        }
                    }
                }
            }
        }
    }

    private static void RepairCyclicGotPltShifts(
        List<PltStubEntry> allStubs,
        Dictionary<ulong, string> rawPltSymbols,
        StubWitness[] witnesses,
        Dictionary<ulong, string> result)
    {
        // Partition labeled stubs into contiguous .got.plt clusters (stride == 8 bytes).
        var cluster = new List<int>();
        for (var i = 0; i <= allStubs.Count; i++)
        {
            var isContiguousLabeled = i < allStubs.Count
                && rawPltSymbols.ContainsKey(allStubs[i].StubAddress)
                && (cluster.Count == 0 || allStubs[i].GotSlot == allStubs[cluster[^1]].GotSlot + 8UL);

            if (isContiguousLabeled)
            {
                cluster.Add(i);
                continue;
            }

            if (cluster.Count >= 8)
            {
                TryUnrotateCluster(allStubs, rawPltSymbols, witnesses, cluster, result);
            }

            cluster.Clear();
            if (i < allStubs.Count && rawPltSymbols.ContainsKey(allStubs[i].StubAddress))
            {
                cluster.Add(i);
            }
        }
    }

    private static void TryUnrotateCluster(
        List<PltStubEntry> allStubs,
        Dictionary<ulong, string> rawPltSymbols,
        StubWitness[] witnesses,
        List<int> cluster,
        Dictionary<ulong, string> result)
    {
        var m = cluster.Count;
        var zeroScore = ScoreClusterShift(allStubs, rawPltSymbols, witnesses, cluster, delta: 0);
        if (zeroScore >= 0)
        {
            // Check whether there is any strong contradiction at delta=0 before considering shifts.
            var anyContradiction = false;
            foreach (var idx in cluster)
            {
                var sym = rawPltSymbols[allStubs[idx].StubAddress];
                var w = witnesses[idx];
                if ((NoReturnAnalysis.AbiNoReturnImports.Contains(sym) && w.ReturnsFloat >= 2)
                    || (sym != "__stack_chk_fail" && w.StackCanaryFail >= 2)
                    || (sym == "__cxa_atexit" && w.MemcpySmallConstLen >= 2))
                {
                    anyContradiction = true;
                    break;
                }
            }

            if (!anyContradiction)
            {
                return;
            }
        }

        var bestDelta = 0;
        var bestScore = zeroScore;
        var maxShift = Math.Min(8, m - 1);
        for (var delta = -maxShift; delta <= maxShift; delta++)
        {
            if (delta == 0)
            {
                continue;
            }

            var score = ScoreClusterShift(allStubs, rawPltSymbols, witnesses, cluster, delta);
            if (score > bestScore)
            {
                bestScore = score;
                bestDelta = delta;
            }
        }

        if (bestDelta != 0 && bestScore >= 100 && bestScore >= zeroScore + 80)
        {
            for (var pos = 0; pos < m; pos++)
            {
                var stubIdx = cluster[pos];
                var srcPos = ((pos + bestDelta) % m + m) % m;
                var correctedSymbol = rawPltSymbols[allStubs[cluster[srcPos]].StubAddress];
                result[allStubs[stubIdx].StubAddress] = correctedSymbol;
            }
        }
    }

    private static int ScoreClusterShift(
        List<PltStubEntry> allStubs,
        Dictionary<ulong, string> rawPltSymbols,
        StubWitness[] witnesses,
        List<int> cluster,
        int delta)
    {
        var m = cluster.Count;
        var score = 0;
        for (var pos = 0; pos < m; pos++)
        {
            var stubIdx = cluster[pos];
            var srcPos = ((pos + delta) % m + m) % m;
            var sym = rawPltSymbols[allStubs[cluster[srcPos]].StubAddress];
            var w = witnesses[stubIdx];

            if (w.StackCanaryFail >= 2 && w.ReturnsFloat == 0)
            {
                score += sym == "__stack_chk_fail" ? 120 : -150;
            }

            if (NoReturnAnalysis.AbiNoReturnImports.Contains(sym) && w.ReturnsFloat >= 2)
            {
                score -= 200;
            }

            if (sym == "__cxa_atexit" && w.MemcpySmallConstLen >= 2)
            {
                score -= 150;
            }

            if (sym is "memset" && w.MemsetZero >= 3 && w.StackCanaryFail == 0)
            {
                score += 60;
            }

            if (sym is "memcpy" or "memmove" && w.MemcpySmallConstLen >= 3 && w.MemcpySmallConstLen > w.MemsetZero * 4 && w.StackCanaryFail == 0)
            {
                score += 60;
            }

            if (sym is "modf" or "modff" && w.ModfOutPtr >= 2 && w.SincosOutPtrs == 0)
            {
                score += 50;
            }

            if (sym is "sincos" or "sincosf" && w.SincosOutPtrs >= 2)
            {
                score += 50;
            }
        }

        return score;
    }

    private static void SanitizePointContradictions(
        List<PltStubEntry> allStubs,
        StubWitness[] witnesses,
        Dictionary<ulong, string> result)
    {
        var maxExplicitCanaryFail = 0;
        for (var i = 0; i < allStubs.Count; i++)
        {
            if (result.TryGetValue(allStubs[i].StubAddress, out var cur)
                && cur == "__stack_chk_fail"
                && witnesses[i].ReturnsFloat == 0)
            {
                maxExplicitCanaryFail = Math.Max(maxExplicitCanaryFail, Math.Max(1, witnesses[i].StackCanaryFail));
            }
        }

        for (var i = 0; i < allStubs.Count; i++)
        {
            var addr = allStubs[i].StubAddress;
            var w = witnesses[i];
            result.TryGetValue(addr, out var existingLabel);

            if (w.StackCanaryFail >= 1
                && w.ReturnsFloat == 0
                && (w.MidBlockReturning == 0 || (w.StackCanaryFail >= 4 && w.StackCanaryFail > w.MidBlockReturning * 4))
                && (existingLabel is null || !NoReturnAnalysis.AbiNoReturnImports.Contains(existingLabel))
                && (maxExplicitCanaryFail == 0 || w.StackCanaryFail > maxExplicitCanaryFail))
            {
                result[addr] = "__stack_chk_fail";
                continue;
            }

            if (!result.TryGetValue(addr, out var label))
            {
                continue;
            }

            if (label == "__cxa_atexit" && w.MemcpySmallConstLen >= 2 && w.MemcpySmallConstLen > w.MemsetZero * 4)
            {
                result[addr] = "memcpy";
                continue;
            }

            // Never leave a NoReturn label on a stub structurally proven to return FP values or match out-pointer libm signatures.
            if (NoReturnAnalysis.AbiNoReturnImports.Contains(label))
            {
                if (w.SincosOutPtrs >= 2)
                {
                    result[addr] = "sincosf";
                }
                else if (w.ModfOutPtr >= 2)
                {
                    result[addr] = "modff";
                }
                else if (w.ReturnsFloat >= 1)
                {
                    result.Remove(addr);
                }
            }
        }
    }

    private static void RecoverStrippedEhStubs(
        IBinaryImage image,
        List<PltStubEntry> allStubs,
        Dictionary<ulong, int> stubIndexByAddr,
        StubWitness[] witnesses,
        Dictionary<ulong, string> result,
        bool hasUnlabeledStubs = true)
    {
        // 1. Recover (__cxa_allocate_exception, __cxa_throw) from paired allocation->throw call sites
        // (including single-caller Exception::Raise at FDE end and protector-scrambled .rela.plt labels):
        var hasValidExplicitPair = result.Any(kv => kv.Value == "__cxa_allocate_exception"
                && stubIndexByAddr.TryGetValue(kv.Key, out var ai)
                && witnesses[ai].AllocToThrowCandidate >= 1)
            && result.Any(kv => kv.Value == "__cxa_throw"
                && stubIndexByAddr.TryGetValue(kv.Key, out var ti)
                && witnesses[ti].MidBlockReturning == 0
                && witnesses[ti].ReturnsFloat == 0);
        if (!hasValidExplicitPair)
        {
            ulong bestAlloc = 0, bestThrow = 0;
            var bestScore = 0;
            for (var i = 0; i < allStubs.Count; i++)
            {
                var allocAddr = allStubs[i].StubAddress;
                if (witnesses[i].AllocToThrowCandidate < 1 || witnesses[i].ReturnsFloat > 0)
                {
                    continue;
                }

                foreach (var (throwAddr, count) in witnesses[i].PairedThrowStubs)
                {
                    if (!stubIndexByAddr.TryGetValue(throwAddr, out var throwIdx)
                        || witnesses[throwIdx].ReturnsFloat > 0
                        || witnesses[throwIdx].MidBlockReturning > 0)
                    {
                        continue;
                    }

                    var fdeEndCount = witnesses[i].PairedFdeEndThrowStubs.GetValueOrDefault(throwAddr);
                    var unlabeledPair = !result.ContainsKey(allocAddr) && !result.ContainsKey(throwAddr);
                    if (count < 2 && fdeEndCount < 1)
                    {
                        continue;
                    }

                    if (!unlabeledPair && fdeEndCount < 1)
                    {
                        continue;
                    }

                    var score = fdeEndCount * 100 + count * 10 + (unlabeledPair ? 5 : 0);
                    if (score > bestScore)
                    {
                        bestScore = score;
                        bestAlloc = allocAddr;
                        bestThrow = throwAddr;
                    }
                }
            }

            if (bestScore > 0)
            {
                result[bestAlloc] = "__cxa_allocate_exception";
                result[bestThrow] = "__cxa_throw";
            }
        }

        if (!hasUnlabeledStubs)
        {
            return;
        }

        // 2. Recover (__cxa_begin_catch, __cxa_end_catch, _Unwind_Resume) from LSDA landing pads:
        if (result.Values.Contains("__cxa_begin_catch", StringComparer.Ordinal)
            && result.Values.Contains("__cxa_end_catch", StringComparer.Ordinal))
        {
            return;
        }

        var beginVotes = new Dictionary<ulong, int>();
        var endVotes = new Dictionary<ulong, int>();
        var resumeVotes = new Dictionary<ulong, int>();
        var eh = EhFrameReader.Parse(image);
        var inspectedWithLsda = 0;

        foreach (var fde in eh.Fdes)
        {
            if (fde.LsdaAddress is not { } lsdaAddr || lsdaAddr == 0 || fde.AddressRange < 16)
            {
                continue;
            }

            if (++inspectedWithLsda > 1024)
            {
                break;
            }

            var lsda = EhFrameReader.TryReadLsda(image, lsdaAddr, fde.StartAddress, fde.EndAddress);
            if (lsda is null || lsda.CallSites.IsDefaultOrEmpty)
            {
                continue;
            }

            foreach (var site in lsda.CallSites)
            {
                if (site.LandingPad == 0 || site.IsCleanupOnly)
                {
                    continue;
                }

                // Catch landing pad (!IsCleanupOnly): scan up to 24 instructions from LandingPad for first unlabeled PLT bl
                // followed by dereferencing [x0] (`__cxa_begin_catch`) and subsequent 0-arg PLT bl (`__cxa_end_catch`).
                if (!image.TryReadBytes(site.LandingPad, 96, out var lpMem) || lpMem.Length < 96)
                {
                    continue;
                }

                var lpBuf = lpMem.Span;

                ulong? firstCatchStub = null;
                var derefedX0AfterFirst = false;
                for (var k = 0; k < 24; k++)
                {
                    var insn = BinaryPrimitives.ReadUInt32LittleEndian(lpBuf.Slice(k * 4, 4));
                    var insnPc = site.LandingPad + (ulong)(k * 4);
                    if ((insn >> 26) == 0b100101u) // bl
                    {
                        var imm = ((long)(int)(insn << 6) >> 6) * 4L;
                        if (imm < 0 && (ulong)(-imm) > insnPc) continue;
                        var callee = VeneerResolver.ResolveTarget(image, unchecked(insnPc + (ulong)imm), maxHops: 2);
                        if (!stubIndexByAddr.ContainsKey(callee))
                        {
                            continue;
                        }

                        if (firstCatchStub is null)
                        {
                            firstCatchStub = callee;
                        }
                        else if (derefedX0AfterFirst && callee != firstCatchStub.Value)
                        {
                            // Check if x0 was restored to an exception pointer before callee (cleanup _Unwind_Resume) or 0-arg (__cxa_end_catch)
                            var prevInsn = k > 0 ? BinaryPrimitives.ReadUInt32LittleEndian(lpBuf.Slice((k - 1) * 4, 4)) : 0u;
                            var setsX0FromSaved = (prevInsn & 0xFFE0FFE0u) == 0xAA0003E0u && (prevInsn & 0x1Fu) == 0u;
                            if (!setsX0FromSaved)
                            {
                                endVotes[callee] = endVotes.GetValueOrDefault(callee) + 1;
                            }
                            else
                            {
                                resumeVotes[callee] = resumeVotes.GetValueOrDefault(callee) + 1;
                            }

                            break;
                        }
                    }
                    else if (firstCatchStub is not null
                        && (insn & 0xBFC003E0u) == 0xB9400000u
                        && ((insn >> 5) & 0x1Fu) == 0u)
                    {
                        derefedX0AfterFirst = true;
                        beginVotes[firstCatchStub.Value] = beginVotes.GetValueOrDefault(firstCatchStub.Value) + 1;
                    }
                }
            }
        }

        ulong? chosenBegin = beginVotes
            .Where(kv => !result.ContainsKey(kv.Key) && kv.Value >= 3)
            .OrderByDescending(kv => kv.Value)
            .Select(kv => (ulong?)kv.Key)
            .FirstOrDefault();
        if (chosenBegin is { } beginAddr)
        {
            result.TryAdd(beginAddr, "__cxa_begin_catch");
        }

        ulong? chosenEnd = endVotes
            .Where(kv => !result.ContainsKey(kv.Key) && kv.Key != chosenBegin && kv.Value >= 2)
            .OrderByDescending(kv => kv.Value)
            .Select(kv => (ulong?)kv.Key)
            .FirstOrDefault();
        if (chosenEnd is { } endAddr)
        {
            result.TryAdd(endAddr, "__cxa_end_catch");
        }

        if (!result.Values.Contains("_Unwind_Resume", StringComparer.Ordinal))
        {
            ulong? chosenResume = resumeVotes
                .Where(kv => !result.ContainsKey(kv.Key) && kv.Value >= 3)
                .OrderByDescending(kv => kv.Value)
                .Select(kv => (ulong?)kv.Key)
                .FirstOrDefault();
            if (chosenResume is { } resumeAddr)
            {
                result.TryAdd(resumeAddr, "_Unwind_Resume");
            }
        }
    }

    private static bool IsScalarFpWrite(uint insn) =>
        (insn & 0x5F200000u) == 0x1E200000u // scalar FP data-processing / fmov / fcvt
        || (insn & 0x3F400000u) == 0x3D400000u; // ldr sN/dN, [xBase, #imm]

    private static bool ReadsFpResult0(uint insn) =>
        // Scalar FP op reading Rn==0 or Rm==0, or str s0/d0, [xBase, #off], or fmov wN/xN, s0/d0
        (((insn & 0x5F200000u) == 0x1E200000u) && ((((insn >> 5) & 0x1Fu) == 0u) || (((insn >> 16) & 0x1Fu) == 0u)))
        || ((insn & 0x3FC0001Fu) == 0x3D000000u); // str b0/h0/s0/d0/q0

    private static bool IsFunctionPrologueWord(uint insn) =>
        (insn & 0xFFC003FFu) == 0xA98003FDu // stp x29, x30, [sp, #-imm]! (pre-index)
        || ((insn & 0xFFC003E0u) == 0xA98003E0u) // stp xN, xM, [sp, #-imm]!
        || ((insn & 0xFF8003FFu) == 0xD10003FFu) // sub sp, sp, #imm
        || insn is 0xD503233Fu or 0xD503237Fu or 0xD503245Fu or 0xD50324DFu; // paciasp / pacibsp / bti c / bti jc

    private static bool IsBranchOrTrap(uint insn)
    {
        var op6 = insn >> 26;
        if (op6 is 0b000101u or 0b100101u) return true; // b / bl
        if ((insn & 0xFF000010u) == 0x54000000u) return true; // b.cond
        if ((insn & 0x7E000000u) is 0x34000000u or 0x36000000u) return true; // cbz/cbnz/tbz/tbnz
        if ((insn & 0xFE000000u) == 0xD6000000u) return true; // ret / br / blr
        if ((insn & 0xFFE0001Fu) == 0xD4200000u) return true; // brk
        return false;
    }
}
