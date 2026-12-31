using System.Buffers.Binary;
using System.Collections.Immutable;
using Khymics.Decompiler.Binary;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Disassembly;

public enum NoReturnProof
{
    /// <summary>函数体内根本到不了任何返回点。</summary>
    NoReachableReturn,

    /// <summary>唯一的出口是尾跳转到另一个已证不返回的函数。</summary>
    TailBranchToNoReturn,

    /// <summary>
    /// 动态导入的 PLT 桩，导入的符号是 Itanium C++ ABI / C 运行时声明为不返回的函数
    /// （<c>__cxa_throw</c>、<c>__cxa_rethrow</c>、<c>_Unwind_Resume</c>、<c>abort</c>……）。
    /// 桩自己只是一条间接跳转，看指令证不出来；名字来自 <c>.rela.plt</c>，是 ABI 约定，不是猜。
    /// </summary>
    AbiNoReturnImport,

    /// <summary>
    /// 函数展开项（FDE）末尾最后一条指令直接 <c>bl callee</c>（<c>callAddr + 4 == fde.EndAddress</c>），
    /// 且该调用点无任何 LSDA 捕获着陆垫：按 DWARF / AAPCS64 展开不变量，若 <c>callee</c> 正常返回将直接越过
    /// FDE 终点落入相邻无关函数序言，故编译器已在生成期静态证明 <c>callee</c> 必不返回。
    /// </summary>
    FdeTailCallTrap
}

public sealed record NoReturnAnalysisResult(
    ImmutableDictionary<ulong, NoReturnProof> Functions,
    int AnalyzedFunctions,
    int SkippedFunctions)
{
    public static NoReturnAnalysisResult Empty { get; } =
        new(ImmutableDictionary<ulong, NoReturnProof>.Empty, 0, 0);

    public ImmutableHashSet<ulong> Addresses => Functions.Keys.ToImmutableHashSet();
}

/// <summary>
/// 证明哪些函数不可能正常返回。这是纯目标侧事实：只看指令与展开表（ELF <c>.eh_frame</c> / PE <c>.pdata</c> /
/// Mach-O <c>__unwind_info</c>）给出的函数边界，不依赖符号名，也不给任何 helper 猜语义。
///
/// 不动点从悲观出发（先假设所有被调用者都会返回）并单调增长，因此每一步结论都可证；
/// 互相尾调用的一对会返回的函数不会被误判成不返回。
/// </summary>
public static class NoReturnAnalysis
{
    public const int DefaultMaximumFunctionBytes = 64 * 1024;

    /// <summary>ABI 声明为不返回的导入函数名（C++ ABI 的抛出 / 展开、C 运行时的终止）。</summary>
    public static readonly ImmutableHashSet<string> AbiNoReturnImports = ImmutableHashSet.Create(
        StringComparer.Ordinal,
        "__cxa_throw",
        "__cxa_rethrow",
        "__cxa_bad_cast",
        "__cxa_bad_typeid",
        "__cxa_throw_bad_array_new_length",
        "__cxa_throw_bad_new_array_length",
        "__cxa_pure_virtual",
        "__cxa_deleted_virtual",
        "__cxa_call_unexpected",
        "__clang_call_terminate",
        "_Unwind_Resume",
        "_ZSt9terminatev",
        "abort",
        "exit",
        "_exit",
        "_Exit",
        "quick_exit",
        "thrd_exit",
        "__stack_chk_fail",
        "__fortify_fatal",
        "__android_log_assert",
        "__ubsan_handle_builtin_unreachable",
        "__assert2",
        "__assert_fail",
        "err",
        "errx",
        "verr",
        "verrx",
        "pthread_exit",
        "longjmp",
        "siglongjmp");

    public static NoReturnAnalysisResult FromEhFrame(
        IBinaryImage image,
        int maximumFunctionBytes = DefaultMaximumFunctionBytes,
        IReadOnlyDictionary<ulong, string>? importStubs = null)
    {
        ArgumentNullException.ThrowIfNull(image);
        var fdes = EhFrameReader.Parse(image).Fdes;
        var seedSet = new HashSet<ulong>();
        if (importStubs is not null)
        {
            foreach (var pair in importStubs)
            {
                if (AbiNoReturnImports.Contains(pair.Value))
                {
                    seedSet.Add(pair.Key);
                }
            }
        }

        AddExportedNoReturnSeeds(image, seedSet);
        var seeds = seedSet;
        var lsdaAddresses = new Dictionary<ulong, ulong>();
        foreach (var fde in fdes)
        {
            if (fde.LsdaAddress is { } lsda and not 0)
            {
                lsdaAddresses.TryAdd(fde.StartAddress, lsda);
            }
        }

        return Analyze(
            image,
            fdes.Select(fde => (fde.StartAddress, fde.AddressRange)),
            maximumFunctionBytes,
            seeds,
            lsdaAddresses);
    }

    public static NoReturnAnalysisResult FromImage(
        IBinaryImage image,
        IInstructionDecoder? decoder = null,
        IExceptionRegionProvider? exceptionRegions = null,
        IUnwindReader? unwindReader = null,
        int maximumFunctionBytes = DefaultMaximumFunctionBytes,
        IReadOnlyDictionary<ulong, string>? importStubs = null)
    {
        ArgumentNullException.ThrowIfNull(image);
        var effectiveUnwind = unwindReader ?? new BinaryUnwindReader();
        var effectiveEh = exceptionRegions ?? ExceptionRegionProvider.Create(image);
        var bounds = effectiveUnwind.ReadFunctionBounds(image);

        var seedSet = new HashSet<ulong>();
        if (importStubs is not null)
        {
            foreach (var pair in importStubs)
            {
                if (AbiNoReturnImports.Contains(pair.Value))
                {
                    seedSet.Add(pair.Key);
                }
            }
        }
        else if (!image.Imports.IsDefaultOrEmpty)
        {
            foreach (var import in image.Imports)
            {
                if (import.VirtualAddress != 0
                    && (AbiNoReturnImports.Contains(import.Name) || AbiNoReturnImports.Contains(import.NormalizedName)))
                {
                    seedSet.Add(import.VirtualAddress);
                }
            }
        }

        AddExportedNoReturnSeeds(image, seedSet);
        IEnumerable<ulong>? seeds = seedSet;

        var lsdaAddresses = new Dictionary<ulong, ulong>();
        foreach (var fn in image.EnumerateFunctionBounds())
        {
            if (fn.LsdaAddress is { } lsda and not 0)
            {
                lsdaAddresses.TryAdd(fn.StartAddress, lsda);
            }
        }

        return Analyze(
            image,
            bounds.Select(pair => (pair.Key, pair.Value > pair.Key ? pair.Value - pair.Key : 0UL)),
            maximumFunctionBytes,
            seeds,
            lsdaAddresses,
            decoder,
            effectiveEh);
    }

    public static NoReturnAnalysisResult Analyze(
        IBinaryImage image,
        IEnumerable<(ulong Start, ulong Size)> functions,
        int maximumFunctionBytes = DefaultMaximumFunctionBytes,
        IEnumerable<ulong>? abiNoReturnImports = null,
        IReadOnlyDictionary<ulong, ulong>? lsdaByFunction = null,
        IInstructionDecoder? decoder = null,
        IExceptionRegionProvider? exceptionRegions = null,
        IInstructionFlowClassifier? flowClassifier = null)
    {
        ArgumentNullException.ThrowIfNull(image);
        ArgumentNullException.ThrowIfNull(functions);
        var alignment = TargetAbiSpec.InstructionAlignmentFor(image.Architecture);
        ArgumentOutOfRangeException.ThrowIfLessThan(maximumFunctionBytes, alignment);

        var ranges = new Dictionary<ulong, uint>();
        var thumbStarts = image.Architecture == BinaryArchitecture.Arm32 ? new HashSet<ulong>() : null;
        var skipped = 0;
        foreach (var (start, size) in functions)
        {
            if (size < (ulong)alignment
                || size > (ulong)maximumFunctionBytes
                || (alignment > 1 && size % (ulong)alignment != 0))
            {
                skipped++;
                continue;
            }

            // 同一入口出现多条 FDE 时取最小范围：多出来的部分不能假定属于该函数。
            var normStart = NormalizeAddress(image.Architecture, start);
            if (thumbStarts is not null && ((start & 1UL) != 0 || image.Format == BinaryFormat.Pe))
            {
                thumbStarts.Add(normStart);
            }

            var length = checked((uint)size);
            if (!ranges.TryGetValue(normStart, out var existing) || length < existing)
            {
                ranges[normStart] = length;
            }
        }

        if (thumbStarts is not null && !image.Symbols.IsDefaultOrEmpty)
        {
            foreach (var sym in image.Symbols)
            {
                if ((sym.VirtualAddress & 1UL) != 0)
                {
                    thumbStarts.Add(sym.VirtualAddress & ~1UL);
                }
            }
        }

        var proven = new Dictionary<ulong, NoReturnProof>();
        var dependents = new Dictionary<ulong, HashSet<ulong>>();
        var settled = new Queue<ulong>();
        foreach (var stub in abiNoReturnImports ?? [])
        {
            var normStub = NormalizeAddress(image.Architecture, stub);
            if (proven.TryAdd(normStub, NoReturnProof.AbiNoReturnImport))
            {
                settled.Enqueue(normStub);
            }
        }

        var useArm64FastPath = image.Architecture == BinaryArchitecture.AArch64
            && decoder is null or RawArm64Decoder or CapstoneArm64Decoder;

        var fdeTailTrapVotes = new Dictionary<ulong, int>();
        var midCallVotes = new Dictionary<ulong, int>();
        var mayReturnEntries = new HashSet<ulong>();

        if (useArm64FastPath && ranges.Count >= 1024)
        {
            var entries = ranges.OrderBy(pair => pair.Key).ToArray();
            var initialProven = new Dictionary<ulong, NoReturnProof>(proven);
            var outcomes = new (NoReturnProof? Proof, HashSet<ulong> Dependencies, HashSet<ulong>? TailTraps, HashSet<ulong>? MidCalls)[entries.Length];
            System.Threading.Tasks.Parallel.For(0, entries.Length, i =>
            {
                var (entryStart, entrySize) = entries[i];
                outcomes[i] = InspectEntryWithTailTraps(
                    image,
                    entryStart,
                    entrySize,
                    initialProven,
                    lsdaByFunction,
                    exceptionRegions,
                    decoder,
                    flowClassifier,
                    useArm64FastPath: true,
                    isThumb: false);
            });

            for (var i = 0; i < entries.Length; i++)
            {
                var start = entries[i].Key;
                var outcome = outcomes[i];
                foreach (var dependency in outcome.Dependencies)
                {
                    if (!dependents.TryGetValue(dependency, out var callers))
                    {
                        callers = [];
                        dependents[dependency] = callers;
                    }

                    callers.Add(start);
                }

                if (outcome.TailTraps is not null)
                {
                    foreach (var trap in outcome.TailTraps)
                    {
                        fdeTailTrapVotes[trap] = fdeTailTrapVotes.GetValueOrDefault(trap) + 1;
                    }
                }

                if (outcome.MidCalls is not null)
                {
                    foreach (var mid in outcome.MidCalls)
                    {
                        midCallVotes[mid] = midCallVotes.GetValueOrDefault(mid) + 1;
                    }
                }

                if (outcome.Proof is { } proof)
                {
                    proven[start] = proof;
                    settled.Enqueue(start);
                }
                else
                {
                    mayReturnEntries.Add(start);
                }
            }
        }
        else
        {
            foreach (var (start, size) in ranges)
            {
                var outcome = InspectEntryWithTailTraps(
                    image,
                    start,
                    size,
                    proven,
                    lsdaByFunction,
                    exceptionRegions,
                    decoder,
                    flowClassifier,
                    useArm64FastPath,
                    thumbStarts?.Contains(start) == true);
                foreach (var dependency in outcome.Dependencies)
                {
                    if (!dependents.TryGetValue(dependency, out var callers))
                    {
                        callers = [];
                        dependents[dependency] = callers;
                    }

                    callers.Add(start);
                }

                if (outcome.TailTraps is not null)
                {
                    foreach (var trap in outcome.TailTraps)
                    {
                        fdeTailTrapVotes[trap] = fdeTailTrapVotes.GetValueOrDefault(trap) + 1;
                    }
                }

                if (outcome.MidCalls is not null)
                {
                    foreach (var mid in outcome.MidCalls)
                    {
                        midCallVotes[mid] = midCallVotes.GetValueOrDefault(mid) + 1;
                    }
                }

                if (outcome.Proof is { } proof)
                {
                    proven[start] = proof;
                    settled.Enqueue(start);
                }
                else
                {
                    mayReturnEntries.Add(start);
                }
            }
        }

        // Seed proven FDE-tail trap targets (such as poisoned PLT stubs for __stack_chk_fail / __cxa_throw
        // and veneers wrapping them) when they lie in an executable segment with non-zero code, are not
        // themselves an in-image FDE with a reachable return, and overwhelmingly appear at FDE tails
        // (`callAddr + 4 == fde.EndAddress` — allowing rare mid-FDE cold trap blocks whose linear successor
        // happens to be the function epilogue before the stub is proven noreturn).
        foreach (var (trapTarget, tailVotes) in fdeTailTrapVotes)
        {
            var midVotes = midCallVotes.GetValueOrDefault(trapTarget);
            var isProvenTailTrap = tailVotes >= 1 && (midVotes == 0 || (tailVotes >= 4 && tailVotes > midVotes * 2));
            if (!isProvenTailTrap
                || proven.ContainsKey(trapTarget)
                || mayReturnEntries.Contains(trapTarget)
                || !VeneerResolver.IsValidExecutableTarget(image, trapTarget)
                || !image.TryReadUInt32(trapTarget, out var firstWord)
                || firstWord == 0)
            {
                continue;
            }

            if (proven.TryAdd(trapTarget, NoReturnProof.FdeTailCallTrap))
            {
                settled.Enqueue(trapTarget);
            }
        }

        while (settled.TryDequeue(out var address))
        {
            if (!dependents.TryGetValue(address, out var callers))
            {
                continue;
            }

            foreach (var caller in callers)
            {
                if (proven.ContainsKey(caller) || !ranges.TryGetValue(caller, out var size))
                {
                    continue;
                }

                if (InspectEntry(
                        image,
                        caller,
                        size,
                        proven,
                        lsdaByFunction,
                        exceptionRegions,
                        decoder,
                        flowClassifier,
                        useArm64FastPath,
                        thumbStarts?.Contains(caller) == true).Proof is { } proof)
                {
                    proven[caller] = proof;
                    settled.Enqueue(caller);
                }
            }
        }

        return new NoReturnAnalysisResult(
            proven.ToImmutableDictionary(),
            ranges.Count,
            skipped);
    }

    private static void AddExportedNoReturnSeeds(IBinaryImage image, HashSet<ulong> seeds)
    {
        if (image.Exports.IsEmpty)
        {
            return;
        }

        foreach (var export in image.Exports)
        {
            if (export.VirtualAddress == 0 || string.IsNullOrEmpty(export.Name))
            {
                continue;
            }

            var stripped = StructuralPltVerifier.StripSymbolVersion(export.Name);
            var trimmed = image.Format == BinaryFormat.MachO && stripped.Length > 1 && stripped[0] == '_'
                ? stripped[1..]
                : stripped;
            if (AbiNoReturnImports.Contains(stripped) || AbiNoReturnImports.Contains(trimmed))
            {
                seeds.Add(export.VirtualAddress);
            }
        }
    }

    private static (NoReturnProof? Proof, HashSet<ulong> Dependencies) InspectEntry(
        IBinaryImage image,
        ulong start,
        uint size,
        IReadOnlyDictionary<ulong, NoReturnProof> proven,
        IReadOnlyDictionary<ulong, ulong>? lsdaByFunction,
        IExceptionRegionProvider? exceptionRegions,
        IInstructionDecoder? decoder,
        IInstructionFlowClassifier? flowClassifier,
        bool useArm64FastPath,
        bool isThumb = false)
    {
        var (proof, deps, _, _) = InspectEntryWithTailTraps(
            image,
            start,
            size,
            proven,
            lsdaByFunction,
            exceptionRegions,
            decoder,
            flowClassifier,
            useArm64FastPath,
            isThumb);
        return (proof, deps);
    }

    private static (NoReturnProof? Proof, HashSet<ulong> Dependencies, HashSet<ulong>? TailTraps, HashSet<ulong>? MidCalls) InspectEntryWithTailTraps(
        IBinaryImage image,
        ulong start,
        uint size,
        IReadOnlyDictionary<ulong, NoReturnProof> proven,
        IReadOnlyDictionary<ulong, ulong>? lsdaByFunction,
        IExceptionRegionProvider? exceptionRegions,
        IInstructionDecoder? decoder,
        IInstructionFlowClassifier? flowClassifier,
        bool useArm64FastPath,
        bool isThumb = false)
    {
        var hasUnparsedLsda = false;
        LsdaTable? lsda = null;
        ImmutableArray<LsdaCallSite> providerSites = default;
        var altStart = image.Architecture == BinaryArchitecture.Arm32 ? (start | 1UL) : start;

        if (exceptionRegions is not null)
        {
            if (exceptionRegions.FunctionsWithUnparsedEh.Contains(start)
                || (altStart != start && exceptionRegions.FunctionsWithUnparsedEh.Contains(altStart)))
            {
                hasUnparsedLsda = true;
            }
            else if (exceptionRegions.TryGetRawRegions(start, out var rawSites)
                || (altStart != start && exceptionRegions.TryGetRawRegions(altStart, out rawSites)))
            {
                providerSites = rawSites;
            }
            else if (exceptionRegions.HasExceptionData(start)
                || (altStart != start && exceptionRegions.HasExceptionData(altStart))
                || (lsdaByFunction is not null
                    && (lsdaByFunction.ContainsKey(start)
                        || (altStart != start && lsdaByFunction.ContainsKey(altStart)))))
            {
                hasUnparsedLsda = true;
            }
        }
        else if (lsdaByFunction is not null
            && (lsdaByFunction.TryGetValue(start, out var addr)
                || (altStart != start && lsdaByFunction.TryGetValue(altStart, out addr))))
        {
            lsda = EhFrameReader.TryReadLsda(image, addr, start, checked(start + size));
            hasUnparsedLsda = lsda is null;
        }

        if (useArm64FastPath && providerSites.IsDefault)
        {
            return InspectArm64Fast(image, start, size, proven, lsda, hasUnparsedLsda);
        }

        if (useArm64FastPath)
        {
            return InspectArm64FastWithSites(image, start, size, proven, providerSites, hasUnparsedLsda);
        }

        var sites = !providerSites.IsDefault
            ? providerSites
            : lsda is not null
                ? lsda.CallSites
                : ImmutableArray<LsdaCallSite>.Empty;
        var (genProof, genDeps) = InspectGeneral(image, start, size, proven, sites, hasUnparsedLsda, decoder, flowClassifier, isThumb);
        return (genProof, genDeps, null, null);
    }

    private static (NoReturnProof? Proof, HashSet<ulong> Dependencies, HashSet<ulong>? TailTraps, HashSet<ulong>? MidCalls) InspectArm64Fast(
        IBinaryImage image,
        ulong start,
        uint size,
        IReadOnlyDictionary<ulong, NoReturnProof> proven,
        LsdaTable? lsda,
        bool hasUnparsedLsda) =>
        InspectArm64FastWithSites(
            image,
            start,
            size,
            proven,
            lsda is not null ? lsda.CallSites : ImmutableArray<LsdaCallSite>.Empty,
            hasUnparsedLsda);

    private static (NoReturnProof? Proof, HashSet<ulong> Dependencies, HashSet<ulong>? TailTraps, HashSet<ulong>? MidCalls) InspectArm64FastWithSites(
        IBinaryImage image,
        ulong start,
        uint size,
        IReadOnlyDictionary<ulong, NoReturnProof> proven,
        ImmutableArray<LsdaCallSite> callSites,
        bool hasUnparsedLsda)
    {
        var dependencies = new HashSet<ulong>();
        HashSet<ulong>? tailTraps = null;
        HashSet<ulong>? midCalls = null;
        ReadOnlySpan<byte> body;
        try
        {
            body = image.ReadBytes(start, checked((int)size)).Span;
        }
        catch (InvalidDataException)
        {
            return (null, dependencies, null, null);
        }

        var count = (int)(size / 4);
        Span<bool> stackReachesRet = count <= 256 ? stackalloc bool[count] : default;
        var reachesReturn = count <= 256 ? stackReachesRet : new bool[count];
        ComputeArm64ReturnReachability(body, start, size, count, proven, reachesReturn);

        var visited = new bool[count];
        var pending = new Stack<int>();
        pending.Push(0);
        var mayReturn = false;
        var leavesViaTailBranch = false;
        var hasCallSites = !callSites.IsDefaultOrEmpty;
        while (pending.TryPop(out var index))
        {
            if (index < 0 || index >= count || visited[index])
            {
                continue;
            }

            visited[index] = true;
            var address = checked(start + (ulong)(index * 4));
            var word = BinaryPrimitives.ReadUInt32LittleEndian(body[(index * 4)..]);
            // ARM64 陷阱指令 `brk #imm` (0xD4200000) / `udf #imm` (0x00000001..0x0000FFFF) 是不返回终结符；
            // 全零字 0x00000000 可能是零填充/未映射区，绝不当陷阱处理（保守视作可能返回）。
            if (word == 0)
            {
                mayReturn = true;
                continue;
            }

            if ((word & 0xFFE0001Fu) == 0xD4200000u || (word & 0xFFFF0000u) == 0x00000000u)
            {
                continue;
            }

            // 逐条看整个镜像：只要控制流类别，不建 DecodedInstruction（见 ClassifyControlFlow）。
            var flow = RawArm64Decoder.ClassifyControlFlow(word, address, out var destination);
            var isLast = index + 1 >= count;

            switch (flow)
            {
                case RawControlFlow.Trap:
                    continue;
                case RawControlFlow.Return:
                case RawControlFlow.IndirectBranch:
                    mayReturn = true;
                    continue;
                case RawControlFlow.Call:
                case RawControlFlow.IndirectCall:
                    var coveredByLandingPad = false;
                    if (hasUnparsedLsda)
                    {
                        mayReturn = true;
                        coveredByLandingPad = true;
                    }
                    else if (hasCallSites)
                    {
                        foreach (var site in callSites)
                        {
                            if (site.LandingPad != 0 && site.Covers(address))
                            {
                                coveredByLandingPad = true;
                                if (site.LandingPad >= start && site.LandingPad - start < size)
                                {
                                    pending.Push((int)((site.LandingPad - start) / 4));
                                }
                                else
                                {
                                    mayReturn = true;
                                }
                            }
                        }
                    }

                    if (flow == RawControlFlow.Call)
                    {
                        var canonicalCall = VeneerResolver.ResolveTarget(image, destination);
                        dependencies.Add(destination);
                        if (canonicalCall != destination)
                        {
                            dependencies.Add(canonicalCall);
                        }

                        if (!coveredByLandingPad && size >= 8 && isLast)
                        {
                            tailTraps ??= [];
                            tailTraps.Add(destination);
                            if (canonicalCall != destination)
                            {
                                tailTraps.Add(canonicalCall);
                            }
                        }
                        else if (!isLast && reachesReturn[index + 1])
                        {
                            midCalls ??= [];
                            midCalls.Add(destination);
                            if (canonicalCall != destination)
                            {
                                midCalls.Add(canonicalCall);
                            }
                        }

                        if (proven.ContainsKey(destination) || proven.ContainsKey(canonicalCall))
                        {
                            continue;
                        }
                    }

                    if (!isLast)
                    {
                        pending.Push(index + 1);
                    }

                    continue;
            }

            var unconditional = flow == RawControlFlow.Branch;
            if (unconditional || flow == RawControlFlow.ConditionalBranch)
            {
                if (destination >= start && destination - start < size)
                {
                    pending.Push((int)((destination - start) / 4));
                }
                else
                {
                    var canonicalBranch = VeneerResolver.ResolveTarget(image, destination);
                    dependencies.Add(destination);
                    if (canonicalBranch != destination)
                    {
                        dependencies.Add(canonicalBranch);
                    }

                    if (proven.ContainsKey(destination) || proven.ContainsKey(canonicalBranch))
                    {
                        leavesViaTailBranch = true;
                    }
                    else
                    {
                        mayReturn = true;
                    }
                }

                if (unconditional)
                {
                    continue;
                }
            }

            if (isLast)
            {
                mayReturn = true;
                continue;
            }

            pending.Push(index + 1);
        }

        if (mayReturn)
        {
            return (null, dependencies, tailTraps, midCalls);
        }

        return (
            leavesViaTailBranch
                ? NoReturnProof.TailBranchToNoReturn
                : NoReturnProof.NoReachableReturn,
            dependencies,
            tailTraps,
            midCalls);
    }

    /// <summary>
    /// Computes intra-FDE backward reachability to any instruction that can return or tail-exit the FDE,
    /// distinguishing cold post-<c>ret</c> trap clusters (<c>.Lchk_fail: bl __stack_chk_fail; .Lnull: bl raise_null</c>)
    /// from genuinely returning mid-function calls.
    /// </summary>
    private static void ComputeArm64ReturnReachability(
        ReadOnlySpan<byte> body,
        ulong start,
        uint size,
        int count,
        IReadOnlyDictionary<ulong, NoReturnProof> proven,
        Span<bool> reachesReturn)
    {
        var hasBackwardBranch = false;
        for (var pass = 0; pass < 8; pass++)
        {
            var changed = false;
            for (var i = count - 1; i >= 0; i--)
            {
                if (reachesReturn[i])
                {
                    continue;
                }

                var word = BinaryPrimitives.ReadUInt32LittleEndian(body[(i * 4)..]);
                if (word == 0)
                {
                    reachesReturn[i] = true;
                    changed = true;
                    continue;
                }

                if ((word & 0xFFE0001Fu) == 0xD4200000u || (word & 0xFFFF0000u) == 0x00000000u)
                {
                    continue;
                }

                var address = checked(start + (ulong)(i * 4));
                var flow = RawArm64Decoder.ClassifyControlFlow(word, address, out var dest);
                var nextReaches = false;
                switch (flow)
                {
                    case RawControlFlow.Trap:
                        break;
                    case RawControlFlow.Return:
                    case RawControlFlow.IndirectBranch:
                        nextReaches = true;
                        break;
                    case RawControlFlow.Branch:
                    case RawControlFlow.ConditionalBranch:
                        if (dest >= start && dest - start < size)
                        {
                            var destIdx = (int)((dest - start) / 4);
                            if (destIdx <= i)
                            {
                                hasBackwardBranch = true;
                            }

                            if (reachesReturn[destIdx])
                            {
                                nextReaches = true;
                            }
                        }
                        else if (!proven.ContainsKey(dest))
                        {
                            nextReaches = true;
                        }

                        if (!nextReaches && flow == RawControlFlow.ConditionalBranch)
                        {
                            nextReaches = i + 1 >= count || reachesReturn[i + 1];
                        }

                        break;
                    case RawControlFlow.Call:
                        if (!proven.ContainsKey(dest) && i + 1 < count && reachesReturn[i + 1])
                        {
                            nextReaches = true;
                        }

                        break;
                    case RawControlFlow.IndirectCall:
                        if (i + 1 < count && reachesReturn[i + 1])
                        {
                            nextReaches = true;
                        }

                        break;
                    default:
                        nextReaches = i + 1 >= count || reachesReturn[i + 1];
                        break;
                }

                if (nextReaches)
                {
                    reachesReturn[i] = true;
                    changed = true;
                }
            }

            if (!changed || !hasBackwardBranch)
            {
                break;
            }
        }
    }

    private static (NoReturnProof? Proof, HashSet<ulong> Dependencies) InspectGeneral(
        IBinaryImage image,
        ulong start,
        uint size,
        IReadOnlyDictionary<ulong, NoReturnProof> proven,
        ImmutableArray<LsdaCallSite> callSites,
        bool hasUnparsedLsda,
        IInstructionDecoder? decoder,
        IInstructionFlowClassifier? flowClassifier,
        bool isThumb = false)
    {
        var dependencies = new HashSet<ulong>();
        var effectiveStart = image.Architecture == BinaryArchitecture.Arm32 ? (start & ~1UL) : start;
        if (decoder is null)
        {
            return (null, dependencies);
        }

        var classifier = flowClassifier
            ?? MachineAnalysisBackendRegistry.TryGetFlowClassifier(image.Architecture)
            ?? Arm64InstructionFlowClassifier.Instance;

        if (!image.TryReadBytes(effectiveStart, checked((int)size), out var body))
        {
            return (null, dependencies);
        }

        var decodeStart = image.Architecture == BinaryArchitecture.Arm32 && isThumb
            ? (effectiveStart | 1UL)
            : effectiveStart;
        var decodeResult = decoder.Decode(body.Span, decodeStart);
        var instructions = decodeResult.Instructions;
        if (instructions.IsEmpty && decodeStart != effectiveStart)
        {
            // 测试替身解码器可能仅按已归一化的偶数地址查表；若按奇数 Thumb 入口未解出指令，则回退到归一化起始地址。
            decodeResult = decoder.Decode(body.Span, effectiveStart);
            instructions = decodeResult.Instructions;
        }

        if (!decodeResult.Success || instructions.IsEmpty)
        {
            return (null, dependencies);
        }

        var indexByAddress = new Dictionary<ulong, int>(instructions.Length);
        for (var i = 0; i < instructions.Length; i++)
        {
            indexByAddress[instructions[i].Address] = i;
        }

        var end = checked(effectiveStart + size);
        var visited = new bool[instructions.Length];
        var pending = new Stack<int>();
        pending.Push(0);
        var mayReturn = false;
        var leavesViaTailBranch = false;

        while (pending.TryPop(out var index))
        {
            if (index < 0 || index >= instructions.Length || visited[index])
            {
                continue;
            }

            visited[index] = true;
            var instruction = instructions[index];
            var mnemonic = instruction.NormalizedMnemonic;
            // SKIPDATA 产出的伪指令绝不能当成陷阱，保守认为可能返回。
            if (mnemonic is ".byte" or ".word" or ".short" or ".long" || (instruction.Id == 0 && mnemonic.StartsWith('.')))
            {
                mayReturn = true;
                continue;
            }

            var flow = classifier.Classify(instruction);
            var destination = classifier.GetTarget(instruction);
            var isLast = index + 1 >= instructions.Length || instruction.NextAddress != instructions[index + 1].Address;

            switch (flow)
            {
                case MachineFlowKind.Trap:
                    continue;
                case MachineFlowKind.Return:
                case MachineFlowKind.IndirectBranch:
                    mayReturn = true;
                    continue;
                case MachineFlowKind.DirectCall:
                case MachineFlowKind.IndirectCall:
                    if (hasUnparsedLsda)
                    {
                        mayReturn = true;
                    }
                    else if (!callSites.IsDefaultOrEmpty)
                    {
                        foreach (var site in callSites)
                        {
                            if (site.LandingPad != 0 && site.Covers(instruction.Address))
                            {
                                var lpNormalized = image.Architecture == BinaryArchitecture.Arm32
                                    ? (site.LandingPad & ~1UL)
                                    : site.LandingPad;
                                if (indexByAddress.TryGetValue(lpNormalized, out var lpIndex))
                                {
                                    pending.Push(lpIndex);
                                }
                                else
                                {
                                    mayReturn = true;
                                }
                            }
                        }
                    }

                    if (flow == MachineFlowKind.DirectCall && destination is { } callee)
                    {
                        var calleeNorm = image.Architecture == BinaryArchitecture.Arm32 ? (callee & ~1UL) : callee;
                        var canonicalCallee = VeneerResolver.ResolveTarget(image, calleeNorm);
                        dependencies.Add(calleeNorm);
                        if (canonicalCallee != calleeNorm)
                        {
                            dependencies.Add(canonicalCallee);
                        }

                        if (proven.ContainsKey(calleeNorm) || proven.ContainsKey(canonicalCallee))
                        {
                            continue;
                        }
                    }

                    if (!isLast)
                    {
                        pending.Push(index + 1);
                    }

                    continue;
            }

            if (flow is MachineFlowKind.DirectBranch or MachineFlowKind.Conditional)
            {
                var unconditional = flow == MachineFlowKind.DirectBranch;
                if (destination is { } target)
                {
                    var targetNorm = image.Architecture == BinaryArchitecture.Arm32 ? (target & ~1UL) : target;
                    if (targetNorm >= effectiveStart && targetNorm < end)
                    {
                        if (indexByAddress.TryGetValue(targetNorm, out var targetIdx))
                        {
                            pending.Push(targetIdx);
                        }
                        else
                        {
                            // 方法体内落到指令边界之外，保守认为可能返回。
                            mayReturn = true;
                        }
                    }
                    else
                    {
                        var canonicalTarget = VeneerResolver.ResolveTarget(image, targetNorm);
                        dependencies.Add(targetNorm);
                        if (canonicalTarget != targetNorm)
                        {
                            dependencies.Add(canonicalTarget);
                        }

                        if (proven.ContainsKey(targetNorm) || proven.ContainsKey(canonicalTarget))
                        {
                            leavesViaTailBranch = true;
                        }
                        else
                        {
                            mayReturn = true;
                        }
                    }
                }
                else
                {
                    mayReturn = true;
                }

                if (unconditional)
                {
                    continue;
                }
            }

            if (isLast)
            {
                mayReturn = true;
                continue;
            }

            pending.Push(index + 1);
        }

        if (mayReturn)
        {
            return (null, dependencies);
        }

        return (
            leavesViaTailBranch
                ? NoReturnProof.TailBranchToNoReturn
                : NoReturnProof.NoReachableReturn,
            dependencies);
    }

    private static ulong NormalizeAddress(BinaryArchitecture architecture, ulong address) =>
        architecture == BinaryArchitecture.Arm32 ? (address & ~1UL) : address;
}
