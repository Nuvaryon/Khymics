using System.Buffers.Binary;
using System.Collections.Immutable;
using Khymics.Decompiler.Binary;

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
    AbiNoReturnImport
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
/// 证明哪些函数不可能正常返回。这是纯目标侧事实：只看指令与 <c>.eh_frame</c> 给出的
/// 函数边界，不依赖符号名，也不给任何 helper 猜语义。
///
/// 一个函数“可能返回”当且仅当从入口可以到达下列之一：
/// <list type="bullet">
/// <item><c>ret</c> / <c>eret</c>；</item>
/// <item><c>br</c>（间接跳转，目标未知，可能跳到会返回的函数）；</item>
/// <item>越出函数边界的跳转，且目标函数可能返回；</item>
/// <item>在**非调用**指令之后掉出函数尾（边界可疑，保守处理）。</item>
/// </list>
///
/// 紧跟在 <c>bl</c>/<c>blr</c> 之后掉出函数尾**不算**返回：那里既没有 epilogue 也没有
/// <c>ret</c>，控制流不可能沿正常路径回到调用者。这正是编译器为 noreturn 调用生成的收尾。
///
/// 不动点从悲观出发（先假设所有被调用者都会返回）并单调增长，因此每一步结论都可证；
/// 互相尾调用的一对会返回的函数不会被误判成不返回。
/// </summary>
public static class NoReturnAnalysis
{
    private const int DefaultMaximumFunctionBytes = 64 * 1024;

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
        ElfImage image,
        int maximumFunctionBytes = DefaultMaximumFunctionBytes,
        IReadOnlyDictionary<ulong, string>? importStubs = null)
    {
        ArgumentNullException.ThrowIfNull(image);
        var fdes = EhFrameReader.Parse(image).Fdes;
        var seeds = importStubs?
            .Where(pair => AbiNoReturnImports.Contains(pair.Value))
            .Select(pair => pair.Key);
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

    public static NoReturnAnalysisResult Analyze(
        ElfImage image,
        IEnumerable<(ulong Start, ulong Size)> functions,
        int maximumFunctionBytes = DefaultMaximumFunctionBytes,
        IEnumerable<ulong>? abiNoReturnImports = null,
        IReadOnlyDictionary<ulong, ulong>? lsdaByFunction = null)
    {
        ArgumentNullException.ThrowIfNull(image);
        ArgumentNullException.ThrowIfNull(functions);
        ArgumentOutOfRangeException.ThrowIfLessThan(maximumFunctionBytes, 4);

        var ranges = new Dictionary<ulong, uint>();
        var skipped = 0;
        foreach (var (start, size) in functions)
        {
            if (size < 4 || size > (ulong)maximumFunctionBytes || size % 4 != 0)
            {
                skipped++;
                continue;
            }

            // 同一入口出现多条 FDE 时取最小范围：多出来的部分不能假定属于该函数。
            var length = checked((uint)size);
            if (!ranges.TryGetValue(start, out var existing) || length < existing)
            {
                ranges[start] = length;
            }
        }

        var proven = new Dictionary<ulong, NoReturnProof>();
        var dependents = new Dictionary<ulong, HashSet<ulong>>();
        var settled = new Queue<ulong>();
        foreach (var stub in abiNoReturnImports ?? [])
        {
            if (proven.TryAdd(stub, NoReturnProof.AbiNoReturnImport))
            {
                settled.Enqueue(stub);
            }
        }

        foreach (var (start, size) in ranges)
        {
            var hasUnparsedLsda = false;
            LsdaTable? lsda = null;
            if (lsdaByFunction is not null && lsdaByFunction.TryGetValue(start, out var addr))
            {
                lsda = EhFrameReader.TryReadLsda(image, addr, start, checked(start + size));
                hasUnparsedLsda = lsda is null;
            }

            var outcome = Inspect(image, start, size, proven, lsda, hasUnparsedLsda);
            foreach (var dependency in outcome.Dependencies)
            {
                if (!dependents.TryGetValue(dependency, out var callers))
                {
                    callers = [];
                    dependents[dependency] = callers;
                }

                callers.Add(start);
            }

            if (outcome.Proof is { } proof)
            {
                proven[start] = proof;
                settled.Enqueue(start);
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

                var hasUnparsedLsda = false;
                LsdaTable? lsda = null;
                if (lsdaByFunction is not null && lsdaByFunction.TryGetValue(caller, out var addr))
                {
                    lsda = EhFrameReader.TryReadLsda(image, addr, caller, checked(caller + size));
                    hasUnparsedLsda = lsda is null;
                }

                if (Inspect(image, caller, size, proven, lsda, hasUnparsedLsda).Proof is { } proof)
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

    private static (NoReturnProof? Proof, HashSet<ulong> Dependencies) Inspect(
        ElfImage image,
        ulong start,
        uint size,
        IReadOnlyDictionary<ulong, NoReturnProof> proven,
        LsdaTable? lsda = null,
        bool hasUnparsedLsda = false)
    {
        var dependencies = new HashSet<ulong>();
        ReadOnlySpan<byte> body;
        try
        {
            body = image.ReadBytes(start, checked((int)size)).Span;
        }
        catch (InvalidDataException)
        {
            return (null, dependencies);
        }

        var count = (int)(size / 4);
        var visited = new bool[count];
        var pending = new Stack<int>();
        pending.Push(0);
        var mayReturn = false;
        var leavesViaTailBranch = false;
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
                case RawControlFlow.Return:
                case RawControlFlow.IndirectBranch:
                    mayReturn = true;
                    continue;
                case RawControlFlow.Call:
                case RawControlFlow.IndirectCall:
                    // 若函数声明了 LSDA 但解析失败，保守认为异常可能被未解析的 catch 捕获并正常返回，绝不误判为 noreturn！
                    if (hasUnparsedLsda)
                    {
                        mayReturn = true;
                    }
                    // 若该调用处于 LSDA try 区间内，即使被调方是 __cxa_throw/noreturn，异常也会沿异常边落入本函数的 catch 落地点并可能正常返回！
                    else if (lsda is not null)
                    {
                        foreach (var site in lsda.CallSites)
                        {
                            if (site.LandingPad != 0 && site.Covers(address))
                            {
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
                        dependencies.Add(destination);
                        if (proven.ContainsKey(destination))
                        {
                            continue;
                        }
                    }

                    // 尾部的调用后面既无 epilogue 也无 ret，控制流回不到调用者。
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
                    dependencies.Add(destination);
                    if (proven.ContainsKey(destination))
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
                // 普通指令之后掉出函数尾：边界可疑，保守认为可能返回。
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
}
