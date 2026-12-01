using System.Collections.Concurrent;
using System.Collections.Immutable;
using Khymics.Decompiler.Binary;
using Khymics.Decompiler.Disassembly;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Pipeline;

/// <summary>
/// 按机器码判被调函数入口上哪几个传参寄存器（x0–x8、v0–v7）的值会被用到。
///
/// 从入口顺着控制流往下走，带着「到这里还原封不动的入口寄存器」这个集合：指令读到其中哪颗，哪颗就是被用了；写掉的从集合里拿走；
/// 条件分支两边都走，汇合处取并集。集合空了，或者剩下的都已经算读了，这条路就不用再走。
/// <c>bl</c> 按 AAPCS64 办：被调方读哪几颗看它自己的入口（递归），回来之后调用方保存的寄存器都不作数了，只有被它原样带回的返回寄存器还算原值；
/// <c>b</c> 接着往目标走（尾调用也一样——那边读的就是这边传的）。<c>blr</c> / <c>br</c>、不认识的编码、读不到的地址：剩下的全算读。
/// 走到 <c>ret</c> 时还原封不动的返回寄存器记成「原样带回」——调用方读结果时那就是它传进去的值。
///
/// 只解码寄存器读写（<see cref="Arm64RegisterAccess"/>），不看 Unity 版本；导入函数（PLT 桩是一次间接跳转，看不出来）按名字查平台定死的原型，
/// 别的函数名一概不认。指令看多了就说判不出。
/// </summary>
internal sealed class ElfEntryRegisterUse(
    ElfImage image,
    Func<ulong, string?>? importName = null,
    int maximumInstructions = 1024,
    IInstructionDecoder? decoder = null,
    Func<ulong, (uint General, uint Vector)?>? signatureBound = null,
    Func<ulong, ulong, (uint General, uint Vector)?>? indirectTargetBound = null) : IEntryRegisterUse
{
    /// <summary>导入函数的名字取镜像自己的 PLT 重定位。</summary>
    /// <param name="decoder">解跳转表用的完整解码器（见 <see cref="JumpTableTargets"/>）；没有就把 <c>br</c> 一律当成目标不明。</param>
    /// <param name="signatureBound">可选的托管签名传参寄存器上界（<see cref="ManagedEntryRegisterBound"/>），用于截断间接调用导致的保守污染。</param>
    /// <param name="indirectTargetBound">可选的内联委托等间接尾调用（<c>br</c>）目标签名寄存器掩码，避免把不读浮点的委托尾调误判为读取全部未覆写向量寄存器。</param>
    public static ElfEntryRegisterUse ForImage(
        ElfImage image,
        IInstructionDecoder? decoder = null,
        Func<ulong, (uint General, uint Vector)?>? signatureBound = null,
        Func<ulong, ulong, (uint General, uint Vector)?>? indirectTargetBound = null)
    {
        var imports = ElfPltSymbols.FromImage(image);
        return new ElfEntryRegisterUse(image, imports.GetValueOrDefault, decoder: decoder, signatureBound: signatureBound, indirectTargetBound: indirectTargetBound);
    }

    private const uint Generals = 0x1FF;
    private const uint Vectors = 0xFF;
    private const uint ReturnGenerals = 0x3;
    private const uint ReturnVectors = 0xF;
    private const int VectorShift = 16;
    private const uint Everything = Generals | Vectors << VectorShift;

    /// <summary>只为护住调用栈：一条「入口寄存器还没死就又调下去」的链长不到这个数。</summary>
    private const int MaximumDepth = 64;

    private readonly ElfImage _image = image ?? throw new ArgumentNullException(nameof(image));

    /// <summary>直接问到的入口的答案。</summary>
    private readonly ConcurrentDictionary<ulong, EntryRegisterUse?> _answers = new();

    /// <summary>
    /// 一路上没碰到递归算出来的：从哪个入口问到它都是这个结果，可以给别的入口当被调方用。
    /// 够得着递归环的函数，结果随「从谁问起」而变（环在哪一层合上，哪一层就保守），只当那一次的答案，不进这张表——
    /// 不然同一份镜像先问谁后问谁会得出不同的输出。
    /// </summary>
    private readonly ConcurrentDictionary<ulong, EntryRegisterUse?> _settled = new();

    /// <summary>IL2CPP_TRACE_ENTRYUSE=1：每个问到的入口打一行结果，连同把寄存器保守算成读的原因（间接调用、没认的导入、不认识的编码、截断）。</summary>
    private static readonly bool s_trace = Environment.GetEnvironmentVariable("IL2CPP_TRACE_ENTRYUSE") == "1";

    public EntryRegisterUse? EntryUse(ulong target) => _answers.GetOrAdd(target, Answer);

    private EntryRegisterUse? Answer(ulong entry)
    {
        var why = s_trace ? new List<string>() : null;
        var use = Use(entry, [], out _, why);
        if (why is not null)
        {
            Console.Error.WriteLine(
                $"[entry-use] 0x{entry:X} "
                + (use is { } known ? $"x={known.General:X} v={known.Vector:X} 带回 x={known.ReturnedGeneral:X} v={known.ReturnedVector:X} 写过 x={known.WrittenGeneral:X} v={known.WrittenVector:X}" : "判不出")
                + (why.Count > 0 ? "  " + string.Join(" ", why.Distinct().Take(6)) : ""));
        }

        return use;
    }

    private EntryRegisterUse? Use(ulong entry, HashSet<ulong> active, out bool truncated, List<string>? why)
    {
        truncated = false;
        if (_settled.TryGetValue(entry, out var settled))
        {
            return settled;
        }

        if (importName?.Invoke(entry) is { } import)
        {
            var imported = ImportUse(import);
            if (imported is null)
            {
                why?.Add($"导入:{import}");
            }

            return _settled[entry] = imported;
        }

        if (active.Count >= MaximumDepth || !active.Add(entry))
        {
            why?.Add(active.Contains(entry) ? $"递归@0x{entry:X}" : $"太深@0x{entry:X}");
            truncated = true;
            return signatureBound?.Invoke(entry) is { } bounded
                ? new EntryRegisterUse(bounded.General & Generals, bounded.Vector & Vectors, 0, 0, ReturnGenerals, ReturnVectors)
                : null;
        }

        var use = Scan(entry, active, out truncated, why);
        active.Remove(entry);
        if (!truncated)
        {
            _settled[entry] = use;
        }

        return use;
    }

    private EntryRegisterUse? Scan(ulong entry, HashSet<ulong> active, out bool truncated, List<string>? why)
    {
        truncated = false;
        uint read = 0;
        uint returned = 0;
        uint written = 0;
        var count = 0;
        var seen = new Dictionary<ulong, uint>();
        var pending = new Stack<(ulong Address, uint Intact)>();
        pending.Push((entry, Everything));
        while (pending.TryPop(out var path))
        {
            var (address, intact) = path;
            while (true)
            {
                // 每颗寄存器各走各的：这一处已经带着它走过，或者它已经算读了，就不用再带。
                seen.TryGetValue(address, out var before);
                intact &= ~(before | read);
                if (intact == 0)
                {
                    break;
                }

                seen[address] = before | intact;
                if (++count > maximumInstructions)
                {
                    why?.Add($"指令太多@0x{entry:X}");
                    return signatureBound?.Invoke(entry) is { } bounded
                        ? new EntryRegisterUse(bounded.General & Generals, bounded.Vector & Vectors, 0, 0, ReturnGenerals, ReturnVectors)
                        : null;
                }

                if (!_image.TryReadUInt32(address, out var word)
                    || Arm64RegisterAccess.Classify(word, address) is not { Flow: not Arm64RegisterFlow.Unknown } access)
                {
                    why?.Add($"不认识@0x{address:X}");
                    read |= intact;
                    break;
                }

                read |= intact & Pack(access.GeneralReads, access.VectorReads);
                intact &= ~Pack(access.GeneralWrites, access.VectorWrites);
                written |= Pack(access.GeneralWrites, access.VectorWrites);
                if (access.Flow == Arm64RegisterFlow.Next)
                {
                    address += 4;
                    continue;
                }

                if (access.Flow == Arm64RegisterFlow.ConditionalJump)
                {
                    pending.Push((access.Target, intact));
                    address += 4;
                    continue;
                }

                if (access.Flow == Arm64RegisterFlow.Jump
                    && importName?.Invoke(access.Target) is null
                    && (access.Target == entry || signatureBound?.Invoke(access.Target) is null))
                {
                    address = access.Target;
                    continue;
                }

                if (access.Flow is Arm64RegisterFlow.Jump or Arm64RegisterFlow.Call)
                {
                    var known = Use(access.Target, active, out var cut, why);
                    truncated |= cut;
                    if (known is not { } callee)
                    {
                        why?.Add($"被调方判不出@0x{address:X}");
                        read |= intact;
                        break;
                    }

                    read |= intact & Pack(callee.General, callee.Vector);
                    intact &= Pack(callee.ReturnedGeneral, callee.ReturnedVector);
                    written |= Pack(callee.WrittenGeneral, callee.WrittenVector);
                    if (access.Flow == Arm64RegisterFlow.Call)
                    {
                        address += 4;
                        continue;
                    }

                    returned |= intact;
                    break;
                }

                if (access.Flow == Arm64RegisterFlow.Return)
                {
                    returned |= intact;
                }
                else if (access.Flow == Arm64RegisterFlow.IndirectJump && JumpTableTargets(entry, address) is { } cases)
                {
                    // switch 的跳转表：每个 case 的目标都接着走，和条件分支一样（default 那一路是前面的 b.hi，已经在走了）。
                    foreach (var target in cases)
                    {
                        pending.Push((target, intact));
                    }
                }
                else if (access.Flow == Arm64RegisterFlow.IndirectJump && indirectTargetBound?.Invoke(entry, address) is { } targetMask)
                {
                    read |= intact & Pack(targetMask.General, targetMask.Vector);
                }
                else if (access.Flow != Arm64RegisterFlow.Trap)
                {
                    why?.Add($"间接@0x{address:X}");
                    read |= intact;
                }

                break;
            }
        }

        if (signatureBound?.Invoke(entry) is { } entryBound)
        {
            read &= Pack(entryBound.General, entryBound.Vector);
        }

        returned &= ~read;
        return new EntryRegisterUse(
            read & Generals,
            read >> VectorShift & Vectors,
            returned & ReturnGenerals,
            returned >> VectorShift & ReturnVectors,
            written & ReturnGenerals,
            written >> VectorShift & ReturnVectors);
    }

    private static uint Pack(uint general, uint vector) => general & Generals | (vector & Vectors) << VectorShift;

    /// <summary>解跳转表时往回看的指令条数：<c>cmp / b.hi / adrp / add / adr / ldrb / add / br</c> 八条，中间常夹几条别的。</summary>
    private const int JumpTableWindow = 24;

    /// <summary>
    /// <c>br</c> 是 clang 的紧凑跳转表（switch）时各 case 的目标；不是（经指针的尾调用）或解不出为 null——那时照旧把还没死的入口寄存器全算读。
    /// 认表用解方法体时的同一份实现（<see cref="Arm64JumpTableResolver"/>：上界取自 <c>cmp</c>、表项从镜像里读、目标必须在函数里），
    /// 这里只给它 <c>br</c> 之前的一段指令。以前凡是有 switch 的被调方，走到 <c>br</c> 就把 x0–x7 全算成读：
    /// 「被调方读 this」于是成了真的，调用点上明明没给值的接收者（上一次调用留在 x0 里的东西）被当成真接收者留着
    /// （Json.NET SerializeDictionary：<c>GetPropertyName(writer, …)</c> 写成 <c>contract.GetPropertyName(writer, …)</c>）。
    /// </summary>
    private IReadOnlyList<ulong>? JumpTableTargets(ulong entry, ulong branch)
    {
        if (decoder is null || branch < entry)
        {
            return null;
        }

        var start = branch - entry >= (JumpTableWindow - 1) * 4UL ? branch - (JumpTableWindow - 1) * 4UL : entry;
        ImmutableArray<DecodedInstruction> window;
        try
        {
            window = decoder.Decode(_image.ReadBytes(start, checked((int)(branch + 4 - start))).Span, start).Instructions;
        }
        catch (InvalidDataException)
        {
            return null;
        }

        if (window.IsDefaultOrEmpty || window[^1].Address != branch)
        {
            return null;
        }

        // 函数到哪里结束这里不知道：目标不许落在入口之前，也不许离入口太远（1 MiB 以外的不是同一个函数）。
        var table = Arm64JumpTableResolver.TryResolve(_image, window, new MethodBoundary(entry, entry + (1UL << 20)));
        return table is null ? null : [.. table.Cases.Select(item => item.Target).Distinct()];
    }

    /// <summary>
    /// 原型由平台定死的导入函数各收几个整数 / 浮点实参（C 库的内存、字串、线程、时间、数学函数，C++ 的分配与异常 ABI）。
    /// PLT 桩自己是一次间接跳转，看不出来；变参的（<c>snprintf</c>、<c>__android_log_print</c>）和不在这张表里的照旧判不出。
    /// </summary>
    private static EntryRegisterUse? ImportUse(string name)
    {
        if (s_importArguments.TryGetValue(name, out var count))
        {
            return new EntryRegisterUse((1u << count.General) - 1, (1u << count.Vector) - 1, 0, 0);
        }

        // Android NDK libc++ 容器抛异常辅助（`__throw_length_error` / `__throw_out_of_range` 等）：仅收 this（x0），不读浮点寄存器。
        if (name.StartsWith("_ZNKSt6__ndk1", StringComparison.Ordinal)
            && name.Contains("__throw_", StringComparison.Ordinal)
            && name.EndsWith("Ev", StringComparison.Ordinal))
        {
            return new EntryRegisterUse(1u, 0u, 0, 0);
        }

        return null;
    }

    private static readonly Dictionary<string, (int General, int Vector)> s_importArguments = ImportArguments();

    private static Dictionary<string, (int General, int Vector)> ImportArguments()
    {
        var table = new Dictionary<string, (int, int)>(StringComparer.Ordinal);
        void Add(int general, int vector, string names)
        {
            foreach (var name in names.Split(' ', StringSplitOptions.RemoveEmptyEntries))
            {
                table[name] = (general, vector);
            }
        }

        Add(0, 0, "abort __cxa_end_catch __cxa_rethrow __stack_chk_fail __cxa_pure_virtual _ZSt9terminatev pthread_self sched_yield __errno getpid getpagesize");
        Add(1, 0, "free malloc strlen wcslen strdup _Znwm _Znam _ZdlPv _ZdaPv __cxa_allocate_exception __cxa_free_exception __cxa_begin_catch _Unwind_Resume");
        Add(1, 0, "__cxa_guard_acquire __cxa_guard_release __cxa_guard_abort pthread_mutex_lock pthread_mutex_unlock pthread_mutex_trylock pthread_mutex_destroy");
        Add(1, 0, "pthread_getspecific pthread_cond_signal pthread_cond_broadcast pthread_cond_destroy pthread_key_delete pthread_detach");
        Add(1, 0, "pthread_rwlock_rdlock pthread_rwlock_wrlock pthread_rwlock_unlock sem_post sem_wait usleep time exit getenv");
        Add(2, 0, "strcmp strcpy strchr strrchr strstr calloc realloc memalign pthread_setspecific pthread_equal pthread_cond_wait pthread_mutex_init pthread_cond_init");
        Add(2, 0, "pthread_key_create pthread_once pthread_join pthread_kill clock_gettime gettimeofday nanosleep");
        Add(3, 0, "memcpy memmove memset memcmp memchr strncmp strncpy strlcpy wmemcpy wmemmove wmemset wmemcmp __cxa_throw __cxa_atexit pthread_cond_timedwait posix_memalign");
        Add(4, 0, "qsort");
        Add(5, 0, "bsearch");
        Add(0, 1, "acos acosf asin atan atanf cos cosf exp exp2f expf log log10 log10f log2 logb logf sin sinf tan tanf");
        Add(0, 2, "atan2 atan2f fmod fmodf pow powf hypot");
        Add(1, 1, "ldexpf scalbn modf");
        Add(2, 1, "sincos sincosf");
        return table;
    }
}
