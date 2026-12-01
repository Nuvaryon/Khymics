using System.Collections.Immutable;
using Khymics.Decompiler.Binary;
using Khymics.Decompiler.Disassembly;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 全程序 helper 识别：从导出 C API 锚定 VM 实现，再把托管代码真正调到的那些没有符号的小函数
/// （<c>il2cpp_codegen_*</c> 编译产物）按函数体形状挂到同一个操作上。
///
/// 证据链全在目标二进制里：<c>il2cpp_object_new</c> 是导出符号，它的体是 <c>str x30; bl Object::New; ldr x30; ret</c>，
/// 于是 <c>Object::New</c> 的地址有了名字；托管方法调的 <c>il2cpp_codegen_object_new</c> 没符号，但它的体是
/// <c>b Object::New</c>——同一个操作。同理 <c>il2cpp_raise_exception → Exception::Raise</c>、
/// <c>il2cpp_exception_from_name_msg → Exception::FromNameMsg</c>、<c>il2cpp_gc_wbarrier_set_field → GC 写屏障</c>、
/// <c>il2cpp_class_is_assignable_from → Class::IsAssignableFrom</c>。不返回的抛出 helper
/// （<c>bl GetNullReferenceException; mov x1, xzr; bl Exception::Raise</c>）连异常类型都能从
/// <c>FromNameMsg("System", "NullReferenceException", …)</c> 的常量串里读出来。
/// 没有 C API 对应的 <c>il2cpp_codegen_initialize_runtime_metadata</c> 按调用点认：只有它吃 metadata usage 槽的地址。
///
/// 一个地址定一次名，整个镜像生效；名字来自导出符号、常量串与 metadata 布局，不看 Unity 版本，也不猜。
/// 函数边界来自 <c>.eh_frame</c>，用来判"最后一条 bl 之后掉出函数尾"= 不返回。
/// </summary>
public static class HelperWrapperBinder
{
    /// <summary>查完接口槽接着尾跳到方法的 helper（<see cref="HelperIdentity.Name"/>）。</summary>
    internal const string InterfaceInvokerName = "InterfaceInvoker";

    private const int MaximumRounds = 10;

    /// <summary>
    /// 一个地址是不是 metadata usage 槽：<paramref name="ViaGot"/> 表示该地址是 GOT 项、其重定位指向真正的槽
    /// （读它拿到的是槽地址），否则读它拿到的就是槽里的值（klass / MethodInfo* / 字串）。
    /// </summary>
    public readonly record struct UsageSlotDescription(bool ViaGot, Metadata.MetadataUsageKind Kind);

    public sealed record Options(
        IReadOnlyDictionary<ulong, string>? PltSymbols = null,
        Func<ulong, bool>? IsMetadataUsageSlot = null,
        string? ProfileHash = null,
        Func<ulong, UsageSlotDescription?>? DescribeUsageSlot = null);

    public static HelperAddressBindingTable Extend(
        ElfImage image,
        HelperAddressBindingTable seed,
        MethodBoundaryMap boundaries,
        Options? options = null)
    {
        ArgumentNullException.ThrowIfNull(image);
        ArgumentNullException.ThrowIfNull(seed);
        ArgumentNullException.ThrowIfNull(boundaries);
        if (image.Machine != ElfMachine.AArch64)
        {
            return seed;
        }

        options ??= new Options();
        var context = new Context(image, boundaries, options);
        foreach (var address in seed.Addresses)
        {
            if (seed.TryGetFact(address, out var identity, out _))
            {
                context.Known[address] = identity;
            }
        }

        context.AnchorFromExports();
        var sites = context.CollectExternalCallSites();
        context.ClassifyByCallSites(sites);
        context.Close(sites.Keys);
        // 约束调用助手（6000.3–6000.4 runtime_constrained_call 与 6000.5–6000.6 get_runtime_[static_]constrained_call_data）
        // 在 Close 认出 Virtual/Box/Throw 后立即按体特征绑定，必须在 ClassifyByCallProtocol 之前，
        // 避免其 6 参 / 5 参协议被误归或放生导致入口寄存器分析污染 x6–x8 / v0–v7。
        context.ClassifyConstrainedCallHelpers(sites);
        // 体形状（有导出锚点）优先；剩下没名字的再按调用点协议认（IsInst、接口派发慢路径）。
        context.ClassifyByCallProtocol(sites);
        // 体里调 IsInst 的检查 helper 要等 IsInst 按调用点协议认出来之后再认。
        context.ClassifyOutlinedChecks(sites);
        // 描出来的懒初始化快路径（InitFromCodegen）：体里的位守卫与慢路径在托管代码里的内联守卫对得上。
        context.ClassifyOutlinedInitGuards(sites);
        // 描出的 16×float 乘法叶子不在 script.json，也不走 codegen helper 名；按体认。
        context.ClassifyOutlinedValueOperators(sites);

        if (context.Added.Count == 0)
        {
            return seed;
        }

        var merged = new List<HelperAddressBinding>();
        foreach (var address in seed.Addresses)
        {
            if (!context.Overridden.Contains(address))
            {
                merged.AddRange(seed.GetBindings(address));
            }
        }

        merged.AddRange(context.Added);
        return new HelperAddressBindingTable(merged);
    }

    /// <summary>托管方法体里所有 <c>bl</c> 到方法边界之外的目标。</summary>
    public static HashSet<ulong> CollectExternalCallTargets(ElfImage image, MethodBoundaryMap boundaries)
    {
        ArgumentNullException.ThrowIfNull(image);
        ArgumentNullException.ThrowIfNull(boundaries);
        var context = new Context(image, boundaries, new Options());
        return [.. context.CollectExternalCallSites().Keys];
    }

    /// <summary>调用前某个实参寄存器里装的东西（按 bl 之前几条指令倒推，只认少数确定的编码）。</summary>
    private enum ArgumentKind
    {
        /// <summary>看不出来（多半是别的值：对象、字段、上次调用的结果）。</summary>
        Other = 0,

        /// <summary>metadata usage 槽的地址（<c>adrp+add</c>，或经 GOT 的 <c>adrp+ldr</c>）。</summary>
        SlotAddress,

        /// <summary>从 TypeInfo usage 槽读出的 klass 指针。</summary>
        ClassValue,

        /// <summary>从 Method / GenericMethod usage 槽读出的 MethodInfo 指针。</summary>
        MethodValue,

        /// <summary>从别的 usage 槽（Type / Field / String / FieldData）读出的值。</summary>
        OtherUsageValue,

        /// <summary><c>mov wN, #imm</c> 小立即数（虚表槽号一类）。</summary>
        Immediate,

        Zero
    }

    private const int TrackedArguments = 4;

    /// <summary>一个外部目标的调用点统计。</summary>
    private sealed class SiteStatistics
    {
        public int Sites;

        /// <summary>调用前 x0 装的是 metadata usage 槽地址的调用点数。</summary>
        public int UsageSlotArguments;

        /// <summary>x0..x3 各自每种来源出现的调用点数。</summary>
        public int[,] ArgumentKinds = new int[TrackedArguments, Enum.GetValues<ArgumentKind>().Length];

        /// <summary>bl 之后紧接着就读 x0 的调用点数（返回值被用）。</summary>
        public int ResultRead;

        /// <summary>
        /// 调用被内联快路径跳过的调用点数，按位移分：<c>ldrb wA, [xB, #K]; tbnz wA, #0, 调用之后</c>，x0 进调用时就是 xB
        /// （libil2cpp <c>InitFromCodegen</c> 一类懒初始化：位已置就不调慢路径）。
        /// </summary>
        public Dictionary<uint, int> BitGuards { get; } = [];

        public int Count(int register, ArgumentKind kind) => ArgumentKinds[register, (int)kind];

        /// <summary>某个寄存器在 ≥ 90% 的调用点都是这一种来源。</summary>
        public bool Mostly(int register, ArgumentKind kind) => Count(register, kind) * 10 >= Sites * 9;
    }

    private sealed class Context(ElfImage image, MethodBoundaryMap boundaries, Options options)
    {
        private static readonly HashSet<string> TerminateNames = new(StringComparer.Ordinal)
        {
            "_ZSt9terminatev", "abort", "__cxa_rethrow", "__cxa_throw"
        };

        private readonly IReadOnlyDictionary<ulong, string> _plt = options.PltSymbols ?? new Dictionary<ulong, string>();
        private readonly Dictionary<ulong, ulong> _functionEnds = FunctionEnds(image);

        public Dictionary<ulong, HelperIdentity> Known { get; } = [];

        public List<HelperAddressBinding> Added { get; } = [];

        /// <summary>种子表里被更精确的身份（实参映射 / 异常类型）替掉的地址。</summary>
        public HashSet<ulong> Overridden { get; } = [];

        private static Dictionary<ulong, ulong> FunctionEnds(ElfImage image)
        {
            var ends = new Dictionary<ulong, ulong>();
            foreach (var fde in EhFrameReader.Parse(image).Fdes)
            {
                if (fde.AddressRange == 0)
                {
                    continue;
                }

                // 同一入口多条 FDE 取最短：多出来的部分不能假定属于该函数。
                if (!ends.TryGetValue(fde.StartAddress, out var existing) || fde.EndAddress < existing)
                {
                    ends[fde.StartAddress] = fde.EndAddress;
                }
            }

            foreach (var symbol in image.DynamicSymbols)
            {
                if (symbol.Value != 0 && symbol.Size > 0 && !ends.ContainsKey(symbol.Value))
                {
                    ends[symbol.Value] = symbol.Value + symbol.Size;
                }
            }

            return ends;
        }

        private HelperBodyTrace Trace(ulong address) =>
            HelperBodyTrace.Read(image, address, _functionEnds.TryGetValue(address, out var end) ? end : null);

        /// <summary>
        /// 同 <see cref="Trace"/>，但走到已认出的不返回 helper 就收尾、途中不认识的普通指令放宽走过（见 <see cref="HelperBodyTrace.Read"/>）：
        /// 先拼消息再抛的 helper（<c>RaiseInvalidCastException(obj, klass)</c>）这样才看得到最后那次 Raise。
        /// </summary>
        private HelperBodyTrace ThrowAwareTrace(ulong address) =>
            HelperBodyTrace.Read(
                image,
                address,
                _functionEnds.TryGetValue(address, out var end) ? end : null,
                noReturn: target => Known.TryGetValue(target, out var callee) && (callee.Effects & HelperEffect.NoReturn) != 0);

        private bool IsExecutable(ulong address) =>
            image.LoadSegments.Any(segment => segment.IsExecutable && segment.ContainsMemoryAddress(address));

        private bool IsBindable(ulong address) =>
            !Known.ContainsKey(address) && !_plt.ContainsKey(address) && IsExecutable(address) && !boundaries.TryGetMethod(address, out _);

        /// <summary>IL2CPP_HELPER_BIND_TERMINATE=1 时才绑 __clang_call_terminate（见 Classify 里的说明）。</summary>
        private static readonly bool BindTerminate =
            Environment.GetEnvironmentVariable("IL2CPP_HELPER_BIND_TERMINATE") == "1";

        private static readonly HashSet<string> SkippedOperations = new(
            (Environment.GetEnvironmentVariable("IL2CPP_HELPER_BINDER_SKIP") ?? string.Empty)
                .Split(',', StringSplitOptions.RemoveEmptyEntries | StringSplitOptions.TrimEntries),
            StringComparer.OrdinalIgnoreCase);

        private void Bind(ulong address, HelperIdentity identity, string rule, string detail, bool overwrite = false)
        {
            // IL2CPP_HELPER_BINDER_SKIP=throw,terminate：A/B 时按操作关掉一类绑定。
            if (SkippedOperations.Contains(identity.Operation.CanonicalName()))
            {
                return;
            }

            if (Known.ContainsKey(address))
            {
                if (!overwrite)
                {
                    return;
                }

                Overridden.Add(address);
                Added.RemoveAll(binding => binding.Address == address);
            }

            Known[address] = identity;
            Added.Add(new HelperAddressBinding(
                address,
                identity,
                EvidenceConfidence.Fact,
                new EvidenceSet(
                [
                    new EvidenceRef(
                        EvidenceSourceKind.Derived,
                        EvidenceConfidence.Fact,
                        rule,
                        detail,
                        AddressStart: address,
                        AddressEnd: address,
                        UnityProfile: options.ProfileHash)
                ])));
        }

        // ------------------------------------------------------------------ 1. 导出 C API

        public void AnchorFromExports()
        {
            foreach (var symbol in image.DynamicSymbols)
            {
                if (string.IsNullOrEmpty(symbol.Name)
                    || symbol.Value == 0
                    || HelperOperationMap.FromName(symbol.Name) is not { } operation
                    || !IsExecutable(symbol.Value))
                {
                    continue;
                }

                var api = new HelperIdentity(operation, symbol.Name, HelperOperationMap.DefaultEffects(operation));
                var refined = symbol.Name switch
                {
                    // il2cpp_get_exception_argument_null(const char* paramName)
                    "il2cpp_get_exception_argument_null" => api with
                    {
                        ManagedType = new TypeKey("mscorlib.dll", "System", "ArgumentNullException"),
                        ArgumentMap = [0],
                        ArgumentCount = 1
                    },
                    // il2cpp_gc_wbarrier_set_field(obj, targetAddress, object)：规范实参是 (dest, value)。
                    "il2cpp_gc_wbarrier_set_field" => api with { ArgumentMap = [1, 2] },
                    _ => null
                };

                // 种子表按名字绑的身份没有实参映射 / 异常类型；这里知道得更多就替掉。
                Bind(symbol.Value, refined ?? api, "helper.dynsym", $"dynsym {symbol.Name} = {operation.CanonicalName()}", overwrite: refined is not null);
            }

            // 导出符号的体 → VM 实现；实现的体若还是转发，继续往下（GenericStore → GC_dirty）。
            Propagate(Known.Keys.ToArray());
        }

        /// <summary>
        /// 已知函数的体只调一个东西（蹦床 / 单调用包装 / 不返回的抛出）时，那个东西继承它的操作：
        /// 实参映射按体内寄存器搬运折算。
        /// </summary>
        private void Propagate(IEnumerable<ulong> roots)
        {
            var queue = new Queue<ulong>(roots);
            var visited = new HashSet<ulong>();
            while (queue.Count > 0)
            {
                var address = queue.Dequeue();
                if (!visited.Add(address) || !Known.TryGetValue(address, out var identity))
                {
                    continue;
                }

                var trace = Trace(address);
                if (Forwardee(trace, identity) is not { } site || _plt.ContainsKey(site.Target) || !IsExecutable(site.Target) || boundaries.TryGetMethod(site.Target, out _))
                {
                    continue;
                }

                var composed = ComposeMap(identity, site);
                // GenericStore(dest, value) = `*dest = value; SetWriteBarrier(dest)`：存值在这一层做完，被调方只拿 dest，
                // value 那一位不能再按寄存器巧合对上（x1 还装着 value 只是没人动它）。
                if (identity.Operation == RuntimeOperation.WriteBarrier && trace.StoresThroughFirstArgument && composed.Length >= 2)
                {
                    composed = [composed[0], -1];
                }

                var derived = identity with
                {
                    Name = $"{identity.Name}::impl",
                    ArgumentMap = composed
                };
                // 种子表按 4 字节 B 蹦床绑过的实现只有名字没有映射 / 类型：同一操作、这里知道得更多就替掉。
                var refines = Known.TryGetValue(site.Target, out var existing)
                    && existing.Operation == derived.Operation
                    && existing.ArgumentMap.IsDefaultOrEmpty
                    && existing.ManagedType is null
                    && (derived.ManagedType is not null || !derived.ArgumentMap.IsDefaultOrEmpty);
                if (Known.ContainsKey(site.Target) && !refines)
                {
                    continue;
                }

                Bind(site.Target, derived, "helper.api-body", $"0x{address:X}（{identity.DisplayName}）的体调 0x{site.Target:X}", overwrite: refines);
                queue.Enqueue(site.Target);
            }
        }

        /// <summary>函数的体是不是"只把活交给一个被调方"：尾跳、单调用后返回、或（抛出类）以调用收尾。</summary>
        private static HelperBodyTrace.CallSite? Forwardee(HelperBodyTrace trace, HelperIdentity identity)
        {
            if (trace.Calls.Length != 1)
            {
                return null;
            }

            var site = trace.Calls[0];
            if (trace.TailTarget is not null || trace.Returns)
            {
                return site;
            }

            return identity.Operation is RuntimeOperation.Throw or RuntimeOperation.Terminate && trace.EndsAfterCall ? site : null;
        }

        /// <summary>
        /// 被调方的规范实参 k 在它自己的第 j 个寄存器里；调用时该寄存器装的是本函数第 i 个实参
        /// （本函数的映射说 k 来自 i）。这里求 j。
        /// </summary>
        private static ImmutableArray<int> ComposeMap(HelperIdentity caller, HelperBodyTrace.CallSite site)
        {
            var callerMap = caller.ArgumentMap.IsDefaultOrEmpty ? IdentityMap(CanonicalArity(caller.Operation)) : caller.ArgumentMap;
            var map = ImmutableArray.CreateBuilder<int>(callerMap.Length);
            foreach (var original in callerMap)
            {
                var register = -1;
                for (var j = 0; j < site.Arguments.Length && original >= 0; j++)
                {
                    if (site.Arguments[j] is HelperBodyTrace.Source.Argument { Index: var index } && index == original)
                    {
                        register = j;
                        break;
                    }
                }

                map.Add(register);
            }

            return map.ToImmutable();
        }

        // ------------------------------------------------------------------ 2. 调用点

        /// <summary>调用点扫描时一个通用寄存器里装的东西。</summary>
        private readonly record struct RegisterValue(ArgumentKind Kind, ulong Page = 0, ulong Address = 0, bool IsPage = false)
        {
            public static readonly RegisterValue Other = new(ArgumentKind.Other);
        }

        public Dictionary<ulong, SiteStatistics> CollectExternalCallSites()
        {
            var sites = new Dictionary<ulong, SiteStatistics>();
            var registers = new RegisterValue[32];
            // IL2CPP_TRACE_HELPER_SITES=0xADDR：逐个打印该目标的调用点与实参来源，排查为什么没认出来。
            var traced = Environment.GetEnvironmentVariable("IL2CPP_TRACE_HELPER_SITES") is { } tracedText
                && tracedText.StartsWith("0x", StringComparison.OrdinalIgnoreCase)
                && ulong.TryParse(tracedText[2..], System.Globalization.NumberStyles.HexNumber, null, out var tracedTarget)
                    ? tracedTarget
                    : (ulong?)null;
            foreach (var boundary in boundaries.Boundaries)
            {
                Array.Fill(registers, RegisterValue.Other);
                for (var address = boundary.StartAddress; address + 4 <= boundary.EndAddress; address += 4)
                {
                    if (!image.TryReadUInt32(address, out var word))
                    {
                        break;
                    }

                    if (word >> 26 == 0b100101)
                    {
                        // bl target
                        var imm26 = (int)(word & 0x3FFFFFF);
                        if ((imm26 & (1 << 25)) != 0)
                        {
                            imm26 |= unchecked((int)0xFC000000);
                        }

                        var target = unchecked(address + (ulong)((long)imm26 * 4));
                        if (!boundaries.TryGetMethod(target, out _) && IsExecutable(target))
                        {
                            if (!sites.TryGetValue(target, out var statistics))
                            {
                                statistics = new SiteStatistics();
                                sites[target] = statistics;
                            }

                            statistics.Sites++;
                            if (registers[0].Kind == ArgumentKind.SlotAddress)
                            {
                                statistics.UsageSlotArguments++;
                            }

                            for (var register = 0; register < TrackedArguments; register++)
                            {
                                statistics.ArgumentKinds[register, (int)registers[register].Kind]++;
                            }

                            if (ResultReadAfter(address, boundary.EndAddress))
                            {
                                statistics.ResultRead++;
                            }

                            if (BitGuardBefore(address, boundary.StartAddress) is { } guardOffset)
                            {
                                statistics.BitGuards[guardOffset] = statistics.BitGuards.GetValueOrDefault(guardOffset) + 1;
                            }

                            if (traced == target)
                            {
                                Console.Error.WriteLine($"[helper-site] 0x{target:X} @0x{address:X} x0={registers[0].Kind} x1={registers[1].Kind} x2={registers[2].Kind}");
                            }
                        }

                        // 调用破坏 x0..x17。
                        for (var register = 0; register <= 17; register++)
                        {
                            registers[register] = RegisterValue.Other;
                        }

                        continue;
                    }

                    Step(word, address, registers);
                }
            }

            return sites;
        }

        /// <summary>按一条指令推进寄存器来源。只认几种确定的编码，其余写目标寄存器的指令一律把目标打成 Other。</summary>
        private void Step(uint word, ulong address, RegisterValue[] registers)
        {
            var rd = (int)(word & 0x1F);
            var rn = (int)((word >> 5) & 0x1F);

            // adrp xd, page
            if ((word & 0x9F000000) == 0x90000000)
            {
                var immlo = (word >> 29) & 0x3;
                var immhi = (word >> 5) & 0x7FFFF;
                var imm = (long)((immhi << 2) | immlo);
                if ((imm & (1L << 20)) != 0)
                {
                    imm |= unchecked((long)0xFFFFFFFFFFE00000);
                }

                registers[rd] = new RegisterValue(ArgumentKind.Other, Page: unchecked((address & ~0xFFFUL) + (ulong)(imm << 12)), IsPage: true);
                return;
            }

            // add xd, xn, #imm（64 位）：页 + 偏移 = 槽地址。
            if ((word & 0xFF800000) == 0x91000000)
            {
                var immediate = (ulong)((word >> 10) & 0xFFF);
                if (((word >> 22) & 1) == 1)
                {
                    immediate <<= 12;
                }

                var basis = registers[rn];
                registers[rd] = basis.IsPage ? DescribeAddress(basis.Page + immediate) : RegisterValue.Other;
                return;
            }

            // ldr xd, [xn, #imm]（64 位）：从页读 → GOT 里的槽地址，或槽里的值；从槽地址读 → 槽里的值。
            if ((word & 0xFFC00000) == 0xF9400000)
            {
                var offset = (ulong)(((word >> 10) & 0xFFF) * 8);
                var basis = registers[rn];
                if (basis.IsPage)
                {
                    registers[rd] = DescribeAddress(basis.Page + offset);
                    return;
                }

                if (basis.Kind == ArgumentKind.SlotAddress && offset == 0)
                {
                    registers[rd] = ValueOfSlot(basis.Address);
                    return;
                }

                registers[rd] = RegisterValue.Other;
                return;
            }

            // movz wd/xd, #imm16（hw = 0）：小立即数。
            if ((word & 0x7FE00000) == 0x52800000)
            {
                registers[rd] = new RegisterValue(ArgumentKind.Immediate, Address: (word >> 5) & 0xFFFF);
                return;
            }

            // mov xd, xm / mov wd, wm（orr rd, zr, rm）。
            if ((word & 0x7FE0FFE0) == 0x2A0003E0)
            {
                var rm = (int)((word >> 16) & 0x1F);
                registers[rd] = rm == 31 ? new RegisterValue(ArgumentKind.Zero) : registers[rm];
                return;
            }

            // 分支类：不写通用寄存器；无条件跳转 / ret 之后是另一段，临时寄存器的状态作废。
            // callee-saved（x19..x28）留着：编译器把 usage 槽地址 / klass 提到这些寄存器里在整个方法内复用，
            // 线性扫描跨过块边界时它们大多仍然有效（判定另有 ≥ 90% 的阈值兜底）。
            if ((word & 0x1C000000) == 0x14000000)
            {
                if ((word & 0xFC000000) == 0x14000000 || (word & 0xFFFFFC1F) == 0xD65F0000)
                {
                    for (var register = 0; register <= 18; register++)
                    {
                        registers[register] = RegisterValue.Other;
                    }
                }

                return;
            }

            // 存数 / 比较 / FP 运算不写通用目标；其余（数据处理、别的装载）把 rd 打成 Other。
            var isLoadStore = (word & 0x0A000000) == 0x08000000;
            if (isLoadStore)
            {
                var isLoad = ((word >> 22) & 1) == 1;
                if (isLoad && rd != 31)
                {
                    registers[rd] = RegisterValue.Other;
                }

                return;
            }

            var isDataProcessing = (word & 0x1C000000) == 0x10000000 || (word & 0x0E000000) == 0x0A000000;
            if (isDataProcessing && rd != 31)
            {
                registers[rd] = RegisterValue.Other;
            }
        }

        private RegisterValue DescribeAddress(ulong address)
        {
            if (options.DescribeUsageSlot?.Invoke(address) is { } described)
            {
                return described.ViaGot
                    ? new RegisterValue(ArgumentKind.SlotAddress, Address: address)
                    : new RegisterValue(KindOfUsage(described.Kind), Address: address);
            }

            if (options.IsMetadataUsageSlot?.Invoke(address) == true)
            {
                return new RegisterValue(ArgumentKind.SlotAddress, Address: address);
            }

            return RegisterValue.Other;
        }

        private RegisterValue ValueOfSlot(ulong slotOrGot)
        {
            if (options.DescribeUsageSlot?.Invoke(slotOrGot) is { } described)
            {
                return new RegisterValue(KindOfUsage(described.Kind));
            }

            return RegisterValue.Other;
        }

        private static ArgumentKind KindOfUsage(Metadata.MetadataUsageKind kind) =>
            kind switch
            {
                Metadata.MetadataUsageKind.TypeInfo => ArgumentKind.ClassValue,
                Metadata.MetadataUsageKind.Method or Metadata.MetadataUsageKind.GenericMethod => ArgumentKind.MethodValue,
                _ => ArgumentKind.OtherUsageValue
            };

        /// <summary>
        /// bl 之后返回值是否马上被读：看紧接的那条指令；它若是无条件跳转（慢路径跳回与快路径的汇合点），
        /// 就看跳转目标处的那条。
        /// </summary>
        private bool ResultReadAfter(ulong callAddress, ulong boundaryEnd)
        {
            var address = callAddress + 4;
            for (var hop = 0; hop < 2; hop++)
            {
                if (address + 4 > boundaryEnd || !image.TryReadUInt32(address, out var word))
                {
                    return false;
                }

                if ((word & 0xFC000000) == 0x14000000)
                {
                    var imm26 = (int)(word & 0x3FFFFFF);
                    if ((imm26 & (1 << 25)) != 0)
                    {
                        imm26 |= unchecked((int)0xFC000000);
                    }

                    address = unchecked(address + (ulong)((long)imm26 * 4));
                    continue;
                }

                return ReadsX0(word);
            }

            return false;
        }

        /// <summary>
        /// bl 之前的内联快路径：往回找 <c>tbnz wA, #0, L</c>（L 在这次 bl 之后：位已置就跳过调用），它前面不远处是
        /// <c>ldrb wA, [xB, #K]</c>；进调用时 x0 是 xB（之间有 <c>mov x0, xB</c>，或 B 就是 0）。认出时返回 K。
        /// 夹在中间的指令只要不写 wA / xB / x0（按 Rd 位段粗判）就放过——clang 会把无关的读插进来。
        /// </summary>
        private uint? BitGuardBefore(ulong callAddress, ulong boundaryStart)
        {
            var movedFrom = -1;
            for (var back = 1; back <= 3; back++)
            {
                var at = callAddress - (ulong)(4 * back);
                if (at < boundaryStart || !image.TryReadUInt32(at, out var word))
                {
                    return null;
                }

                // mov x0, xm（orr x0, xzr, xm）
                if ((word & 0xFFE0FFFF) == 0xAA0003E0)
                {
                    movedFrom = movedFrom < 0 ? (int)((word >> 16) & 0x1F) : -2;
                    continue;
                }

                // tbnz wA, #0, L
                if ((word & 0xFFF80000) == 0x37000000)
                {
                    var tested = (int)(word & 0x1F);
                    var skipTo = unchecked(at + (ulong)((long)((int)((word >> 5) & 0x3FFF) << 18 >> 18) * 4));
                    if (skipTo <= callAddress || movedFrom == -2)
                    {
                        return null;
                    }

                    var between = new List<int>();
                    for (var further = 1; further <= 3; further++)
                    {
                        var loadAt = at - (ulong)(4 * further);
                        if (loadAt < boundaryStart || !image.TryReadUInt32(loadAt, out var load) || IsBranch(load))
                        {
                            return null;
                        }

                        // ldrb wA, [xB, #K] 或 ldrh wA, [xB, #K]（Unity 2023+ 位域在奇数偏移时还会先 `add xT, xB, #K; ldrh wA, [xT]`）。
                        if (TryDecodeByteOrHalfLoad(load, out var loadRt, out var loadBase, out var loadOffset)
                            && loadRt == tested)
                        {
                            if ((movedFrom < 0 ? loadBase == 0 : movedFrom == loadBase) && !between.Contains(loadBase))
                            {
                                return loadOffset;
                            }

                            var betweenAdd = new List<int>();
                            for (var step = 1; step <= 3; step++)
                            {
                                var addAt = loadAt - (ulong)(4 * step);
                                if (addAt < boundaryStart || !image.TryReadUInt32(addAt, out var addWord) || IsBranch(addWord))
                                {
                                    break;
                                }

                                // add xLoadBase, xB, #K（无移位）
                                if ((addWord & 0xFFC00000) == 0x91000000 && (int)(addWord & 0x1F) == loadBase)
                                {
                                    var basis = (int)((addWord >> 5) & 0x1F);
                                    if ((movedFrom < 0 ? basis == 0 : movedFrom == basis)
                                        && !between.Contains(basis)
                                        && !betweenAdd.Contains(basis))
                                    {
                                        return ((addWord >> 10) & 0xFFF) + loadOffset;
                                    }

                                    break;
                                }

                                var written = (int)(addWord & 0x1F);
                                betweenAdd.Add(written);
                                if (written == loadBase)
                                {
                                    break;
                                }
                            }

                            return null;
                        }

                        between.Add((int)(load & 0x1F));
                        if (between[^1] == tested)
                        {
                            return null;
                        }
                    }

                    return null;
                }

                // 调用之前、守卫之后不能再改 x0，也不能有别的分支。
                if ((word & 0x1F) == 0 || IsBranch(word))
                {
                    return null;
                }
            }

            return null;

            static bool IsBranch(uint word) =>
                (word & 0x7C000000) == 0x14000000 // b / bl
                || (word & 0xFF000010) == 0x54000000 // b.cond
                || (word & 0x7E000000) == 0x34000000 // cbz / cbnz
                || (word & 0x7E000000) == 0x36000000 // tbz / tbnz
                || (word & 0xFE1FFC1F) == 0xD61F0000; // br / blr / ret
        }

        /// <summary>这条指令是否读 x0（返回值被用）。只认几种常见编码。</summary>
        private static bool ReadsX0(uint word)
        {
            var rd = (int)(word & 0x1F);
            var rn = (int)((word >> 5) & 0x1F);
            var rm = (int)((word >> 16) & 0x1F);
            // cbz / cbnz x0 / w0；tbz / tbnz w0
            if ((word & 0x7E000000) == 0x34000000 || (word & 0x7E000000) == 0x36000000)
            {
                return rd == 0;
            }

            // 装载 / 存数：基址 x0，或存 x0
            if ((word & 0x0A000000) == 0x08000000)
            {
                var isLoad = ((word >> 22) & 1) == 1;
                return rn == 0 || (!isLoad && rd == 0);
            }

            // 数据处理：源 rn / rm 为 x0（mov xN, x0 是 orr xN, xzr, x0；cmp x0 是 subs xzr, x0, …）
            if ((word & 0x1C000000) == 0x10000000)
            {
                return rn == 0;
            }

            if ((word & 0x0E000000) == 0x0A000000)
            {
                return rn == 0 || rm == 0;
            }

            return false;
        }

        /// <summary>
        /// 按调用点的实参来源认没有 C API 锚点的 VM 入口。il2cpp 生成代码调这些 helper 的方式 2019–6000 一致：
        /// <list type="bullet">
        /// <item><c>il2cpp_codegen_initialize_runtime_metadata(&amp;slot)</c>：只有它吃 usage 槽的地址；</item>
        /// <item><c>Object::IsInst(obj, klass)</c>（IsInst / Castclass 的慢路径）：x1 是从 TypeInfo 槽读出的 klass，x0 是对象，返回值被判空；</item>
        /// <item><c>Class::GetInterfaceInvokeDataFromVTable(obj, itf, slot)</c>（接口派发的慢路径）：三个实参分别是对象、
        /// TypeInfo 槽里的接口 klass、小立即数槽号（各版本寄存器顺序可能不同，按来源对号），返回值随即被读去 blr。</item>
        /// </list>
        /// 绝大多数（≥ 90%）调用点都这样传、且至少 4 个调用点，才算。
        /// </summary>
        public void ClassifyByCallSites(IReadOnlyDictionary<ulong, SiteStatistics> sites)
        {
            if (options.IsMetadataUsageSlot is null && options.DescribeUsageSlot is null)
            {
                return;
            }

            var traceSites = Environment.GetEnvironmentVariable("IL2CPP_TRACE_HELPER_SITES") == "1";
            foreach (var (target, statistics) in sites.OrderByDescending(pair => pair.Value.Sites))
            {
                if (Known.ContainsKey(target))
                {
                    continue;
                }

                // 协议统计要够多调用点，冷路径上描出去的 invoker 没几个；体本身就说明了它是什么。
                if (TryInterfaceSearchBody(target, out var searchedObject, out var searchedClass, out var searchedSlot))
                {
                    Bind(
                        target,
                        new HelperIdentity(
                            RuntimeOperation.Interface,
                            InterfaceInvokerName,
                            HelperOperationMap.DefaultEffects(RuntimeOperation.Interface),
                            ArgumentCount: 3,
                            ArgumentMap: [searchedObject, searchedClass, searchedSlot, -1, -1, -1, -1, -1]),
                        "helper.body",
                        $"0x{target:X}：体里读 x{searchedObject} 的 klass，在接口偏移表里找 x{searchedClass}，槽号 x{searchedSlot}");
                    continue;
                }

                if (statistics.Sites < 4)
                {
                    continue;
                }

                if (traceSites)
                {
                    var kinds = string.Join(" ", Enumerable.Range(0, TrackedArguments).Select(register =>
                        $"x{register}=[{string.Join(",", Enum.GetValues<ArgumentKind>().Where(kind => statistics.Count(register, kind) > 0).Select(kind => $"{kind}:{statistics.Count(register, kind)}"))}]"));
                    Console.Error.WriteLine($"[helper-sites] 0x{target:X} sites={statistics.Sites} resultRead={statistics.ResultRead} {kinds}");
                }

                if (statistics.UsageSlotArguments * 10 >= statistics.Sites * 9)
                {
                    var trace = Trace(target);
                    // 体里不能有别的已知操作（比如先 ClassInit 再读槽），否则不是单纯的懒初始化。
                    if (trace.Calls.Any(call => Known.TryGetValue(call.Target, out var callee) && callee.Operation != RuntimeOperation.MetadataInit))
                    {
                        continue;
                    }

                    Bind(
                        target,
                        new HelperIdentity(RuntimeOperation.MetadataInit, "initialize_runtime_metadata", HelperOperationMap.DefaultEffects(RuntimeOperation.MetadataInit), ArgumentCount: 1, ArgumentMap: [0]),
                        "helper.usage-slot",
                        $"0x{target:X}：{statistics.UsageSlotArguments}/{statistics.Sites} 个调用点传 metadata usage 槽地址");
                }
            }

            Propagate(Known.Keys.ToArray());
        }

        /// <summary>
        /// 体形状收敛（<see cref="Close"/>）之后还没名字的目标，按调用点协议认：见 <see cref="ClassifyByCallSites"/> 的说明。
        /// 必须排在 Close 之后——`UnBox(obj, klass)` 内联后调 <c>Object::Unbox</c> 的蹦床时 x1 里还留着 klass，
        /// 协议上像 IsInst；但那个蹦床有导出锚点（il2cpp_object_unbox），Close 先把它定成 unbox。
        /// </summary>
        /// <summary>依赖已认出的 IsInst 的体形状：数组写入的协变检查（见 <see cref="ClassifyArrayStoreCheck"/>）。</summary>
        public void ClassifyOutlinedChecks(IReadOnlyDictionary<ulong, SiteStatistics> sites)
        {
            var bound = false;
            foreach (var target in sites.Keys)
            {
                if (!IsBindable(target))
                {
                    continue;
                }

                if (ClassifyArrayStoreCheck(target) is { } storeCheck)
                {
                    Bind(target, storeCheck.Identity, storeCheck.Rule, storeCheck.Detail);
                    bound = true;
                }
                else if (ClassifyArrayElementLoad(target) is { } arrayLoad)
                {
                    Bind(target, arrayLoad.Identity, arrayLoad.Rule, arrayLoad.Detail);
                    bound = true;
                }
            }

            if (bound)
            {
                Propagate(Known.Keys.ToArray());
            }
        }

        /// <summary>
        /// 见 <see cref="ClassifyOutlinedInitGuard"/>。先认出慢路径本体（<c>ClassInlines::InitFromCodegenSlow</c>：
        /// 托管代码里大量以 <c>ldrb wA, [x0, #K]; tbnz wA, #0</c> 守卫着调它），再认包在它外面的描出快路径；
        /// 这样特化阶段也不会把 <c>InitFromCodegenSlow</c> 当成未知原生函数试着并入再收回。
        /// </summary>
        public void ClassifyOutlinedInitGuards(IReadOnlyDictionary<ulong, SiteStatistics> sites)
        {
            foreach (var (target, statistics) in sites)
            {
                if (!IsBindable(target) || statistics.BitGuards.Count == 0)
                {
                    continue;
                }

                var top = statistics.BitGuards.OrderByDescending(pair => pair.Value).First();
                if (top.Value >= 20 && top.Value * 2 >= statistics.Sites)
                {
                    Bind(
                        target,
                        new HelperIdentity(
                            RuntimeOperation.TypeInit,
                            "Class::InitFromCodegenSlow",
                            HelperOperationMap.DefaultEffects(RuntimeOperation.TypeInit),
                            ArgumentCount: 1,
                            ArgumentMap: [0]),
                        "helper.init-guard-slow",
                        $"0x{target:X}：托管代码里 {top.Value}/{statistics.Sites} 处以 [x0 + {top.Key}] 最低位守卫内联调它");
                }
            }

            foreach (var target in sites.Keys)
            {
                if (IsBindable(target) && ClassifyOutlinedInitGuard(target, sites) is { } guard)
                {
                    Bind(target, guard.Identity, guard.Rule, guard.Detail);
                }
            }
        }

        /// <summary>
        /// libil2cpp 的 <c>InitFromCodegen(klass)</c>（「位已置就原样返回 klass，否则调慢路径」）多数内联在调用方，
        /// 有时被 clang 描成独立函数：<c>ldrb wA, [x0, #K]; tbnz wA, #0, R; b 慢路径; R: ret</c>（或 <c>tbz</c> 跳到尾调、
        /// 顺下去是 <c>ret</c>）。sanandreas 的共享泛型静态方法取类 RGCTX 前就这样调它（<c>method-&gt;klass</c> 作实参），
        /// 调用点没有守卫，ClassInitGuardFolding 认不出，留成 <c>call.unknown(method-&gt;klass)</c>。
        /// 认法：体就是上面的位守卫 + 尾调；慢路径在托管代码里以同一个 K 的内联守卫被调（<see cref="SiteStatistics.BitGuards"/>，
        /// 至少 20 处、占它调用点一半以上）——两者是同一个懒初始化的快慢两半。源码里没有这次调用（类元数据初始化是运行期簿记），
        /// 绑成 TypeInit：没人用结果的语句由晚期 BoundHelperFolding 删掉，结果被用时仍按「原样返回 x0」穿过去取 klass。
        /// 只看指令与调用点统计，不看版本、不看 K 是多少。
        /// </summary>
        private static bool TryDecodeByteOrHalfLoad(uint word, out int rt, out int rn, out uint offset)
        {
            if ((word & 0xFFC00000) == 0x39400000)
            {
                rt = (int)(word & 0x1F);
                rn = (int)((word >> 5) & 0x1F);
                offset = (word >> 10) & 0xFFF;
                return true;
            }

            if ((word & 0xFFC00000) == 0x79400000)
            {
                rt = (int)(word & 0x1F);
                rn = (int)((word >> 5) & 0x1F);
                offset = ((word >> 10) & 0xFFF) * 2;
                return true;
            }

            rt = 0;
            rn = 0;
            offset = 0;
            return false;
        }

        private Classified? ClassifyOutlinedInitGuard(ulong entry, IReadOnlyDictionary<ulong, SiteStatistics> sites)
        {
            if (!image.TryReadUInt32(entry, out var first))
            {
                return null;
            }

            int testedReg;
            uint offset;
            ulong testAt;
            if (TryDecodeByteOrHalfLoad(first, out var directRt, out var directRn, out var directOffset) && directRn == 0)
            {
                testedReg = directRt;
                offset = directOffset;
                testAt = entry + 4;
            }
            else if ((first & 0xFFC00000) == 0x91000000
                && ((first >> 5) & 0x1F) == 0
                && image.TryReadUInt32(entry + 4, out var second)
                && TryDecodeByteOrHalfLoad(second, out var splitRt, out var splitRn, out var splitOffset)
                && splitRn == (int)(first & 0x1F))
            {
                // Unity 2023+：`add xA, x0, #0x135; ldrh wA, [xA]; tbnz wA, #0, R; b 慢路径; R: ret`
                testedReg = splitRt;
                offset = ((first >> 10) & 0xFFF) + splitOffset;
                testAt = entry + 8;
            }
            else
            {
                return null;
            }

            if (!image.TryReadUInt32(testAt, out var test)
                || (int)(test & 0x1F) != testedReg)
            {
                return null;
            }

            var branch = unchecked(testAt + (ulong)((long)((int)((test >> 5) & 0x3FFF) << 18 >> 18) * 4));
            var (returnAt, slowAt) = (test & 0xFFF80000) switch
            {
                0x37000000 => (branch, testAt + 4), // tbnz wA, #0, R; b 慢路径
                0x36000000 => (testAt + 4, branch), // tbz wA, #0, S; ret; S: b 慢路径
                _ => (0UL, 0UL)
            };
            if (returnAt == 0
                || !image.TryReadUInt32(returnAt, out var returned) || returned != 0xD65F03C0
                || !image.TryReadUInt32(slowAt, out var jump) || (jump & 0xFC000000) != 0x14000000)
            {
                return null;
            }

            var slow = unchecked(slowAt + (ulong)((long)((int)(jump & 0x3FFFFFF) << 6 >> 6) * 4));
            if (!sites.TryGetValue(slow, out var statistics)
                || statistics.BitGuards.GetValueOrDefault(offset) is var guarded && (guarded < 20 || guarded * 2 < statistics.Sites))
            {
                return null;
            }

            return new Classified(
                new HelperIdentity(
                    RuntimeOperation.TypeInit,
                    "Class::InitFromCodegen",
                    HelperOperationMap.DefaultEffects(RuntimeOperation.TypeInit),
                    ArgumentCount: 1,
                    ArgumentMap: [0]),
                "helper.outlined-init-guard",
                $"0x{entry:X}：[x0 + {offset}] 最低位已置即返回，否则尾调 0x{slow:X}（托管代码里 {guarded}/{statistics.Sites} 处以同一位守卫内联调它）");
        }

        /// <summary>
        /// 识别受限调用运行时助手（横跨 Unity 6000.3–6000.6，不限调用次数——哪怕仅出现 1 次也必须绑定）：
        /// <list type="bullet">
        /// <item><c>il2cpp_codegen_runtime_constrained_call(type, constrainedMethod, boxBuffer, objBuffer, args, retVal)</c>（6000.3–6000.4）：
        /// 体内同时调 <c>Object::GetVirtualMethod</c>（<see cref="RuntimeOperation.Virtual"/>）与 <c>Object::Box</c>（<see cref="RuntimeOperation.Box"/>）
        /// （或 <c>Box</c> + <c>Throw</c>），且含间接跳转 <c>blr/br</c> 调 <c>invoker_method</c>，返回 void（返回值几乎不被读）。</item>
        /// <item><c>il2cpp_codegen_get_runtime_constrained_call_data(type, constrainedMethod, objBuffer, data, boxBuffer)</c>（6000.5–6000.6）：
        /// 体内同时调 <c>Virtual</c> 与 <c>Box</c>，但无间接跳转，返回 <c>Il2CppMethodPointer</c>。</item>
        /// <item><c>il2cpp_codegen_get_runtime_static_constrained_call_data(type, constrainedMethod, resolvedMethod)</c>（6000.5–6000.6）：
        /// 体内调 <c>Virtual</c>（不调 <c>Box</c>、无间接跳转），调用点 x0 传 klass、x1 传 MethodInfo*，返回 <c>Il2CppMethodPointer</c>。</item>
        /// </list>
        /// </summary>
        public void ClassifyConstrainedCallHelpers(IReadOnlyDictionary<ulong, SiteStatistics> sites)
        {
            var boundAny = false;
            foreach (var (target, statistics) in sites)
            {
                if (!IsBindable(target) || statistics.Sites < 1)
                {
                    continue;
                }

                var callsVirtual = false;
                var callsBox = false;
                var callsThrow = false;
                foreach (var callee in BodyCallTargets(target))
                {
                    var op = ResolveKnownOperation(callee);
                    if (op == RuntimeOperation.Virtual)
                    {
                        callsVirtual = true;
                    }
                    else if (op == RuntimeOperation.Box)
                    {
                        callsBox = true;
                    }
                    else if (op == RuntimeOperation.Throw)
                    {
                        callsThrow = true;
                    }
                }

                var hasIndirect = BodyHasIndirectBranch(target);
                if (callsVirtual && callsBox)
                {
                    if (hasIndirect && statistics.ResultRead * 10 <= statistics.Sites)
                    {
                        Bind(
                            target,
                            new HelperIdentity(
                                RuntimeOperation.ConstrainedCall,
                                "il2cpp_codegen_runtime_constrained_call",
                                HelperOperationMap.DefaultEffects(RuntimeOperation.ConstrainedCall),
                                ArgumentCount: 6,
                                ArgumentMap: [0, 1, 2, 3, 4, 5]),
                            "helper.constrained-call",
                            $"0x{target:X}：体内调用 Object::GetVirtualMethod 与 Object::Box 并经寄存器间接调 invoker_method，{statistics.Sites} 处调用返回 void");
                        boundAny = true;
                        continue;
                    }

                    if (!hasIndirect && statistics.ResultRead > 0)
                    {
                        Bind(
                            target,
                            new HelperIdentity(
                                RuntimeOperation.ConstrainedCallData,
                                "il2cpp_codegen_get_runtime_constrained_call_data",
                                HelperOperationMap.DefaultEffects(RuntimeOperation.ConstrainedCallData),
                                ArgumentCount: 5,
                                ArgumentMap: [0, 1, 2, 3, 4]),
                            "helper.constrained-call-data",
                            $"0x{target:X}：体内调用 Object::GetVirtualMethod 与 Object::Box 且无间接跳转，返回 Il2CppMethodPointer");
                        boundAny = true;
                        continue;
                    }
                }
                else if (callsBox
                    && callsThrow
                    && hasIndirect
                    && statistics.ResultRead == 0)
                {
                    // 某些构建中 Object::GetVirtualMethod 被内联进 constrained_call 体；
                    // 整个 libil2cpp 中唯有 il2cpp_codegen_runtime_constrained_call 是返回 void、同时调 Box + Throw 并经寄存器间接调用 invoker 的助手。
                    Bind(
                        target,
                        new HelperIdentity(
                            RuntimeOperation.ConstrainedCall,
                            "il2cpp_codegen_runtime_constrained_call",
                            HelperOperationMap.DefaultEffects(RuntimeOperation.ConstrainedCall),
                            ArgumentCount: 6,
                            ArgumentMap: [0, 1, 2, 3, 4, 5]),
                        "helper.constrained-call",
                        $"0x{target:X}：体内调用 Object::Box 与 Throw 并经寄存器间接调 invoker_method，{statistics.Sites} 处调用返回 void");
                    boundAny = true;
                    continue;
                }
                else if (callsVirtual
                    && !callsBox
                    && !hasIndirect
                    && statistics.ResultRead > 0
                    && statistics.Count(0, ArgumentKind.ClassValue) > 0
                    && statistics.Count(1, ArgumentKind.MethodValue) > 0)
                {
                    Bind(
                        target,
                        new HelperIdentity(
                            RuntimeOperation.StaticConstrainedCallData,
                            "il2cpp_codegen_get_runtime_static_constrained_call_data",
                            HelperOperationMap.DefaultEffects(RuntimeOperation.StaticConstrainedCallData),
                            ArgumentCount: 3,
                            ArgumentMap: [0, 1, 2]),
                        "helper.static-constrained-call-data",
                        $"0x{target:X}：体内调用 Virtual、无 Box/间接跳转，调用点传 (klass, MethodInfo*, outMethod)");
                    boundAny = true;
                }
            }

            if (boundAny)
            {
                Propagate(Known.Keys.ToArray());
            }
        }

        private RuntimeOperation? ResolveKnownOperation(ulong callee)
        {
            if (Known.TryGetValue(callee, out var direct))
            {
                return direct.Operation;
            }

            // 允许一层短蹦床（如内部 inline/wrapper 跳到 Object::GetVirtualMethod 或 Object::Box）。
            if (IsExecutable(callee) && !boundaries.TryGetMethod(callee, out _))
            {
                var trace = Trace(callee);
                if (trace.Calls.Length == 1 && Known.TryGetValue(trace.Calls[0].Target, out var inner))
                {
                    return inner.Operation;
                }
            }

            return null;
        }

        public void ClassifyByCallProtocol(IReadOnlyDictionary<ulong, SiteStatistics> sites)
        {
            if (options.DescribeUsageSlot is null)
            {
                return;
            }

            foreach (var (target, statistics) in sites.OrderByDescending(pair => pair.Value.Sites))
            {
                if (Known.ContainsKey(target) || statistics.Sites < 4 || statistics.ResultRead * 2 < statistics.Sites)
                {
                    continue;
                }

                // 不返回的抛出 helper（RaiseInvalidCastException(obj, klass)）也传 (对象, klass)：它已按抛出链绑过，
                // 没绑上的也绝不能当 IsInst——看体是否以调用收尾。
                var body = Trace(target);
                if (body.EndsAfterCall)
                {
                    continue;
                }

                // klass 常经 `array->klass->element_class` 一类字段读或早早提进 callee-saved 寄存器，线性扫描认不全
                // （四个样本里直接读 TypeInfo 槽的占 26%–37%）；判据靠"别的来源从不冒头"：x1 从不是槽地址 / 立即数 /
                // MethodInfo，x0 从不是 klass / 槽地址 / 立即数（可以是字串常量这类 usage 值——那也是对象）。
                var classInX1 = statistics.Count(1, ArgumentKind.ClassValue);
                var foreignInX1 = statistics.Count(1, ArgumentKind.SlotAddress) + statistics.Count(1, ArgumentKind.Immediate)
                    + statistics.Count(1, ArgumentKind.MethodValue) + statistics.Count(1, ArgumentKind.OtherUsageValue);
                var foreignInX0 = statistics.Count(0, ArgumentKind.SlotAddress) + statistics.Count(0, ArgumentKind.Immediate)
                    + statistics.Count(0, ArgumentKind.MethodValue) + statistics.Count(0, ArgumentKind.ClassValue);
                if (statistics.Sites >= 20
                    && classInX1 * 5 >= statistics.Sites
                    && foreignInX1 * 100 < statistics.Sites
                    && foreignInX0 * 50 < statistics.Sites
                    && statistics.Count(2, ArgumentKind.Immediate) * 10 < statistics.Sites)
                {
                    // 同一协议的两种 helper：IsInst 失败返回 null；Castclass（含 CastclassClass / CastclassSealed）失败调
                    // 已绑好的抛出 helper（RaiseInvalidCastException）。看整段体里有没有调到已知的 Throw。
                    var throws = BodyCallTargets(target).Any(callee => Known.TryGetValue(callee, out var known) && known.Operation == RuntimeOperation.Throw);
                    var operation = throws ? RuntimeOperation.CastClass : RuntimeOperation.IsInst;
                    Bind(
                        target,
                        new HelperIdentity(operation, throws ? "Castclass" : "Object::IsInst", HelperOperationMap.DefaultEffects(operation), ArgumentCount: 2, ArgumentMap: [0, 1]),
                        "helper.call-protocol",
                        $"0x{target:X}：{statistics.Count(1, ArgumentKind.ClassValue)}/{statistics.Sites} 个调用点 x1 传 TypeInfo 槽里的 klass、x0 传对象，返回值被判读"
                        + (throws ? "；体里调抛出 helper，失败即抛" : string.Empty));
                    continue;
                }

                if (TryInterfaceInvokeProtocol(statistics, out var objectRegister, out var classRegister, out var slotRegister))
                {
                    // 同一调用协议的两种 helper：查到 VirtualInvokeData 就 `ret` 交回去的查询，和查完经方法指针 `br` / `blr` 过去的 invoker
                    // （查找没内联进体里、TryInterfaceSearchBody 认不出的那种）。看体里有没有经寄存器的跳转 / 调用——以前不分，
                    // 由派发折叠按「结果有没有被当基址读」猜，查询的读被别的趟删掉之后就被当成一次接口调用（循环里 MoveNext 调两次）。
                    var invokes = BodyHasIndirectBranch(target);
                    Bind(
                        target,
                        new HelperIdentity(
                            RuntimeOperation.Interface,
                            invokes ? InterfaceInvokerName : "Class::GetInterfaceInvokeDataFromVTable",
                            HelperOperationMap.DefaultEffects(RuntimeOperation.Interface),
                            ArgumentCount: 3,
                            ArgumentMap: invokes
                                ? [objectRegister, classRegister, slotRegister, -1, -1, -1, -1, -1]
                                : [objectRegister, classRegister, slotRegister]),
                        "helper.call-protocol",
                        $"0x{target:X}：{statistics.Sites} 个调用点传 (对象 x{objectRegister}, 接口 klass x{classRegister}, 槽号 x{slotRegister})，返回值被读"
                        + (invokes ? "；体里经寄存器跳到方法，是 invoker" : "；体里没有经寄存器的跳转，是查询"));
                }
            }

            Propagate(Known.Keys.ToArray());
        }

        /// <summary>
        /// clang 描出的 16×float 矩阵乘法：调用点在托管方法里，目标本身常被 .eh_frame
        /// 收成独立函数，所以既看外部 <c>bl</c> 目标，也看函数入口。第一条不是 SIMD
        /// <c>ldp</c> 就立刻停，扫全镜像也只是读一个字。
        /// </summary>
        public void ClassifyOutlinedValueOperators(IReadOnlyDictionary<ulong, SiteStatistics> sites)
        {
            foreach (var target in sites.Keys
                .Concat(boundaries.Boundaries.Select(boundary => boundary.StartAddress))
                .Distinct())
            {
                if (Known.ContainsKey(target) || !IsExecutable(target))
                {
                    continue;
                }

                var end = _functionEnds.TryGetValue(target, out var bound) ? bound : (ulong?)null;
                if (!OutlinedFloatAggregateMultiply.TryMatch(image, target, end))
                {
                    continue;
                }

                Bind(
                    target,
                    new HelperIdentity(
                        RuntimeOperation.FloatAggregateMultiply,
                        "outlined.float4x4_multiply",
                        HelperOperationMap.DefaultEffects(RuntimeOperation.FloatAggregateMultiply),
                        ArgumentCount: 2,
                        ArgumentMap: [0, 1],
                        ManagedType: new TypeKey("UnityEngine.CoreModule.dll", "UnityEngine", "Matrix4x4")),
                    "helper.outlined-float4x4",
                    $"0x{target:X}：从 x0/x1 各读 64 字节、向 x8 写 64 字节的 4s 乘加叶子");
            }
        }

        /// <summary>整段函数体（按 .eh_frame 边界，没有边界时最多 64 条）里有没有经寄存器的跳转或调用（<c>br xN</c> / <c>blr xN</c>）。</summary>
        private bool BodyHasIndirectBranch(ulong entry)
        {
            var end = _functionEnds.TryGetValue(entry, out var known) ? known : entry + 64 * 4;
            for (var address = entry; address + 4 <= end; address += 4)
            {
                if (!image.TryReadUInt32(address, out var word))
                {
                    return false;
                }

                // BR Xn：1101 0110 0001 1111 0000 00nn nnn0 0000；BLR Xn：1101 0110 0011 1111 0000 00nn nnn0 0000。
                if ((word & 0xFFFFFC1F) is 0xD61F0000 or 0xD63F0000)
                {
                    return true;
                }
            }

            return false;
        }

        /// <summary>
        /// 整段函数体（按 .eh_frame 边界，没有边界时最多 64 条）里所有 <c>bl</c> / 尾跳 <c>b</c> 的目标——不管分支。
        /// 与 <see cref="HelperBodyTrace"/> 的直线轨迹不同，这里只问"体里可能调到谁"。
        /// </summary>
        private IEnumerable<ulong> BodyCallTargets(ulong entry)
        {
            var end = _functionEnds.TryGetValue(entry, out var known) ? known : entry + 64 * 4;
            for (var address = entry; address + 4 <= end; address += 4)
            {
                if (!image.TryReadUInt32(address, out var word))
                {
                    yield break;
                }

                if ((word & 0x7C000000) == 0x14000000)
                {
                    var imm26 = (int)(word & 0x3FFFFFF);
                    if ((imm26 & (1 << 25)) != 0)
                    {
                        imm26 |= unchecked((int)0xFC000000);
                    }

                    var target = unchecked(address + (ulong)((long)imm26 * 4));
                    if (target < entry || target >= end)
                    {
                        yield return target;
                    }
                }
            }
        }

        /// <summary>
        /// 整段函数体里经 <c>adrp xN, page</c> + <c>add xN, xN, #off</c> 取到的常量串（≤ 64 字节的可打印 C 串）。
        /// 只认这一对最常见的编码；中间夹别的指令不影响（按寄存器记页）。
        /// </summary>
        private IEnumerable<string> BodyStringReferences(ulong entry)
        {
            var end = _functionEnds.TryGetValue(entry, out var known) ? known : entry + 64 * 4;
            var pages = new ulong?[32];
            for (var address = entry; address + 4 <= end; address += 4)
            {
                if (!image.TryReadUInt32(address, out var word))
                {
                    yield break;
                }

                if ((word & 0x9F000000) == 0x90000000)
                {
                    var immlo = (long)((word >> 29) & 3);
                    var immhi = (long)((word >> 5) & 0x7FFFF);
                    var imm = (immhi << 2) | immlo;
                    if ((imm & (1L << 20)) != 0)
                    {
                        imm |= -1L << 21;
                    }

                    pages[word & 0x1F] = unchecked((address & ~0xFFFUL) + (ulong)(imm << 12));
                    continue;
                }

                if ((word & 0xFF800000) == 0x91000000)
                {
                    var rd = (int)(word & 0x1F);
                    var rn = (int)((word >> 5) & 0x1F);
                    var imm12 = (ulong)((word >> 10) & 0xFFF);
                    if (((word >> 22) & 1) != 0)
                    {
                        imm12 <<= 12;
                    }

                    if (pages[rn] is { } page)
                    {
                        var candidate = page + imm12;
                        pages[rd] = rd == rn ? null : pages[rd];
                        if (image.TryReadCString(candidate, out var text, 64)
                            && text.Length > 0
                            && text.All(character => character is >= ' ' and <= '~'))
                        {
                            yield return text;
                        }
                    }

                    continue;
                }

                // 别的写目标寄存器的指令不追踪；写了 adrp 目标的寄存器在下一次 adrp 前不会再被当页用到——
                // 保守起见不清，误取的地址读不出可打印串就被丢掉。
            }
        }

        /// <summary>
        /// libunwind 的 <c>_Unwind_Resume</c>：体里 <c>_LIBUNWIND_ABORT("_Unwind_Resume() can't return")</c> 把
        /// <c>__func__</c> 当常量串传给 fprintf。LLVM libunwind（NDK r16 起，覆盖 Unity 2018–6000）都是这句。
        /// 它静态链进 libil2cpp，没有 PLT 名字；clang 给每个 C++ cleanup 落地点的收尾都是 <c>bl _Unwind_Resume</c>。
        /// </summary>
        private bool IsLibunwindResume(ulong entry) =>
            BodyStringReferences(entry).Any(text => text == "_Unwind_Resume");

        /// <summary>
        /// 识别 <c>il2cpp_codegen_get_executing_assembly(const RuntimeMethod* method)</c>（libil2cpp 2020–6000）：
        /// <c>ldr xA, [x0, #0x18|#0x20]</c>（<c>MethodInfo::klass</c>，2020 为 0x18、2021.2–6000 为 0x20）→
        /// <c>ldr xB, [xA, #0]</c>（<c>Il2CppClass::image</c>）→
        /// <c>ldr x0, [xB, #0x10]</c>（<c>Il2CppImage::assembly</c>）→ 尾调 <c>b GetAssemblyObject</c>。
        /// </summary>
        private bool TryGetExecutingAssemblyBody(ulong entry)
        {
            // 仅匹配 4 条指令的尾调包装，且不在 script.json 托管方法里（HelperWrapperBinder 只扫描未绑定目标）。
            Span<uint> words = stackalloc uint[4];
            for (var i = 0; i < 4; i++)
            {
                if (!image.TryReadUInt32(entry + (ulong)(i * 4), out words[i]))
                {
                    return false;
                }
            }

            // 1) ldr xA, [x0, #0x18 | #0x20]
            if ((words[0] & 0xFFC00000u) != 0xF9400000u)
            {
                return false;
            }

            var rn0 = (int)((words[0] >> 5) & 31);
            var rt0 = (int)(words[0] & 31);
            var off0 = ((words[0] >> 10) & 0xFFFu) << 3;
            if (rn0 != 0 || rt0 == 31 || (off0 != 0x18 && off0 != 0x20))
            {
                return false;
            }

            // 2) ldr xB, [xA, #0x0]
            if ((words[1] & 0xFFC00000u) != 0xF9400000u)
            {
                return false;
            }

            var rn1 = (int)((words[1] >> 5) & 31);
            var rt1 = (int)(words[1] & 31);
            var off1 = ((words[1] >> 10) & 0xFFFu) << 3;
            if (rn1 != rt0 || rt1 == 31 || off1 != 0)
            {
                return false;
            }

            // 3) ldr x0, [xB, #0x10]
            if ((words[2] & 0xFFC00000u) != 0xF9400000u)
            {
                return false;
            }

            var rn2 = (int)((words[2] >> 5) & 31);
            var rt2 = (int)(words[2] & 31);
            var off2 = ((words[2] >> 10) & 0xFFFu) << 3;
            if (rn2 != rt1 || rt2 != 0 || off2 != 0x10)
            {
                return false;
            }

            // 4) b target（不能是已识别的 Throw / ClassInit / ObjectNew 等别类助手）
            if ((words[3] & 0xFC000000u) != 0x14000000u)
            {
                return false;
            }

            var imm26 = (long)(words[3] & 0x03FFFFFFu);
            if ((imm26 & (1L << 25)) != 0)
            {
                imm26 |= ~((1L << 26) - 1);
            }

            var target = unchecked((ulong)((long)(entry + 12) + (imm26 << 2)));
            return target != entry
                && (!Known.TryGetValue(target, out var known) || known.Operation == RuntimeOperation.GetExecutingAssembly);
        }

        /// <summary>
        /// 识别 <c>Interlocked::ExchangePointer(void** loc, void* value)</c> 与
        /// <c>Interlocked::CompareExchangePointer(void** loc, void* value, void* comparand)</c>：
        /// 函数短小（不超过 32 条指令，至多一次写屏障 <c>bl</c>）、不先解引用 <c>[x1]/[x2]</c>，
        /// 含对 <c>[x0]</c> 的 ARM64 原子独占读写对（<c>ldxr/ldaxr</c> + <c>stxr/stlxr</c>）或 LSE <c>cas*/swp*</c>。
        /// </summary>
        private bool TryAtomicExchangeBody(ulong entry, out RuntimeOperation operation)
        {
            operation = default;
            var end = _functionEnds.TryGetValue(entry, out var known) ? Math.Min(known, entry + 32 * 4) : entry + 32 * 4;
            var sawRet = false;
            var blCount = 0;
            var sawLoadExX0 = false;
            var sawStoreExX0WithX1 = false;
            var sawCompareWithX2 = false;
            var sawLseCasX0 = false;
            var sawLseSwpX0 = false;
            var loadedReg = -1;
            var x1Reg = 1;
            var x2Reg = 2;

            for (var address = entry; address + 4 <= end; address += 4)
            {
                if (!image.TryReadUInt32(address, out var word))
                {
                    return false;
                }

                // `ret`
                if (word == 0xD65F03C0u)
                {
                    sawRet = true;
                    break;
                }

                // 跟踪简单的 `mov xD, xS` (`orr xD, xzr, xS`)
                if ((word & 0x7FE0FFE0u) == 0x2A0003E0u)
                {
                    var rd = (int)(word & 31);
                    var rm = (int)((word >> 16) & 31);
                    if (rm == x1Reg && rd != 31) x1Reg = rd;
                    if (rm == x2Reg && rd != 31) x2Reg = rd;
                    continue;
                }

                // `bl imm26`：至多允许 1 次（GarbageCollector::SetWriteBarrier），不允许多次或间接调用
                if ((word & 0xFC000000u) == 0x94000000u)
                {
                    if (++blCount > 1)
                    {
                        return false;
                    }

                    continue;
                }

                // `blr` / `br`：不是原子叶子
                if ((word & 0xFFFFFC1Fu) is 0xD63F0000u or 0xD61F0000u)
                {
                    return false;
                }

                // 原子指令前若先读 `[x1]` / `[x2]`（如完全共享泛型传值指针的 CompareExchange 变体），实参约定不同，不绑。
                if (!sawLoadExX0 && !sawLseCasX0 && !sawLseSwpX0
                    && (word & 0xBFC00000u) == 0xB9400000u)
                {
                    var rn = (int)((word >> 5) & 31);
                    if (rn == 1 || rn == 2)
                    {
                        return false;
                    }
                }

                // 32/64-bit `ldxr` / `ldaxr Rt, [Rn]`
                if ((word & 0xBFFF7C00u) == 0x885F7C00u)
                {
                    var rn = (int)((word >> 5) & 31);
                    if (rn == 0)
                    {
                        sawLoadExX0 = true;
                        loadedReg = (int)(word & 31);
                    }

                    continue;
                }

                // 32/64-bit `stxr` / `stlxr Ws, Rt, [Rn]`
                if ((word & 0xBFE07C00u) == 0x88007C00u)
                {
                    var rn = (int)((word >> 5) & 31);
                    var rt = (int)(word & 31);
                    if (rn == 0 && (rt == 1 || rt == x1Reg))
                    {
                        sawStoreExX0WithX1 = true;
                    }

                    continue;
                }

                // `cmp Xn, Xm` (`subs xzr, Xn, Xm`) 比较读出的值与 x2（comparand）
                if (sawLoadExX0 && (word & 0x7FE0FC1Fu) == 0x6B00001Fu)
                {
                    var rn = (int)((word >> 5) & 31);
                    var rm = (int)((word >> 16) & 31);
                    if ((rn == loadedReg && (rm == 2 || rm == x2Reg))
                        || (rm == loadedReg && (rn == 2 || rn == x2Reg)))
                    {
                        sawCompareWithX2 = true;
                    }

                    continue;
                }

                // ARMv8.1 LSE `cas`/`casa`/`casl`/`casal Rs, Rt, [Rn]`
                if ((word & 0xBF207C00u) == 0x88A07C00u)
                {
                    var rn = (int)((word >> 5) & 31);
                    var rt = (int)(word & 31);
                    if (rn == 0 && (rt == 1 || rt == x1Reg))
                    {
                        sawLseCasX0 = true;
                    }

                    continue;
                }

                // ARMv8.1 LSE `swp`/`swpa`/`swpl`/`swpal Rs, Rt, [Rn]`
                if ((word & 0xBF20FC00u) == 0xB8208000u)
                {
                    var rn = (int)((word >> 5) & 31);
                    var rs = (int)((word >> 16) & 31);
                    if (rn == 0 && (rs == 1 || rs == x1Reg))
                    {
                        sawLseSwpX0 = true;
                    }
                }
            }

            if (!sawRet)
            {
                return false;
            }

            if (sawLseCasX0 || (sawLoadExX0 && sawStoreExX0WithX1 && sawCompareWithX2))
            {
                operation = RuntimeOperation.CompareExchange;
                return true;
            }

            if (sawLseSwpX0 || (sawLoadExX0 && sawStoreExX0WithX1 && !sawCompareWithX2))
            {
                operation = RuntimeOperation.Exchange;
                return true;
            }

            return false;
        }

        /// <summary>
        /// <c>InterfaceFuncInvokerN&lt;…&gt;::Invoke(slot, itf, obj, …)</c>（clang 在冷路径上不内联，留成一个函数）查接口槽的那段（libil2cpp 2019–6000）：
        /// 读对象的 klass（<c>ldr x8, [obj]</c>）、读接口个数（<c>ldrh</c> klass 上的一格）、循环里拿表项和接口 klass 比（<c>cmp</c>）、
        /// 命中后把槽号按 16 位加到偏移上（<c>add w9, w9, wSlot, uxth</c>）。三个来源都追到入口实参寄存器才算。
        /// </summary>
        private bool TryInterfaceSearchBody(ulong entry, out int objectRegister, out int classRegister, out int slotRegister)
        {
            objectRegister = classRegister = slotRegister = -1;
            const int NotArgument = -1;
            var origin = new int[32];
            Array.Fill(origin, NotArgument);
            for (var register = 0; register < 8; register++)
            {
                origin[register] = register;
            }

            var klass = -1;
            var sawCount = false;
            var sawIndirectCall = false;
            // 多实参的 InterfaceActionInvokerN / InterfaceFuncInvokerN 序言与尾声要保存/恢复多对 callee-saved 寄存器，体长超过 32 条。
            var end = _functionEnds.TryGetValue(entry, out var known) ? Math.Min(known, entry + 64 * 4) : entry + 64 * 4;
            for (var address = entry; address + 4 <= end; address += 4)
            {
                if (!image.TryReadUInt32(address, out var word))
                {
                    return false;
                }

                var first = (int)(word & 31);
                var second = (int)((word >> 5) & 31);
                var third = (int)((word >> 16) & 31);
                if ((word & 0xFFE0FFE0) is 0xAA0003E0 or 0x2A0003E0)
                {
                    origin[first] = origin[third];
                }
                else if ((word & 0xFFFFFC00) == 0xF9400000 && klass < 0 && origin[second] != NotArgument)
                {
                    objectRegister = origin[second];
                    klass = first;
                    origin[first] = NotArgument;
                }
                else if ((word & 0xFFC00000) == 0x79400000 && second == klass)
                {
                    sawCount = true;
                    origin[first] = NotArgument;
                }
                else if ((word & 0xFFE0FC1F) == 0xEB00001F && sawCount && classRegister < 0)
                {
                    classRegister = origin[third] != NotArgument ? origin[third] : origin[second];
                }
                else if ((word & 0xFFE0FC00) == 0x0B202000 && classRegister >= 0 && origin[third] != NotArgument)
                {
                    slotRegister = origin[third];
                }
                // 查到之后尾跳到方法上（`br xN`）或经寄存器调完返回（`blr xN; …; ret`）的才是 invoker；
                // 直接 `ret` 的是把 invoke data 交回去的查询（Class::GetInterfaceInvokeDataFromVTable）。
                else if ((word & 0xFFFFFC1F) == 0xD61F0000 && slotRegister >= 0)
                {
                    return objectRegister != classRegister && objectRegister != slotRegister && classRegister != slotRegister;
                }
                else if ((word & 0xFFFFFC1F) == 0xD63F0000 && slotRegister >= 0)
                {
                    sawIndirectCall = true;
                }
                else if (word == 0xD65F03C0)
                {
                    return sawIndirectCall && objectRegister != classRegister && objectRegister != slotRegister && classRegister != slotRegister;
                }
            }

            return false;
        }

        /// <summary>
        /// x0..x2 里正好一个对象（≥ 90% 看不出来源）、一个小立即数槽号（≥ 90%，槽号 0 编成 <c>mov w2, wzr</c>）、
        /// 一个接口 klass（≥ 50% 直接读自 TypeInfo 槽，其余多是提进 callee-saved 后线性扫描丢了来源）。
        /// </summary>
        private static bool TryInterfaceInvokeProtocol(SiteStatistics statistics, out int objectRegister, out int classRegister, out int slotRegister)
        {
            objectRegister = classRegister = slotRegister = -1;
            for (var register = 0; register < 3; register++)
            {
                if ((statistics.Count(register, ArgumentKind.Immediate) + statistics.Count(register, ArgumentKind.Zero)) * 10 >= statistics.Sites * 9)
                {
                    slotRegister = register;
                }
                else if (statistics.Count(register, ArgumentKind.ClassValue) * 2 >= statistics.Sites
                    && (statistics.Count(register, ArgumentKind.SlotAddress) + statistics.Count(register, ArgumentKind.MethodValue)) * 100 < statistics.Sites)
                {
                    classRegister = register;
                }
                else if (statistics.Mostly(register, ArgumentKind.Other))
                {
                    objectRegister = register;
                }
            }

            return statistics.Sites >= 20 && objectRegister >= 0 && classRegister >= 0 && slotRegister >= 0;
        }

        // ------------------------------------------------------------------ 3. 收敛

        public void Close(IEnumerable<ulong> candidates)
        {
            var pending = new HashSet<ulong>(candidates.Where(IsBindable));
            for (var round = 0; round < MaximumRounds && pending.Count > 0; round++)
            {
                var progressed = false;
                var exceptionFactoryVotes = new Dictionary<ulong, int>();
                foreach (var candidate in pending.ToArray())
                {
                    if ((ClassifyNullCheck(candidate) ?? ClassifyOutlinedClassInit(candidate) ?? ClassifyOutlinedUnbox(candidate)) is { } guarded)
                    {
                        Bind(candidate, guarded.Identity, guarded.Rule, guarded.Detail);
                        pending.Remove(candidate);
                        progressed = true;
                        continue;
                    }

                    var trace = ThrowAwareTrace(candidate);
                    if (Classify(trace) is not { } classified)
                    {
                        VoteExceptionFactory(trace, exceptionFactoryVotes);
                        // 体里调到的目标本身还没名字：也放进待办，下一轮可能就有了。
                        foreach (var call in trace.Calls)
                        {
                            if (IsBindable(call.Target) && pending.Add(call.Target))
                            {
                                progressed = true;
                            }
                        }

                        continue;
                    }

                    Bind(candidate, classified.Identity, classified.Rule, classified.Detail);
                    pending.Remove(candidate);
                    progressed = true;
                }

                // 导出的 il2cpp_exception_from_name_msg 走的是 `const char*` 重载；GetXxxException 一族调的是内部的
                // StringView 重载，没有 C API 直达。但只有异常构造会传 ("System", "…Exception") 这对常量串：
                // 至少两个小函数这样调同一个目标，它就是 Exception::FromNameMsg。
                foreach (var (factory, votes) in exceptionFactoryVotes)
                {
                    if (votes >= 2 && IsBindable(factory))
                    {
                        Bind(
                            factory,
                            new HelperIdentity(RuntimeOperation.ExceptionNew, "Exception::FromNameMsg", HelperOperationMap.DefaultEffects(RuntimeOperation.ExceptionNew), ArgumentMap: [0, 1, 2, 3]),
                            "helper.exception-factory",
                            $"0x{factory:X}：{votes} 个小函数传 (\"System\", \"…Exception\") 常量串对调它");
                        progressed = true;
                    }
                }

                if (!progressed)
                {
                    break;
                }
            }
        }

        private void VoteExceptionFactory(HelperBodyTrace trace, Dictionary<ulong, int> votes)
        {
            if (trace.Calls.Length == 0 || trace.TailTarget is null && !trace.Returns)
            {
                return;
            }

            var last = trace.Calls[^1];
            if (Known.ContainsKey(last.Target)
                || last.Arguments.Length < 3
                || last.Arguments[1] is not HelperBodyTrace.Source.Address { Value: var nsAddress }
                || last.Arguments[2] is not HelperBodyTrace.Source.Address { Value: var nameAddress }
                || !image.TryReadCString(nsAddress, out var ns, 64)
                || !image.TryReadCString(nameAddress, out var name, 128)
                || string.IsNullOrEmpty(ns)
                || string.IsNullOrEmpty(name)
                || !ns.StartsWith("System", StringComparison.Ordinal)
                || !name.EndsWith("Exception", StringComparison.Ordinal))
            {
                return;
            }

            votes[last.Target] = votes.GetValueOrDefault(last.Target) + 1;
        }

        private readonly record struct Classified(HelperIdentity Identity, string Rule, string Detail);

        /// <summary>
        /// il2cpp 的 <c>NullCheck(p)</c> 被 clang 描成了函数（sanandreas 那份构建，托管代码里一处成员访问前一次 <c>bl</c>）：
        /// <c>cbz x0, L; ret; L: … bl 抛 NullReferenceException</c>。快路径原样返回 x0；慢路径第一次调用必须是已经认出、
        /// 抛的正是 NullReferenceException 的 helper（它不返回，之后的指令已是别的函数）。直线轨迹在 cbz 处就停了，这里单独认。
        /// </summary>
        private Classified? ClassifyNullCheck(ulong entry)
        {
            const uint CompareAndBranchZeroX0 = 0xB4000000;
            if (!image.TryReadUInt32(entry, out var first)
                || (first & 0xFF00001F) != CompareAndBranchZeroX0
                || !image.TryReadUInt32(entry + 4, out var second)
                || second != 0xD65F03C0)
            {
                return null;
            }

            var displacement = (int)((first >> 5) & 0x7FFFF) << 13 >> 11;
            var slow = (ulong)((long)entry + displacement);
            var trace = HelperBodyTrace.Read(image, slow, _functionEnds.TryGetValue(entry, out var end) ? end : null);
            if (trace.Calls.Length == 0
                || !Known.TryGetValue(trace.Calls[0].Target, out var thrower)
                || thrower.Operation != RuntimeOperation.Throw
                || thrower.ManagedType is not { Namespace: "System", Name: "NullReferenceException" })
            {
                return null;
            }

            return new Classified(
                new HelperIdentity(
                    RuntimeOperation.NullCheck,
                    "NullCheck",
                    HelperOperationMap.DefaultEffects(RuntimeOperation.NullCheck),
                    ArgumentCount: 1,
                    ArgumentMap: [0]),
                "helper.null-check",
                $"0x{entry:X}：cbz x0 → ret，否则 {thrower.DisplayName}");
        }

        /// <summary>
        /// il2cpp 的类初始化守卫（<c>if (!klass-&gt;cctor_finished) il2cpp_runtime_class_init(klass)</c>）多数内联在调用方，有时被 clang 描成函数（blockdefenders 的冷路径上）：
        /// <c>ldr wA, [x0, #K]; cbz wA, S; ret; S: b 慢路径</c>（或 <c>cbnz</c> 跳到 <c>ret</c>）。慢路径已认出是 ClassInit，它就是带守卫的 ClassInit。
        /// 这种函数只在冷路径上出现，调用点统计永远不够。没认出来时留成 <c>call.unknown(klass)</c>，又被当成在分配：<c>new Type();</c>。
        /// </summary>
        private Classified? ClassifyOutlinedClassInit(ulong entry)
        {
            const uint Return = 0xD65F03C0;
            if (!image.TryReadUInt32(entry, out var load)
                || (load & 0xFFC003E0) != 0xB9400000
                || !image.TryReadUInt32(entry + 4, out var test)
                || (test & 0x7F000000) != 0x34000000
                || (test >> 31) != 0
                || (test & 0x1F) != (load & 0x1F))
            {
                return null;
            }

            var branch = unchecked(entry + 4 + (ulong)((long)((int)((test >> 5) & 0x7FFFF) << 13 >> 13) * 4));
            var (returnAt, slowAt) = (test & 0x01000000) != 0
                ? (branch, entry + 8) // cbnz wA, R; b 慢路径
                : (entry + 8, branch); // cbz wA, S; ret; S: b 慢路径
            if (!image.TryReadUInt32(returnAt, out var returned)
                || returned != Return
                || !image.TryReadUInt32(slowAt, out var jump)
                || (jump & 0xFC000000) != 0x14000000)
            {
                return null;
            }

            var slow = unchecked(slowAt + (ulong)((long)((int)(jump & 0x3FFFFFF) << 6 >> 6) * 4));
            if (!Known.TryGetValue(slow, out var init) || init.Operation != RuntimeOperation.ClassInit)
            {
                return null;
            }

            return new Classified(
                new HelperIdentity(
                    RuntimeOperation.ClassInit,
                    init.DisplayName,
                    HelperOperationMap.DefaultEffects(RuntimeOperation.ClassInit),
                    ArgumentCount: 1,
                    ArgumentMap: [0]),
                "helper.outlined-class-init",
                $"0x{entry:X}：[x0 + {(load >> 10 & 0xFFF) * 4}] 非零即返回，否则尾调 0x{slow:X}（{init.DisplayName}）");
        }

        /// <summary>
        /// il2cpp 的 <c>UnBox(obj, klass)</c> 被 clang 描成了函数（game_1 那份 Unity 6 构建，第三方程序集里拆箱多数 <c>bl</c> 它）：
        /// <c>cbz x0, N</c>；<c>obj-&gt;klass-&gt;[E]</c> 与 <c>klass-&gt;[E]</c>（同一位移，libil2cpp 里是 element_class）比较，<c>b.ne F</c>；
        /// 相等就尾跳已认出的 <c>Object::Unbox(obj)</c>。N 处第一次调用抛 NullReferenceException，F 处第一次调用抛 InvalidCastException
        /// （都已认出）。结果是载荷地址，规范实参 (obj, klass)：拆箱的折叠按 klass 或支配它的类型测试定 T。
        /// </summary>
        private Classified? ClassifyOutlinedUnbox(ulong entry)
        {
            const string Instance = "obj", Klass = "klass", InstanceKlass = "obj.klass", Opaque = "?";
            var end = _functionEnds.TryGetValue(entry, out var functionEnd) ? functionEnd : entry + 0x60;
            var registers = new string[32];
            Array.Fill(registers, Opaque);
            registers[0] = Instance;
            registers[1] = Klass;
            ulong? nullPath = null;
            ulong? failPath = null;
            string? compared = null;
            for (var address = entry; address < end; address += 4)
            {
                if (!image.TryReadUInt32(address, out var instruction))
                {
                    return null;
                }

                switch (instruction)
                {
                    // str x30, [sp, #-16]! / stp x29, x30, [sp, #-16]! / mov x29, sp / paciasp；ldr x30, [sp], #16 / ldp x29, x30, [sp], #16 / autiasp
                    case 0xF81F0FFE or 0xA9BF7BFD or 0x910003FD or 0xD503233F or 0xF84107FE or 0xA8C17BFD or 0xD50323BF:
                        continue;
                }

                if ((instruction & 0xFF000000) == 0xB4000000)
                {
                    // cbz xt, N：对象为空就去抛空引用。
                    if (nullPath is not null || compared is not null || registers[instruction & 0x1F] != Instance)
                    {
                        return null;
                    }

                    nullPath = (ulong)((long)address + ((int)((instruction >> 5) & 0x7FFFF) << 13 >> 11));
                    continue;
                }

                if ((instruction & 0xFFC00000) == 0xF9400000)
                {
                    // ldr xt, [xn, #imm]：对象头第一格是 klass，两个 klass 里各取同一格。
                    var source = registers[(instruction >> 5) & 0x1F];
                    var offset = ((instruction >> 10) & 0xFFF) * 8;
                    registers[instruction & 0x1F] = source == Instance && offset == 0
                        ? InstanceKlass
                        : source is InstanceKlass or Klass && offset > 0 ? $"{source}@{offset}" : Opaque;
                    continue;
                }

                if ((instruction & 0xFFE0FC1F) == 0xEB00001F)
                {
                    // cmp xn, xm（subs xzr, xn, xm）：一边是对象的 klass 那一格，另一边是 klass 的同一格。
                    var left = registers[(instruction >> 5) & 0x1F];
                    var right = registers[(instruction >> 16) & 0x1F];
                    if (nullPath is null || compared is not null || SameSlotOfBothClasses(left, right) is not { } slot)
                    {
                        return null;
                    }

                    compared = slot;
                    continue;
                }

                if ((instruction & 0xFF00001F) == 0x54000001)
                {
                    // b.ne F：不等去抛无效转换，相等顺下去。
                    if (compared is null || failPath is not null)
                    {
                        return null;
                    }

                    failPath = (ulong)((long)address + ((int)((instruction >> 5) & 0x7FFFF) << 13 >> 11));
                    continue;
                }

                if ((instruction & 0xFC000000) == 0x14000000 && failPath is not null && registers[0] == Instance)
                {
                    // b Object::Unbox：x0 还是对象。
                    var target = (ulong)((long)address + ((int)(instruction & 0x3FFFFFF) << 6 >> 4));
                    if (!Known.TryGetValue(target, out var unbox) || unbox.Operation != RuntimeOperation.Unbox
                        || !Throws(nullPath!.Value, "NullReferenceException") || !Throws(failPath.Value, "InvalidCastException"))
                    {
                        return null;
                    }

                    return new Classified(
                        new HelperIdentity(
                            RuntimeOperation.Unbox,
                            "UnBox",
                            HelperOperationMap.DefaultEffects(RuntimeOperation.Unbox),
                            ArgumentCount: 2,
                            ArgumentMap: [0, 1]),
                        "helper.outlined-unbox",
                        $"0x{entry:X}：cbz x0 → 抛空引用；obj->klass 与 klass 的 [{compared}] 不等 → 抛无效转换；否则尾跳 {unbox.DisplayName}");
                }

                return null;
            }

            return null;

            static string? SameSlotOfBothClasses(string left, string right) =>
                left.StartsWith(InstanceKlass + "@", StringComparison.Ordinal) && right == Klass + left[InstanceKlass.Length..] ? left[(InstanceKlass.Length + 1)..]
                : right.StartsWith(InstanceKlass + "@", StringComparison.Ordinal) && left == Klass + right[InstanceKlass.Length..] ? right[(InstanceKlass.Length + 1)..]
                : null;

            bool Throws(ulong path, string exception)
            {
                var thrown = HelperBodyTrace.Read(image, path, end);
                return thrown.Calls.Length > 0
                    && Known.TryGetValue(thrown.Calls[0].Target, out var thrower)
                    && thrower is { Operation: RuntimeOperation.Throw, ManagedType: { Namespace: "System", Name: var name } }
                    && name == exception;
            }
        }

        /// <summary>
        /// il2cpp 的 <c>ArrayElementTypeCheck(array, value)</c> 被 clang 描成了函数（colordots 那份构建，引用数组每次写元素前一次 <c>bl</c>）：
        /// <c>cbz x1, 返回</c>（值为空不查）；<c>IsInst(value, array-&gt;klass-&gt;element_class)</c>；<c>cbz x0, L</c>；返回。
        /// L 处第一个调用造的是 ArrayTypeMismatchException。认法：入口（可先存 x30 / 帧指针）跟踪 x0..x30 里装的是什么——
        /// 第 1 个实参、第 0 个实参指向的对象头（klass）、klass 里的一格；调已认出的 IsInst 时 x0 必须是第 1 个实参、x1 必须是
        /// 「klass 里的一格」，两条不失败的路都直接返回（不调别的、不写内存）。只看指令与已认出的 helper，不看是哪个版本。
        /// </summary>
        private Classified? ClassifyArrayStoreCheck(ulong entry)
        {
            const string Value = "value", Klass = "klass", Element = "element", Opaque = "?";
            var traced = Environment.GetEnvironmentVariable("IL2CPP_TRACE_HELPER_SITES") == $"0x{entry:X}";
            var end = _functionEnds.TryGetValue(entry, out var functionEnd) ? functionEnd : entry + 0x80;
            var registers = new string[32];
            Array.Fill(registers, Opaque);
            registers[0] = "array";
            registers[1] = Value;
            ulong? skip = null;
            ulong? fail = null;
            var checkedInstance = false;
            for (var address = entry; address < end && fail is null; address += 4)
            {
                if (!image.TryReadUInt32(address, out var instruction))
                {
                    return Reject("1");
                }

                switch (instruction)
                {
                    // str x30, [sp, #-16]! / stp x29, x30, [sp, #-16]! / mov x29, sp / paciasp
                    case 0xF81F0FFE or 0xA9BF7BFD or 0x910003FD or 0xD503233F:
                        continue;
                }

                if ((instruction & 0xFF000000) == 0xB4000000)
                {
                    // cbz xt, label：先是「值为空就跳过」，查过 IsInst 之后是「结果为空就失败」。
                    var register = (int)(instruction & 0x1F);
                    var target = (ulong)((long)address + ((int)((instruction >> 5) & 0x7FFFF) << 13 >> 11));
                    if (!checkedInstance && skip is null && registers[register] == Value)
                    {
                        skip = target;
                        continue;
                    }

                    if (checkedInstance && register == 0)
                    {
                        fail = target;
                        if (!ReturnsQuietly(address + 4))
                        {
                            return Reject("2");
                        }

                        continue;
                    }

                    return Reject("3");
                }

                if ((instruction & 0xFFC00000) == 0xF9400000)
                {
                    // ldr xt, [xn, #imm]：对象头第一格是 klass，klass 里再取一格。
                    var target = (int)(instruction & 0x1F);
                    var source = registers[(int)((instruction >> 5) & 0x1F)];
                    var offset = ((instruction >> 10) & 0xFFF) * 8;
                    registers[target] = source == "array" && offset == 0 ? Klass : source == Klass ? Element : Opaque;
                    continue;
                }

                if ((instruction & 0xFFE0FFE0) == 0xAA0003E0)
                {
                    // mov xd, xm
                    registers[instruction & 0x1F] = registers[(instruction >> 16) & 0x1F];
                    continue;
                }

                if ((instruction & 0xFC000000) == 0x94000000 && skip is not null && !checkedInstance)
                {
                    var target = (ulong)((long)address + ((int)(instruction & 0x3FFFFFF) << 6 >> 4));
                    if (!Known.TryGetValue(target, out var callee) || callee.Operation != RuntimeOperation.IsInst
                        || registers[0] != Value || registers[1] != Element)
                    {
                        return Reject("4");
                    }

                    checkedInstance = true;
                    Array.Fill(registers, Opaque, 0, 19);
                    continue;
                }

                return Reject("5");
            }

            if (fail is not { } failure || skip is not { } nullValue || !ReturnsQuietly(nullValue))
            {
                return Reject("6");
            }

            var thrown = HelperBodyTrace.Read(image, failure, _functionEnds.TryGetValue(entry, out var bound) ? bound : null);
            if (thrown.Calls.Length == 0
                || !Known.TryGetValue(thrown.Calls[0].Target, out var thrower)
                || thrower.Operation is not (RuntimeOperation.ExceptionNew or RuntimeOperation.Throw)
                || thrower.ManagedType is not { Namespace: "System", Name: "ArrayTypeMismatchException" })
            {
                return Reject("7");
            }

            return new Classified(
                new HelperIdentity(
                    RuntimeOperation.ArrayStoreCheck,
                    "ArrayElementTypeCheck",
                    HelperOperationMap.DefaultEffects(RuntimeOperation.ArrayStoreCheck),
                    ArgumentCount: 2,
                    ArgumentMap: [0, 1]),
                "helper.array-store-check",
                $"0x{entry:X}：cbz x1 → ret；IsInst(x1, [[x0] + k])，失败 {thrower.DisplayName}");

            Classified? Reject(string step)
            {
                if (traced)
                {
                    Console.Error.WriteLine($"[helper-check] 0x{entry:X} array-store-check 不认（第 {step} 处）");
                }

                return null;
            }

            // 从这里起直线走到 ret：不调别的、不写内存（恢复寄存器的读不算）。
            bool ReturnsQuietly(ulong from)
            {
                var path = HelperBodyTrace.Read(image, from, _functionEnds.TryGetValue(entry, out var limit) ? limit : null);
                return path.Returns && path.Calls.Length == 0 && !path.Opaque && !path.StoresThroughFirstArgument;
            }
        }

        /// <summary>
        /// clang <c>-moutline</c> 描出的数组带越界检查元素读取 helper（Unity 2020–6000 64 位 IL2CPP 通用）：
        /// <c>[可选保存 x30]; ldr wT, [x0, #0x18]; cmp w1, wT; b.hs fail; add xA, x0, x1, lsl/uxtw/sxtw #S; ldr {w0|x0|s0|d0}, [xA, #0x20]; [恢复 x30]; ret</c>，
        /// 失败路径抛出 <c>System.IndexOutOfRangeException</c>。
        /// </summary>
        private Classified? ClassifyArrayElementLoad(ulong entry)
        {
            const uint RetInstruction = 0xD65F03C0;
            var limit = _functionEnds.TryGetValue(entry, out var bound) ? bound : entry + 64;
            var maxEnd = Math.Min(limit, entry + 64);

            int lengthReg = -1;
            var compared = false;
            ulong? failTarget = null;
            int addrReg = -1;
            var loadedElement = false;
            var returned = false;

            for (var address = entry; address + 4 <= maxEnd; address += 4)
            {
                if (!image.TryReadUInt32(address, out var insn))
                {
                    return null;
                }

                // 序言 / 尾声栈操作（str x30, [sp, #-0x10]! / ldr x30, [sp], #0x10 / stp/ldp x29, x30 / mov x29, sp）。
                if (insn == 0xF81F0FFE || insn == 0xF84107FE
                    || (insn & 0xFFC07FFF) == 0xA9807BFD || (insn & 0xFFC07FFF) == 0xA8C07BFD
                    || insn == 0x910003FD)
                {
                    continue;
                }

                // 1) ldr wT, [x0, #0x18]（64 位 Il2CppArray::max_length 位移 0x18，imm12 = 6；允许 32/64 位加载）。
                if (lengthReg < 0
                    && ((insn & 0xFFFFFC00) == 0xB9401800 || (insn & 0xFFFFFC00) == 0xF9400C00)
                    && ((insn >> 5) & 0x1F) == 0)
                {
                    lengthReg = (int)(insn & 0x1F);
                    continue;
                }

                // 2) cmp w1, wT / cmp x1, xT（subs wzr/xzr, w1/x1, wT/xT；或互换两操作数但仅接 b.hs/b.ls）。
                if (lengthReg >= 0 && !compared
                    && ((insn & 0x7FE0FC1F) == 0x6B00001F)
                    && ((insn >> 5) & 0x1F) == 1
                    && ((insn >> 16) & 0x1F) == (uint)lengthReg)
                {
                    compared = true;
                    continue;
                }

                // 3) b.hs fail（cond == 0b0010 = 2）。
                if (compared && failTarget is null && (insn & 0xFF00001F) == 0x54000002)
                {
                    var imm19 = ((int)(insn >> 5) << 13) >> 13;
                    failTarget = (ulong)((long)address + (long)imm19 * 4);
                    continue;
                }

                // 4) add xA, x0, x1, lsl #S（shifted register: 0x8B000000 + Rm=1 + imm6<=3）或 add xA, x0, w1, uxtw/sxtw #S（extended: 0x8B204000 / 0x8B20C000）。
                if (failTarget is not null && addrReg < 0
                    && ((insn >> 5) & 0x1F) == 0
                    && ((insn >> 16) & 0x1F) == 1
                    && ((insn & 0xFFE00000) == 0x8B000000 && (((insn >> 10) & 0x3F) <= 3)
                        || (insn & 0xFFE0E000) == 0x8B204000 && (((insn >> 10) & 0x7) <= 3)
                        || (insn & 0xFFE0E000) == 0x8B20C000 && (((insn >> 10) & 0x7) <= 3)))
                {
                    addrReg = (int)(insn & 0x1F);
                    continue;
                }

                // 5) ldr{b|h|sb|sh|sw|} {w0|x0|s0|d0}, [xA, #0x20]（kIl2CppSizeOfArray = 0x20）。
                if (addrReg >= 0 && !loadedElement
                    && ((insn >> 5) & 0x1F) == (uint)addrReg
                    && (insn & 0x1F) == 0
                    && IsArrayDataOffsetLoad(insn))
                {
                    loadedElement = true;
                    continue;
                }

                // 6) ret
                if (loadedElement && insn == RetInstruction)
                {
                    returned = true;
                    break;
                }

                return null;
            }

            if (!returned || failTarget is not { } failure)
            {
                return null;
            }

            var thrown = HelperBodyTrace.Read(image, failure, limit);
            var throwsOutOfRange = thrown.Calls.Any(call =>
                Known.TryGetValue(call.Target, out var callee)
                && callee.Operation is RuntimeOperation.ExceptionNew or RuntimeOperation.Throw
                && callee.ManagedType is { Namespace: "System", Name: "IndexOutOfRangeException" });
            if (!throwsOutOfRange)
            {
                return null;
            }

            return new Classified(
                new HelperIdentity(
                    RuntimeOperation.ArrayElementLoad,
                    "ArrayElementLoad",
                    HelperOperationMap.DefaultEffects(RuntimeOperation.ArrayElementLoad),
                    ArgumentCount: 2,
                    ArgumentMap: [0, 1]),
                "helper.array-element-load",
                $"0x{entry:X}：bounds-checked arr[idx]（[x0+#0x18] 越界抛 IndexOutOfRangeException，取 [x0+x1<<S+#0x20]）");
        }

        private static bool IsArrayDataOffsetLoad(uint insn)
        {
            // 64 位 IL2CPP 数组首元素偏移固定为 0x20（32 字节）：
            // ldrb/ldrsb imm12 = 0x20 (32), ldrh/ldrsh imm12 = 0x10 (16), ldr w/ldrsw/ldr s imm12 = 0x08 (8), ldr x/ldr d imm12 = 0x04 (4)。
            var opc = insn & 0xFFC00000;
            var imm12 = (insn >> 10) & 0xFFF;
            return (opc is 0x39400000 or 0x39800000 or 0x39C00000 && imm12 == 0x20)
                || (opc is 0x79400000 or 0x79800000 or 0x79C00000 && imm12 == 0x10)
                || (opc is 0xB9400000 or 0xB9800000 or 0xBD400000 && imm12 == 0x08)
                || (opc is 0xF9400000 or 0xFD400000 && imm12 == 0x04);
        }

        private Classified? Classify(HelperBodyTrace trace)
        {
            // `dmb ish; ret`：il2cpp_codegen_memory_barrier()，volatile 字段访问两侧的全屏障。没有实参、没有结果，
            // 语句本身不对应任何源码。调用点常经 `b X` 蹦床到它（相同代码折叠），蹦床由下面的单跳规则继承。
            if (trace.IsBarrierOnly)
            {
                return new Classified(
                    new HelperIdentity(RuntimeOperation.MemoryBarrier, "il2cpp_codegen_memory_barrier", HelperOperationMap.DefaultEffects(RuntimeOperation.MemoryBarrier), ArgumentCount: 0),
                    "helper.memory-barrier",
                    $"0x{trace.Entry:X}：体只有 dmb 与 ret");
            }

            // cleanup 落地点的收尾 `bl _Unwind_Resume(exc)`：继续向外层展开，不返回。体带分支，直线轨迹认不了，按常量串认。
            if (trace.Opaque && IsLibunwindResume(trace.Entry))
            {
                return new Classified(
                    new HelperIdentity(RuntimeOperation.UnwindResume, "_Unwind_Resume", HelperOperationMap.DefaultEffects(RuntimeOperation.UnwindResume), ArgumentCount: 1, ArgumentMap: [0]),
                    "helper.unwind-resume",
                    $"0x{trace.Entry:X}：体里引用常量串 \"_Unwind_Resume\"（libunwind 的 _LIBUNWIND_ABORT）");
            }

            // 原子交换 / 比较交换叶子（`Interlocked::ExchangePointer` / `CompareExchangePointer`）：
            // ARM64 的 LL/SC 循环（`ldaxr [x0]` + 可选 `cmp …, x2` + `stlxr x1, [x0]` + 可选写屏障）或 LSE `swp*`/`cas*`，
            // 因回边循环被直线轨迹标成 Opaque，按 ISA 原子指令精确认出。
            if (TryAtomicExchangeBody(trace.Entry, out var atomicOp))
            {
                var arity = atomicOp == RuntimeOperation.CompareExchange ? 3 : 2;
                var name = atomicOp == RuntimeOperation.CompareExchange
                    ? "il2cpp_codegen_atomic_compare_exchange_pointer"
                    : "Interlocked::ExchangePointer";
                return new Classified(
                    new HelperIdentity(
                        atomicOp,
                        name,
                        HelperOperationMap.DefaultEffects(atomicOp),
                        ArgumentCount: arity,
                        ArgumentMap: IdentityMap(arity)),
                    atomicOp == RuntimeOperation.CompareExchange ? "helper.atomic-cmpxchg" : "helper.atomic-xchg",
                    $"0x{trace.Entry:X}：ARM64 原子读改写 [x0]");
            }

            // `il2cpp_codegen_get_executing_assembly(const RuntimeMethod* method)`（Unity 2020–6000）：
            // 精确 3 次偏移链解引用 `method->klass (+0x18/+0x20) -> image (+0x0) -> assembly (+0x10)` 装入 x0 后尾调 GetAssemblyObject。
            if (TryGetExecutingAssemblyBody(trace.Entry))
            {
                return new Classified(
                    new HelperIdentity(
                        RuntimeOperation.GetExecutingAssembly,
                        "il2cpp_codegen_get_executing_assembly",
                        HelperOperationMap.DefaultEffects(RuntimeOperation.GetExecutingAssembly),
                        ArgumentCount: 1,
                        ArgumentMap: [0]),
                    "helper.get-executing-assembly",
                    $"0x{trace.Entry:X}：method->klass->image->assembly 尾调 GetAssemblyObject");
            }

            if (trace.Calls.Length == 0)
            {
                return null;
            }

            // `__cxa_begin_catch; std::terminate`：C++ 侧 catch(...) 兜底，不返回。认出来但先不绑：落地点区域归约
            // 目前把"未解析的 call.unknown"当 personality 残渣吸掉，绑成零实参的 terminate 会让 finally 落地点
            // （Dispose）暴露成真正的处理器而整段退回 goto——那要等异常区域引擎把 finally 收成结构再放开。
            if (trace.Calls.Length >= 2
                && _plt.TryGetValue(trace.Calls[0].Target, out var first) && first == "__cxa_begin_catch"
                && _plt.TryGetValue(trace.Calls[1].Target, out var second) && TerminateNames.Contains(second))
            {
                return BindTerminate
                    ? new Classified(
                        new HelperIdentity(RuntimeOperation.Terminate, "__clang_call_terminate", HelperEffect.NoReturn, ArgumentCount: 0),
                        "helper.terminate",
                        $"0x{trace.Entry:X}：__cxa_begin_catch 后 {second}")
                    : null;
            }

            // `__cxa_allocate_exception; str ex, [x0]; __cxa_throw`：把托管异常裹进 C++ 异常抛出去（Exception::Raise 的内核），
            // 托管异常对象是第 0 个实参。
            if (trace.Calls.Length >= 2
                && _plt.TryGetValue(trace.Calls[0].Target, out var allocate) && allocate == "__cxa_allocate_exception"
                && _plt.TryGetValue(trace.Calls[^1].Target, out var cxaThrow) && cxaThrow == "__cxa_throw"
                && trace.StoresThroughFirstArgument)
            {
                return new Classified(
                    new HelperIdentity(RuntimeOperation.Throw, "Exception::RaiseInternal", HelperOperationMap.DefaultEffects(RuntimeOperation.Throw), ArgumentCount: 1, ArgumentMap: [0]),
                    "helper.cxa-throw",
                    $"0x{trace.Entry:X}：__cxa_allocate_exception 后 __cxa_throw");
            }

            // 蹦床 / 单调用包装：`b X`、`str x30; bl X; ldr x30; ret`。
            if (trace.Calls.Length == 1 && (trace.TailTarget is not null || trace.Returns))
            {
                var site = trace.Calls[0];
                return Known.TryGetValue(site.Target, out var target) ? Forward(trace, site, target) : null;
            }

            var last = trace.Calls[^1];
            if (!Known.TryGetValue(last.Target, out var terminal))
            {
                return null;
            }

            // 先 GetCorlib 再尾跳（或调用后返回）FromNameMsg：造异常的小函数。
            if ((trace.TailTarget is not null || trace.Returns) && terminal.Operation == RuntimeOperation.ExceptionNew)
            {
                return Forward(trace, last, terminal);
            }

            if (!trace.EndsAfterCall && trace.TailTarget is null)
            {
                return null;
            }

            if (terminal.Operation == RuntimeOperation.Terminate)
            {
                return new Classified(terminal with { Name = $"{terminal.Name}+wrap" }, "helper.wrapper", $"0x{trace.Entry:X} 收尾于 {terminal.DisplayName}");
            }

            if (terminal.Operation != RuntimeOperation.Throw)
            {
                return null;
            }

            // 收尾于一个已经知道抛什么的抛出 helper：一样。
            if (terminal is { ManagedType: not null, ArgumentCount: 0 })
            {
                return new Classified(terminal with { Name = $"{terminal.Name}+wrap" }, "helper.wrapper", $"0x{trace.Entry:X} 收尾于 {terminal.DisplayName}");
            }

            // 前面造了异常（类型已知）→ `throw new T()`。
            var constructed = trace.Calls
                .Take(trace.Calls.Length - 1)
                .Select(call => Known.TryGetValue(call.Target, out var callee) ? callee : null)
                .LastOrDefault(callee => callee is { Operation: RuntimeOperation.ExceptionNew, ManagedType: not null });
            if (constructed?.ManagedType is { } exceptionType)
            {
                return new Classified(
                    new HelperIdentity(
                        RuntimeOperation.Throw,
                        $"raise_{exceptionType.Name}",
                        HelperOperationMap.DefaultEffects(RuntimeOperation.Throw),
                        ArgumentCount: 0,
                        ManagedType: exceptionType,
                        Message: constructed.Message),
                    "helper.throw-new",
                    $"0x{trace.Entry:X}：造 {exceptionType.FullName} 后 Raise");
            }

            // Raise 的异常对象来自本函数的某个实参 → `throw ex`。
            var exceptionRegister = terminal.ArgumentMap.IsDefaultOrEmpty || terminal.ArgumentMap[0] < 0 ? 0 : terminal.ArgumentMap[0];
            if (exceptionRegister < last.Arguments.Length
                && last.Arguments[exceptionRegister] is HelperBodyTrace.Source.Argument { Index: var original })
            {
                return new Classified(
                    new HelperIdentity(
                        RuntimeOperation.Throw,
                        "raise_exception",
                        HelperOperationMap.DefaultEffects(RuntimeOperation.Throw),
                        ArgumentCount: 1,
                        ArgumentMap: [original]),
                    "helper.throw-arg",
                    $"0x{trace.Entry:X}：把第 {original} 个实参交给 Raise");
            }

            return null;
        }

        /// <summary>蹦床 / 包装继承目标的操作，实参映射按搬运折算；目标是 FromNameMsg 时从常量串读出异常类型。</summary>
        private Classified Forward(HelperBodyTrace trace, HelperBodyTrace.CallSite site, HelperIdentity target)
        {
            var identity = target with
            {
                Name = $"{target.Name}+{(site.IsTail ? "b" : "bl")}",
                ArgumentMap = ComposeMapFromCallee(target, site)
            };

            // Exception::FromNameMsg(image, ns, name, msg)：ns / name 是常量串 → 具体异常类型；msg 是本函数实参就带上，
            // 是常量串就记下字面量。
            var targetMap = target.ArgumentMap.IsDefaultOrEmpty ? IdentityMap(CanonicalArity(target.Operation)) : target.ArgumentMap;
            if (target.Operation == RuntimeOperation.ExceptionNew
                && target.ManagedType is null
                && ReadString(site, targetMap, 1, identifierOnly: true) is { } ns
                && ReadString(site, targetMap, 2, identifierOnly: true) is { } name)
            {
                var messageRegister = targetMap.Length > 3 ? targetMap[3] : 3;
                var messageSource = messageRegister >= 0 && messageRegister < site.Arguments.Length ? site.Arguments[messageRegister] : null;
                identity = identity with
                {
                    Name = $"get_{name}",
                    ManagedType = new TypeKey("mscorlib.dll", ns, name),
                    ArgumentMap = messageSource is HelperBodyTrace.Source.Argument { Index: var messageIndex } ? [messageIndex] : [],
                    ArgumentCount = messageSource is HelperBodyTrace.Source.Argument ? 1 : 0,
                    Message = messageSource is HelperBodyTrace.Source.Address { Value: var literal } && image.TryReadCString(literal, out var text, 1024) ? text : null
                };
                return new Classified(identity, "helper.exception-new", $"0x{trace.Entry:X}：FromNameMsg(\"{ns}\", \"{name}\")");
            }

            // 已经知道类型的造异常 helper 再包一层，消息由这一层写死（`b get_OverflowException` 前 adrp/add 常量串）。
            if (target.Operation == RuntimeOperation.ExceptionNew
                && target.ManagedType is not null
                && target.Message is null
                && !target.ArgumentMap.IsDefaultOrEmpty
                && target.ArgumentMap[0] >= 0
                && target.ArgumentMap[0] < site.Arguments.Length
                && site.Arguments[target.ArgumentMap[0]] is HelperBodyTrace.Source.Address { Value: var messageAddress }
                && image.TryReadCString(messageAddress, out var fixedMessage, 1024))
            {
                identity = identity with { ArgumentMap = [], ArgumentCount = 0, Message = fixedMessage };
            }

            return new Classified(identity, "helper.wrapper", $"0x{trace.Entry:X} → 0x{site.Target:X} {target.DisplayName}");
        }

        /// <summary>被调方规范实参 k 在它第 j 个寄存器里；本函数调用时该寄存器装的是本函数第 i 个实参 → k 来自 i。</summary>
        private static ImmutableArray<int> ComposeMapFromCallee(HelperIdentity callee, HelperBodyTrace.CallSite site)
        {
            var calleeMap = callee.ArgumentMap.IsDefaultOrEmpty ? IdentityMap(CanonicalArity(callee.Operation)) : callee.ArgumentMap;
            var map = ImmutableArray.CreateBuilder<int>(calleeMap.Length);
            foreach (var register in calleeMap)
            {
                map.Add(register >= 0 && register < site.Arguments.Length
                    && site.Arguments[register] is HelperBodyTrace.Source.Argument { Index: var original }
                    ? original
                    : -1);
            }

            return map.ToImmutable();
        }

        private string? ReadString(HelperBodyTrace.CallSite site, ImmutableArray<int> targetMap, int parameter, bool identifierOnly)
        {
            var register = parameter < targetMap.Length && targetMap[parameter] >= 0 ? targetMap[parameter] : parameter;
            if (register >= site.Arguments.Length || site.Arguments[register] is not HelperBodyTrace.Source.Address { Value: var address })
            {
                return null;
            }

            return image.TryReadCString(address, out var text, 256) && !string.IsNullOrEmpty(text)
                && (!identifierOnly || text.All(character => char.IsLetterOrDigit(character) || character is '.' or '_' or '`'))
                ? text
                : null;
        }
    }

    private static ImmutableArray<int> IdentityMap(int arity) =>
        Enumerable.Range(0, arity).ToImmutableArray();

    /// <summary>各操作的规范实参个数。</summary>
    internal static int CanonicalArity(RuntimeOperation operation) => operation switch
    {
        RuntimeOperation.ObjectNew => 1,
        RuntimeOperation.ArrayNew => 2,
        RuntimeOperation.ClassInit => 1,
        RuntimeOperation.TypeInit => 1,
        RuntimeOperation.MetadataInit => 1,
        RuntimeOperation.Box => 2,
        RuntimeOperation.Unbox => 1,
        RuntimeOperation.IsInst => 2,
        RuntimeOperation.CastClass => 2,
        RuntimeOperation.WriteBarrier => 2,
        RuntimeOperation.Throw => 1,
        RuntimeOperation.ExceptionNew => 4,
        RuntimeOperation.IsAssignableFrom => 2,
        RuntimeOperation.CompareExchange => 3,
        RuntimeOperation.Exchange => 2,
        RuntimeOperation.UnwindResume => 1,
        RuntimeOperation.FloatAggregateMultiply => 2,
        RuntimeOperation.NullCheck => 1,
        RuntimeOperation.ArrayStoreCheck => 2,
        _ => 0
    };
}
