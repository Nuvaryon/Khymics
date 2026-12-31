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
public static partial class HelperWrapperBinder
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
        Func<ulong, UsageSlotDescription?>? DescribeUsageSlot = null,
        string? CoreLibAssembly = null,
        Profiles.Il2CppRuntimeLayout? RuntimeLayout = null,
        IReadOnlyCollection<ulong>? DelegateBeginInvokeEntries = null,
        IReadOnlyCollection<ulong>? DelegateEndInvokeEntries = null);

    public static HelperAddressBindingTable Extend(
        IBinaryImage image,
        HelperAddressBindingTable seed,
        MethodBoundaryMap boundaries,
        Options? options = null)
    {
        ArgumentNullException.ThrowIfNull(image);
        ArgumentNullException.ThrowIfNull(seed);
        ArgumentNullException.ThrowIfNull(boundaries);
        if (image.Architecture != BinaryArchitecture.AArch64)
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
        // 协议层新认出的 IsInst / Interface / GenericVirtualMethodLookup 可能被 1-3 个调用点的无 FDE 短蹦床尾跳包装，立即向上闭包传播。
        context.Close(sites.Keys);
        // 元数据委托异步入口（MulticastDelegate::BeginInvoke / EndInvoke）锚定无符号 codegen helper，以及依赖 Unbox + IsInst/CastClass 的 UnBox_Any / UnboxNullable。
        context.ClassifyMetadataAnchoredDelegateHelpers();
        context.ClassifyBoxUnboxHelpers(sites);
        context.ClassifyLazyRuntimeHelpers(sites);
        context.Close(sites.Keys);
        // 体里调 IsInst 的检查 helper 要等 IsInst 按调用点协议与闭包认出来之后再认。
        context.ClassifyOutlinedChecks(sites);
        // 描出来的懒初始化快路径（InitFromCodegen）：体里的位守卫与慢路径在托管代码里的内联守卫对得上。
        context.ClassifyOutlinedInitGuards(sites);
        // 描出的 16×float 乘法叶子不在 script.json，也不走 codegen helper 名；按体认。
        context.ClassifyOutlinedValueOperators(sites);
        context.BindVeneerAliases();

        var guards = context.GuardedBindings(sites.Keys);
        if (context.Added.Count == 0)
        {
            return seed.WithGuards(guards);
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
        return new HelperAddressBindingTable(merged).WithGuards(guards);
    }

    /// <summary>托管方法体里所有 <c>bl</c> 到方法边界之外的目标。</summary>
    public static HashSet<ulong> CollectExternalCallTargets(IBinaryImage image, MethodBoundaryMap boundaries)
    {
        ArgumentNullException.ThrowIfNull(image);
        ArgumentNullException.ThrowIfNull(boundaries);
        if (image.Architecture != BinaryArchitecture.AArch64)
        {
            return [];
        }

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

    private sealed partial class Context(IBinaryImage image, MethodBoundaryMap boundaries, Options options)
    {
        private readonly IReadOnlyDictionary<ulong, string> _plt = options.PltSymbols ?? new Dictionary<ulong, string>();
        private readonly Dictionary<ulong, ulong> _functionEnds = FunctionEnds(image);
        private readonly Dictionary<ulong, ulong> _veneerTargets = [];
        private ulong _anchoredCxaAllocateException;
        private ulong _anchoredCxaThrow;

        public void BindVeneerAliases()
        {
            foreach (var (veneer, target) in _veneerTargets)
            {
                if (veneer != target && IsBindable(veneer) && Known.TryGetValue(target, out var identity))
                {
                    Bind(
                        veneer,
                        identity with { Name = $"{identity.Name}+veneer" },
                        "helper.veneer",
                        $"0x{veneer:X} AArch64 veneer → 0x{target:X}（{identity.DisplayName}）");
                }
            }
        }

        private ulong CanonicalizeVeneerTarget(ulong rawTarget)
        {
            var current = rawTarget;
            for (var hop = 0; hop < 4; hop++)
            {
                if (_plt.ContainsKey(current)
                    || Known.ContainsKey(current)
                    || boundaries.TryGetMethod(current, out _)
                    || !IsExecutable(current)
                    || !TryDecodeSingleVeneerStep(current, out var next)
                    || next == current
                    || (!IsExecutable(next) && !_plt.ContainsKey(next)))
                {
                    break;
                }

                current = next;
            }

            if (current != rawTarget)
            {
                _veneerTargets[rawTarget] = current;
            }

            return current;
        }

        private bool TryDecodeSingleVeneerStep(ulong entry, out ulong target)
        {
            if (VeneerResolver.TryDecodeSingleHop(image, entry, out target) && target != 0)
            {
                return true;
            }

            target = 0;
            var pc = entry;
            for (var pad = 0; pad < 2; pad++)
            {
                if (!image.TryReadUInt32(pc, out var prefix))
                {
                    return false;
                }

                // Skip BTI / PACIASP / PACIBSP / NOP landing pad instructions.
                if ((prefix & 0xFFFFF3FFu) == 0xD503241Fu
                    || prefix is 0xD503233Fu or 0xD503237Fu or 0xD503201Fu)
                {
                    pc += 4;
                    continue;
                }

                break;
            }

            return TryDecodeVeneerAt(pc, out target, out _);
        }

        private bool TryDecodeVeneerAt(ulong pc, out ulong target, out int instructionCount)
        {
            target = 0;
            instructionCount = 0;
            if (!image.TryReadUInt32(pc, out var w0) || !image.TryReadUInt32(pc + 4, out var w1))
            {
                return false;
            }

            // Form 1: LDR xT, #lit; BR/BRAAZ/BRABZ xT (8-byte literal veneer)
            if ((w0 & 0xFF000000u) == 0x58000000u)
            {
                var rt = (int)(w0 & 0x1Fu);
                if (rt is >= 8 and <= 17 && IsIndirectJumpOnRegister(w1, rt))
                {
                    var imm19 = ((int)((w0 >> 5) & 0x7FFFFu) << 13) >> 13;
                    var litAddr = unchecked(pc + (ulong)((long)imm19 * 4));
                    if (TryReadPointerOrRelocation(litAddr, out var resolved) && resolved != 0)
                    {
                        target = resolved;
                        instructionCount = 2;
                        return true;
                    }
                }
            }

            // Form 2 & 3: ADRP xA, page ...
            if ((w0 & 0x9F000000u) != 0x90000000u)
            {
                return false;
            }

            var rd0 = (int)(w0 & 0x1Fu);
            if (rd0 is < 8 or > 17)
            {
                return false;
            }

            var immlo = (long)((w0 >> 29) & 3u);
            var immhi = (long)((w0 >> 5) & 0x7FFFFu);
            var imm = (immhi << 2) | immlo;
            if ((imm & (1L << 20)) != 0)
            {
                imm |= -1L << 21;
            }

            var page = unchecked((pc & ~0xFFFUL) + (ulong)(imm << 12));
            if (!image.TryReadUInt32(pc + 8, out var w2))
            {
                return false;
            }

            // Form 2: ADRP xT, page; ADD xT, xT, #imm12{, lsl #12}; BR xT (12-byte long-branch veneer)
            if ((w1 & 0xFF800000u) == 0x91000000u
                && (int)(w1 & 0x1Fu) == rd0
                && (int)((w1 >> 5) & 0x1Fu) == rd0
                && IsIndirectJumpOnRegister(w2, rd0))
            {
                var imm12 = (ulong)((w1 >> 10) & 0xFFFu);
                if (((w1 >> 22) & 1u) != 0)
                {
                    imm12 <<= 12;
                }

                target = unchecked(page + imm12);
                instructionCount = 3;
                return true;
            }

            // Form 3: ADRP xA, page; LDR xB, [xA, #uimm]; {ADD xA, xA, #imm;} BR xB (GOT/PLT veneer)
            if ((w1 & 0xFFC00000u) == 0xF9400000u && (int)((w1 >> 5) & 0x1Fu) == rd0)
            {
                var rt1 = (int)(w1 & 0x1Fu);
                var slotAddr = unchecked(page + ((ulong)((w1 >> 10) & 0xFFFu) * 8UL));
                if (rt1 is >= 8 and <= 17)
                {
                    if (IsIndirectJumpOnRegister(w2, rt1)
                        && TryReadPointerOrRelocation(slotAddr, out var resolved12)
                        && resolved12 != 0)
                    {
                        target = resolved12;
                        instructionCount = 3;
                        return true;
                    }

                    if ((w2 & 0xFF800000u) == 0x91000000u
                        && image.TryReadUInt32(pc + 12, out var w3)
                        && IsIndirectJumpOnRegister(w3, rt1)
                        && TryReadPointerOrRelocation(slotAddr, out var resolved16)
                        && resolved16 != 0)
                    {
                        target = resolved16;
                        instructionCount = 4;
                        return true;
                    }
                }
            }

            return false;
        }

        private static bool IsIndirectJumpOnRegister(uint word, int register) =>
            (int)((word >> 5) & 0x1Fu) == register
            && ((word & 0xFFFFFC1Fu) == 0xD61F0000u
                || (word & 0xFFFFFBDFu) == 0xD61F081Fu);

        private bool TryReadPointerOrRelocation(ulong address, out ulong target)
        {
            if (image.TryGetRelocationTarget(address, out target) && target != 0)
            {
                return true;
            }

            if (image.TryReadBytes(address, 8, out var bytes) && bytes.Length == 8)
            {
                var candidate = System.Buffers.Binary.BinaryPrimitives.ReadUInt64LittleEndian(bytes.Span);
                if (candidate != 0 && IsExecutable(candidate))
                {
                    target = candidate;
                    return true;
                }
            }

            target = 0;
            return false;
        }

        private string CoreLibAssemblyName() =>
            string.IsNullOrWhiteSpace(options.CoreLibAssembly) ? "mscorlib.dll" : options.CoreLibAssembly;

        public Dictionary<ulong, HelperIdentity> Known { get; } = [];

        public List<HelperAddressBinding> Added { get; } = [];

        /// <summary>种子表里被更精确的身份（实参映射 / 异常类型）替掉的地址。</summary>
        public HashSet<ulong> Overridden { get; } = [];

        private static Dictionary<ulong, ulong> FunctionEnds(IBinaryImage image)
        {
            var ends = new Dictionary<ulong, ulong>();
            foreach (var bounds in image.EnumerateFunctionBounds())
            {
                if (bounds.EndAddress <= bounds.StartAddress)
                {
                    continue;
                }

                if (FdeSplitsConditionalBranch(image, bounds.StartAddress, bounds.EndAddress))
                {
                    continue;
                }

                // 同一入口多条 FDE 取最短：多出来的部分不能假定属于该函数。
                if (!ends.TryGetValue(bounds.StartAddress, out var existing) || bounds.EndAddress < existing)
                {
                    ends[bounds.StartAddress] = bounds.EndAddress;
                }
            }

            foreach (var symbol in image.Exports)
            {
                if (symbol.VirtualAddress != 0 && symbol.Size > 0 && !ends.ContainsKey(symbol.VirtualAddress))
                {
                    ends[symbol.VirtualAddress] = symbol.VirtualAddress + symbol.Size;
                }
            }

            return ends;
        }

        private static bool FdeSplitsConditionalBranch(IBinaryImage image, ulong start, ulong end)
        {
            if (end <= start || end - start > 64 * 4)
            {
                return false;
            }

            for (var pc = start; pc + 4 <= end; pc += 4)
            {
                if (!image.TryReadUInt32(pc, out var word))
                {
                    return false;
                }

                if ((word & 0xFF000010u) == 0x54000000u || (word & 0x7E000000u) == 0x34000000u)
                {
                    var imm19 = (int)((word >> 5) & 0x7FFFFu);
                    if ((imm19 & (1 << 18)) != 0)
                    {
                        imm19 |= unchecked((int)0xFFF80000u);
                    }

                    var target = unchecked(pc + (ulong)((long)imm19 * 4));
                    if (target < start || target >= end)
                    {
                        return true;
                    }
                }
                else if ((word & 0x7E000000u) == 0x36000000u)
                {
                    var imm14 = (int)((word >> 5) & 0x3FFFu);
                    if ((imm14 & (1 << 13)) != 0)
                    {
                        imm14 |= unchecked((int)0xFFFFC000u);
                    }

                    var target = unchecked(pc + (ulong)((long)imm14 * 4));
                    if (target < start || target >= end)
                    {
                        return true;
                    }
                }
            }

            return false;
        }

        private bool TryGetKnownCallee(ulong rawTarget, out HelperIdentity callee)
        {
            if (Known.TryGetValue(rawTarget, out callee!))
            {
                return true;
            }

            var canonical = CanonicalizeVeneerTarget(rawTarget);
            return canonical != rawTarget && Known.TryGetValue(canonical, out callee!);
        }

        private bool TryGetPltSymbol(ulong rawTarget, out string symbol)
        {
            if (_plt.TryGetValue(rawTarget, out symbol!))
            {
                return true;
            }

            var canonical = CanonicalizeVeneerTarget(rawTarget);
            return canonical != rawTarget && _plt.TryGetValue(canonical, out symbol!);
        }

        private bool IsCxaAllocateException(ulong rawTarget) =>
            (TryGetPltSymbol(rawTarget, out var symbol) && symbol == "__cxa_allocate_exception")
            || (_anchoredCxaAllocateException != 0 && CanonicalizeVeneerTarget(rawTarget) == _anchoredCxaAllocateException);

        private bool IsCxaThrow(ulong rawTarget) =>
            (TryGetPltSymbol(rawTarget, out var symbol) && symbol == "__cxa_throw")
            || (_anchoredCxaThrow != 0 && CanonicalizeVeneerTarget(rawTarget) == _anchoredCxaThrow);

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
                noReturn: target =>
                    (TryGetKnownCallee(target, out var callee) && (callee.Effects & HelperEffect.NoReturn) != 0)
                    || IsCxaThrow(target));

        private bool IsExecutable(ulong address) =>
            image.IsExecutableVirtualAddress(address);

        private bool IsBindable(ulong address) =>
            !Known.ContainsKey(address) && !_plt.ContainsKey(address) && IsExecutable(address) && !boundaries.TryGetMethod(address, out _);

        public GuardedHelperBindings? GuardedBindings(IEnumerable<ulong> sites) =>
            SkippedOperations.Contains(RuntimeOperation.ExceptionNew.CanonicalName()) ? null :
                GuardedHelperBindings.Create(image, image.Exports, _functionEnds, sites, IsBindable, CoreLibAssemblyName());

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
            _entryArgReadMasks.Clear();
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
            foreach (var symbol in image.Exports)
            {
                if (string.IsNullOrEmpty(symbol.Name)
                    || symbol.VirtualAddress == 0
                    || HelperOperationMap.FromName(symbol.Name) is not { } operation
                    || !IsExecutable(symbol.VirtualAddress))
                {
                    continue;
                }

                var api = new HelperIdentity(operation, symbol.Name, HelperOperationMap.DefaultEffects(operation));
                var refined = symbol.Name switch
                {
                    // il2cpp_get_exception_argument_null(const char* paramName)
                    "il2cpp_get_exception_argument_null" => api with
                    {
                        ManagedType = new TypeKey(CoreLibAssemblyName(), "System", "ArgumentNullException"),
                        ArgumentMap = [0],
                        ArgumentCount = 1
                    },
                    // il2cpp_gc_wbarrier_set_field(obj, targetAddress, object)：规范实参是 (dest, value)。
                    "il2cpp_gc_wbarrier_set_field" => api with { ArgumentMap = [1, 2] },
                    _ => null
                };

                // 种子表按名字绑的身份没有实参映射 / 异常类型；这里知道得更多就替掉。
                Bind(symbol.VirtualAddress, refined ?? api, "helper.dynsym", $"dynsym {symbol.Name} = {operation.CanonicalName()}", overwrite: refined is not null);
            }

            // 导出符号的体 → VM 实现；实现的体若还是转发，继续往下（GenericStore → GC_dirty）。
            Propagate(Known.Keys.ToArray());
            AnchorStaticCxaThrowFromRaiseException();

            // Object::GetVirtualMethod（RuntimeOperation.Virtual）多调用体里，唯一的外部尾跳目标即
            // GenericMethod::GetGenericVirtualMethod(vtableMethod, inflatedMethod)。从该导出锚点自动绑定它，
            // 随后由 Close() 传播到 il2cpp_codegen_get_generic_virtual_method_internal 及一切短蹦床包装。
            AnchorGenericVirtualMethodLookupFromVirtual();
        }

        private void AnchorStaticCxaThrowFromRaiseException()
        {
            foreach (var (entry, identity) in Known)
            {
                if (identity.Operation != RuntimeOperation.Throw
                    || !identity.Name.StartsWith("il2cpp_raise_exception", StringComparison.Ordinal))
                {
                    continue;
                }

                var raiseTrace = Trace(entry);
                if (raiseTrace.Calls.Length >= 2
                    && raiseTrace.StoresThroughFirstArgument
                    && raiseTrace.EndsAfterCall)
                {
                    var allocTarget = CanonicalizeVeneerTarget(raiseTrace.Calls[^2].Target);
                    var throwTarget = CanonicalizeVeneerTarget(raiseTrace.Calls[^1].Target);
                    if (allocTarget != 0 && throwTarget != 0 && allocTarget != throwTarget)
                    {
                        _anchoredCxaAllocateException = allocTarget;
                        _anchoredCxaThrow = throwTarget;
                        break;
                    }
                }
            }
        }

        private void AnchorGenericVirtualMethodLookupFromVirtual()
        {
            var virtualEntries = Known
                .Where(pair => pair.Value.Operation == RuntimeOperation.Virtual)
                .Select(pair => pair.Key)
                .ToArray();
            var boundAny = false;
            foreach (var entry in virtualEntries)
            {
                bool IsCandidateLookup(ulong target) =>
                    !Known.ContainsKey(target)
                    && !_plt.ContainsKey(target)
                    && IsExecutable(target)
                    && !boundaries.TryGetMethod(target, out _)
                    && !BodyHasIndirectBranch(target)
                    && !Trace(target).EndsAfterCall
                    && BodyReadsEntryArguments(target, 2)
                    && !BodyReadsEntryArguments(target, 3);

                var tailTargets = BodyExternalTailBranches(entry)
                    .Select(CanonicalizeVeneerTarget)
                    .Where(IsCandidateLookup)
                    .Distinct()
                    .ToArray();
                if (tailTargets.Length != 1)
                {
                    tailTargets = BodyCallTargets(entry)
                        .Select(CanonicalizeVeneerTarget)
                        .Where(IsCandidateLookup)
                        .Distinct()
                        .ToArray();
                }

                if (tailTargets.Length != 1)
                {
                    continue;
                }

                var lookupTarget = tailTargets[0];
                Bind(
                    lookupTarget,
                    new HelperIdentity(
                        RuntimeOperation.GenericVirtualMethodLookup,
                        "GenericMethod::GetGenericVirtualMethod",
                        HelperOperationMap.DefaultEffects(RuntimeOperation.GenericVirtualMethodLookup),
                        ArgumentCount: 2,
                        ArgumentMap: [0, 1]),
                    "helper.virtual-generic-lookup",
                    $"0x{entry:X}（Object::GetVirtualMethod）体调 0x{lookupTarget:X}（GenericMethod::GetGenericVirtualMethod）");
                boundAny = true;
            }

            if (boundAny)
            {
                Propagate(Known.Keys.ToArray());
            }
        }

        private IEnumerable<ulong> BodyExternalTailBranches(ulong entry)
        {
            var hasKnownEnd = _functionEnds.TryGetValue(entry, out var known);
            var end = hasKnownEnd ? known : entry + 64 * 4;
            var maxInternalTarget = entry;
            for (var address = entry; address + 4 <= end; address += 4)
            {
                if (!image.TryReadUInt32(address, out var word))
                {
                    yield break;
                }

                if (!hasKnownEnd && TryDecodeLocalForwardBranchTarget(address, word, entry, end, maxInternalTarget, out var forwardTarget) && forwardTarget > maxInternalTarget)
                {
                    maxInternalTarget = forwardTarget;
                }

                    // 仅匹配无链接分支 `B #imm26`（opcode 高 6 位 == 000101，即 0x14000000；排除 `BL` 0x94000000）。
                if ((word & 0xFC000000) == 0x14000000)
                {
                    var imm26 = (int)(word & 0x3FFFFFF);
                    if ((imm26 & (1 << 25)) != 0)
                    {
                        imm26 |= unchecked((int)0xFC000000);
                    }

                    var target = unchecked(address + (ulong)((long)imm26 * 4));
                    if (target < entry || (hasKnownEnd ? target >= end : address >= maxInternalTarget))
                    {
                        yield return CanonicalizeVeneerTarget(target);
                        if (!hasKnownEnd && address >= maxInternalTarget)
                        {
                            yield break;
                        }
                    }
                }
                else if (TryDecodeVeneerAt(address, out var veneerTarget, out var veneerCount))
                {
                    var resolved = CanonicalizeVeneerTarget(veneerTarget);
                    if (resolved < entry || resolved >= end)
                    {
                        yield return resolved;
                    }

                    address += (ulong)((veneerCount - 1) * 4);
                    if (!hasKnownEnd && address >= maxInternalTarget)
                    {
                        yield break;
                    }
                }
                else if (!hasKnownEnd && IsUnconditionalNonLinkTerminator(word) && address >= maxInternalTarget)
                {
                    yield break;
                }
            }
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
                if (Forwardee(trace, identity) is not { } site)
                {
                    continue;
                }

                var calleeTarget = CanonicalizeVeneerTarget(site.Target);
                if (_plt.ContainsKey(calleeTarget) || !IsExecutable(calleeTarget) || boundaries.TryGetMethod(calleeTarget, out _))
                {
                    continue;
                }

                var composed = ComposeMap(identity, site);
                // GenericStore(dest, value) = `*dest = value; SetWriteBarrier(dest)`：存值在这一层做完，被调方只拿 dest，
                // value 那一位不能再按寄存器巧合对上（x1 还装着 value 只是没人动它）。
                if (identity.Operation == RuntimeOperation.WriteBarrier && trace.StoresThroughFirstArgument && composed.Length >= 2)
                {
                    composed = [composed[0], -1];
                    if (composed[0] >= 0 && site.IsTail && site.PointerStore is { } store
                        && identity.ArgumentMap is [var location, var value] && store == (location, value)
                        && (!Known.TryGetValue(calleeTarget, out var known) || known.Operation == RuntimeOperation.WriteBarrier))
                    {
                        _gcMarks[calleeTarget] = _gcMarks.GetValueOrDefault(calleeTarget, composed[0]) == composed[0]
                            ? composed[0] : -1;
                    }
                }

                var derived = identity with
                {
                    Name = $"{identity.Name}::impl",
                    ArgumentMap = composed
                };
                // 种子表按 4 字节 B 蹦床绑过的实现只有名字没有映射 / 类型：同一操作、这里知道得更多就替掉。
                var refines = Known.TryGetValue(calleeTarget, out var existing)
                    && existing.Operation == derived.Operation
                    && existing.ArgumentMap.IsDefaultOrEmpty
                    && existing.ManagedType is null
                    && (derived.ManagedType is not null || !derived.ArgumentMap.IsDefaultOrEmpty);
                if (Known.ContainsKey(calleeTarget) && !refines)
                {
                    continue;
                }

                Bind(calleeTarget, derived, "helper.api-body", $"0x{address:X}（{identity.DisplayName}）的体调 0x{calleeTarget:X}", overwrite: refines);
                queue.Enqueue(calleeTarget);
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

                        var rawTarget = unchecked(address + (ulong)((long)imm26 * 4));
                        var target = CanonicalizeVeneerTarget(rawTarget);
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
                registers[rd] = basis.IsPage ? DescribeComputedAddress(basis.Page + immediate) : RegisterValue.Other;
                return;
            }

            // ldr xd, [xn, #imm]（64 位）：从页读 → GOT 里的槽地址，或槽里的值；从槽地址读 → 槽里的值。
            if ((word & 0xFFC00000) == 0xF9400000)
            {
                var offset = (ulong)(((word >> 10) & 0xFFF) * 8);
                var basis = registers[rn];
                if (basis.IsPage)
                {
                    registers[rd] = DescribeLoadedFromPage(basis.Page + offset);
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

            // mov wd/xd, #bitmask_imm（Clang 将 1/2/3/4/6/7/8/12/15/16 等位掩码小立即数编成 `orr wd/xd, wzr/xzr, #imm`；rd == 31 为 sp 除外）。
            if ((word & 0x7F8003E0u) == 0x320003E0u && rd != 31)
            {
                registers[rd] = new RegisterValue(ArgumentKind.Immediate);
                return;
            }

            // mov xd, xm / mov wd, wm（orr rd, zr, rm）。
            if ((word & 0x7FE0FFE0) == 0x2A0003E0)
            {
                var rm = (int)((word >> 16) & 0x1F);
                registers[rd] = rm == 31 ? new RegisterValue(ArgumentKind.Zero) : registers[rm];
                return;
            }

            // 分支 / 调用 / 返回类：不写通用寄存器；无条件跳转、调用（b / bl / br / blr）或 ret 之后临时寄存器（x0..x18）作废。
            // callee-saved（x19..x28）留着：编译器把 usage 槽地址 / klass 提到这些寄存器里在整个方法内复用，
            // 线性扫描跨过块边界时它们大多仍然有效（判定另有 ≥ 90% 的阈值兜底）。
            if ((word & 0x1C000000) == 0x14000000)
            {
                if ((word & 0xFC000000u) == 0x14000000u
                    || (word & 0xFC000000u) == 0x94000000u
                    || (word & 0xFFFFFC1Fu) == 0xD61F0000u
                    || (word & 0xFFFFFC1Fu) == 0xD63F0000u
                    || (word & 0xFFFFFC1Fu) == 0xD65F0000u)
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

        private RegisterValue DescribeComputedAddress(ulong address)
        {
            if (options.DescribeUsageSlot?.Invoke(address) is { ViaGot: false })
            {
                return new RegisterValue(ArgumentKind.SlotAddress, Address: address);
            }

            if (options.IsMetadataUsageSlot?.Invoke(address) == true)
            {
                return new RegisterValue(ArgumentKind.SlotAddress, Address: address);
            }

            return RegisterValue.Other;
        }

        private RegisterValue DescribeLoadedFromPage(ulong address)
        {
            if (options.DescribeUsageSlot?.Invoke(address) is { } described)
            {
                return described.ViaGot
                    ? new RegisterValue(ArgumentKind.SlotAddress, Address: address)
                    : new RegisterValue(KindOfUsage(described.Kind), Address: address);
            }

            if (options.IsMetadataUsageSlot?.Invoke(address) == true)
            {
                return new RegisterValue(ArgumentKind.OtherUsageValue, Address: address);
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

                var knownX0 = statistics.Sites - statistics.Count(0, ArgumentKind.Other);
                var exactSingleArg = BodyReadsEntryArguments(target, 1) && !BodyReadsEntryArguments(target, 2);
                if (statistics.UsageSlotArguments * 10 >= statistics.Sites * 9
                    || (exactSingleArg
                        && statistics.UsageSlotArguments * 2 >= statistics.Sites
                        && knownX0 >= 4
                        && statistics.UsageSlotArguments * 20 >= knownX0 * 19))
                {
                    var trace = Trace(target);
                    // 体里不能有别的已知操作（比如先 ClassInit 再读槽），否则不是单纯的懒初始化。
                    if (trace.Calls.Any(call => TryGetKnownCallee(call.Target, out var callee) && callee.Operation != RuntimeOperation.MetadataInit))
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
                if (!IsBindable(target))
                {
                    continue;
                }

                if ((ClassifyOutlinedInitGuard(target, sites) ?? ClassifyOutlinedRgctxInitType(target, sites)) is { } guard)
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
        /// Unity 2023+ / 6000 中被外提成独立函数的 <c>il2cpp_rgctx_init_type(rgctx_data, index)</c>：
        /// 首条指令 <c>ldr x0, [x0, w1/x1, uxtw/sxtw/lsl #3]</c> 从 RGCTX 表取出 <c>klass</c>，紧接在 <c>entry + 4</c> 执行与
        /// <see cref="ClassifyOutlinedInitGuard"/> 完全同构的 <c>InitFromCodegen(x0)</c> 位守卫与尾跳慢路径。
        /// </summary>
        private Classified? ClassifyOutlinedRgctxInitType(ulong entry, IReadOnlyDictionary<ulong, SiteStatistics> sites)
        {
            if (!image.TryReadUInt32(entry, out var first)
                || first is not (0xF8617800 or 0xF861D800 or 0xF861F800)
                || ClassifyOutlinedInitGuard(entry + 4, sites) is not { } innerGuard)
            {
                return null;
            }

            return new Classified(
                new HelperIdentity(
                    RuntimeOperation.Rgctx,
                    "il2cpp_rgctx_init_type",
                    HelperOperationMap.DefaultEffects(RuntimeOperation.Rgctx),
                    ArgumentCount: 2,
                    ArgumentMap: [0, 1]),
                "helper.outlined-rgctx-init-type",
                $"0x{entry:X}：ldr x0, [x0, x1<<3] 后接 {innerGuard.Detail}");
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
                var callsManagedMethod = false;
                foreach (var callee in BodyCallTargets(target))
                {
                    if (boundaries.TryGetMethod(callee, out _))
                    {
                        callsManagedMethod = true;
                        break;
                    }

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

                if (callsManagedMethod)
                {
                    continue;
                }

                var hasIndirect = BodyHasIndirectBranch(target);
                if (callsVirtual && callsBox)
                {
                    if (hasIndirect
                        && statistics.ResultRead * 10 <= statistics.Sites
                        && BodyReadsEntryArguments(target, 6))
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

                    if (!hasIndirect
                        && statistics.ResultRead > 0
                        && BodyReadsEntryArguments(target, 5))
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
                    && statistics.ResultRead == 0
                    && BodyReadsEntryArguments(target, 6))
                {
                    // 某些构建中 Object::GetVirtualMethod 被内联进 constrained_call 体；
                    // 须同时排除 C++ RAII 析构（如 FinallyHelper::~FinallyHelper(this)），验证不直调托管方法且入口实参 x0..x5 均被真正读取。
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
                    && statistics.Count(1, ArgumentKind.MethodValue) > 0
                    && BodyReadsEntryArguments(target, 3))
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

        /// <summary>
        /// 由元数据确认的委托异步入口（<c>MulticastDelegate::BeginInvoke</c> 与 <c>MulticastDelegate::EndInvoke</c>）直接锚定无导出符号的
        /// <c>il2cpp_codegen_delegate_begin_invoke(this, __d_args, callback, state)</c> 与 <c>il2cpp_codegen_delegate_end_invoke(result, __out_args)</c>：
        /// 在已绑定 <c>Box</c> / <c>ArrayNew</c> / <c>MetadataInit</c> / <c>Unbox</c> 后，每个委托的 <c>BeginInvoke</c> 尾部唯一未绑定外部调用即
        /// <c>DelegateBeginInvoke</c>（4 参），每个 <c>EndInvoke</c> 首部唯一未绑定外部调用即 <c>DelegateEndInvoke</c>（1–2 参）。
        /// </summary>
        public void ClassifyMetadataAnchoredDelegateHelpers()
        {
            var boundAny = false;
            if (options.DelegateBeginInvokeEntries is { Count: > 0 } beginEntries)
            {
                var candidateCounts = new Dictionary<ulong, int>();
                foreach (var entry in beginEntries)
                {
                    if (!boundaries.TryGetMethod(entry, out var boundary) || boundary.StartAddress != entry)
                    {
                        continue;
                    }

                    ulong? lastUnbound = null;
                    for (var pc = boundary.StartAddress; pc + 4 <= boundary.EndAddress; pc += 4)
                    {
                        if (!image.TryReadUInt32(pc, out var word) || (word & 0x7C000000u) != 0x14000000u)
                        {
                            continue;
                        }

                        var imm26 = (int)(word & 0x03FFFFFFu);
                        if ((imm26 & (1 << 25)) != 0)
                        {
                            imm26 |= unchecked((int)0xFC000000u);
                        }

                        var target = unchecked(pc + (ulong)((long)imm26 * 4));
                        if (target >= boundary.StartAddress && target < boundary.EndAddress)
                        {
                            continue;
                        }

                        if (IsBindable(target))
                        {
                            lastUnbound = target;
                        }
                    }

                    if (lastUnbound is { } cand)
                    {
                        candidateCounts[cand] = candidateCounts.GetValueOrDefault(cand) + 1;
                    }
                }

                foreach (var (cand, hits) in candidateCounts.OrderByDescending(p => p.Value))
                {
                    if (!IsBindable(cand)
                        || BodyHasIndirectBranch(cand)
                        || !BodyReadsEntryArguments(cand, 4)
                        || BodyReadsEntryArguments(cand, 5))
                    {
                        continue;
                    }

                    Bind(
                        cand,
                        new HelperIdentity(
                            RuntimeOperation.DelegateBeginInvoke,
                            "il2cpp_codegen_delegate_begin_invoke",
                            HelperOperationMap.DefaultEffects(RuntimeOperation.DelegateBeginInvoke),
                            ArgumentCount: 4,
                            ArgumentMap: [0, 1, 2, 3]),
                        "helper.delegate-begin-invoke",
                        $"0x{cand:X}：{hits} 个元数据委托 BeginInvoke 方法体的收尾调用锚定");
                    boundAny = true;
                    break;
                }
            }

            if (options.DelegateEndInvokeEntries is { Count: > 0 } endEntries)
            {
                var candidateCounts = new Dictionary<ulong, int>();
                foreach (var entry in endEntries)
                {
                    if (!boundaries.TryGetMethod(entry, out var boundary) || boundary.StartAddress != entry)
                    {
                        continue;
                    }

                    ulong? firstUnbound = null;
                    for (var pc = boundary.StartAddress; pc + 4 <= boundary.EndAddress; pc += 4)
                    {
                        if (!image.TryReadUInt32(pc, out var word) || (word & 0x7C000000u) != 0x14000000u)
                        {
                            continue;
                        }

                        var imm26 = (int)(word & 0x03FFFFFFu);
                        if ((imm26 & (1 << 25)) != 0)
                        {
                            imm26 |= unchecked((int)0xFC000000u);
                        }

                        var target = unchecked(pc + (ulong)((long)imm26 * 4));
                        if (target >= boundary.StartAddress && target < boundary.EndAddress)
                        {
                            continue;
                        }

                        if (IsBindable(target))
                        {
                            firstUnbound = target;
                            break;
                        }
                    }

                    if (firstUnbound is { } cand)
                    {
                        candidateCounts[cand] = candidateCounts.GetValueOrDefault(cand) + 1;
                    }
                }

                foreach (var (cand, hits) in candidateCounts.OrderByDescending(p => p.Value))
                {
                    if (!IsBindable(cand)
                        || BodyHasIndirectBranch(cand)
                        || !BodyReadsEntryArguments(cand, 1)
                        || BodyReadsEntryArguments(cand, 3))
                    {
                        continue;
                    }

                    Bind(
                        cand,
                        new HelperIdentity(
                            RuntimeOperation.DelegateEndInvoke,
                            "il2cpp_codegen_delegate_end_invoke",
                            HelperOperationMap.DefaultEffects(RuntimeOperation.DelegateEndInvoke),
                            ArgumentCount: 2,
                            ArgumentMap: [0, 1]),
                        "helper.delegate-end-invoke",
                        $"0x{cand:X}：{hits} 个元数据委托 EndInvoke 方法体的首调用锚定");
                    boundAny = true;
                    break;
                }
            }

            if (boundAny)
            {
                Propagate(Known.Keys.ToArray());
            }
        }

        /// <summary>
        /// 识别全共享泛型拆箱/转型助手 <c>UnBox_Any(RuntimeObject* obj, Il2CppClass* klass, void* storage)</c>
        /// 与可空值类型拆箱助手 <c>UnboxNullable(RuntimeObject* obj, Il2CppClass* elementKlass, void* nullableStorage)</c>
        /// （均归属 <see cref="RuntimeOperation.BoxUnbox"/>）：
        /// 严格读取 3 个入口实参 <c>x0..x2</c>、不含间接跳转、不调托管方法。
        /// </summary>
        public void ClassifyBoxUnboxHelpers(IReadOnlyDictionary<ulong, SiteStatistics> sites)
        {
            var boundAny = false;
            foreach (var (target, statistics) in sites)
            {
                var impl = UnwrapUnconditionalTrampolines(CanonicalizeVeneerTarget(target));
                if (!IsBindable(target)
                    || !IsExecutable(impl)
                    || boundaries.TryGetMethod(impl, out _)
                    || statistics.Sites < 1
                    || BodyHasIndirectBranch(impl)
                    || !BodyReadsEntryArguments(impl, 3)
                    || BodyReadsEntryArguments(impl, 4))
                {
                    continue;
                }

                var callsUnbox = false;
                var callsTypeCheck = false;
                var callsThrow = false;
                var callsMemcpy = false;
                var callsManaged = false;
                var calleeCount = 0;
                foreach (var callee in BodyCallTargets(impl).Concat(BodyExternalTailBranches(impl)).Distinct())
                {
                    calleeCount++;
                    if (boundaries.TryGetMethod(callee, out _))
                    {
                        callsManaged = true;
                        break;
                    }

                    if (_plt.TryGetValue(callee, out var pltName)
                        && (pltName.Contains("memcpy", StringComparison.Ordinal) || pltName.Contains("memmove", StringComparison.Ordinal)))
                    {
                        callsMemcpy = true;
                        continue;
                    }

                    var op = ResolveKnownOperation(callee);
                    if (op == RuntimeOperation.Unbox)
                    {
                        callsUnbox = true;
                    }
                    else if (op is RuntimeOperation.IsInst or RuntimeOperation.CastClass)
                    {
                        callsTypeCheck = true;
                    }
                    else if (op == RuntimeOperation.Throw)
                    {
                        callsThrow = true;
                    }
                }

                if (callsManaged)
                {
                    continue;
                }

                if (statistics.ResultRead > 0 && callsUnbox && callsTypeCheck)
                {
                    var boxUnboxId = new HelperIdentity(
                        RuntimeOperation.BoxUnbox,
                        "UnBox_Any",
                        HelperOperationMap.DefaultEffects(RuntimeOperation.BoxUnbox),
                        ArgumentCount: 3,
                        ArgumentMap: [0, 1, 2]);
                    if (impl != target && IsBindable(impl))
                    {
                        Bind(impl, boxUnboxId, "helper.box-unbox", $"0x{impl:X}：3 参函数体分路调用 Object::Unbox 与 IsInst/CastClass 并返回存储指针");
                    }
                    Bind(target, boxUnboxId, "helper.box-unbox", $"0x{target:X}：3 参函数体分路调用 Object::Unbox 与 IsInst/CastClass 并返回存储指针");
                    boundAny = true;
                    continue;
                }

                if (statistics.ResultRead == 0
                    && IsUnboxNullableBody(impl, callsUnbox, callsTypeCheck, callsThrow, callsMemcpy, calleeCount))
                {
                    var unboxNullId = new HelperIdentity(
                        RuntimeOperation.Unbox,
                        "UnboxNullable",
                        HelperEffect.MayThrow | HelperEffect.WritesMemory,
                        ArgumentCount: 3,
                        ArgumentMap: [0, 1, 2]);
                    if (impl != target && IsBindable(impl))
                    {
                        Bind(impl, unboxNullId, "helper.unbox-nullable", $"0x{impl:X}：3 参 void 函数体判空 x0 后向 [x2] 写出可空值类型载荷与 has_value");
                    }
                    Bind(target, unboxNullId, "helper.unbox-nullable", $"0x{target:X}：3 参 void 函数体判空 x0 后向 [x2] 写出可空值类型载荷与 has_value");
                    boundAny = true;
                }
            }

            if (boundAny)
            {
                Propagate(Known.Keys.ToArray());
            }
        }

        private bool IsUnboxNullableBody(ulong entry, bool callsUnbox, bool callsTypeCheck, bool callsThrow, bool callsMemcpy, int calleeCount)
        {
            // Object::UnboxNullable(obj, nullableArgumentClass, storage):
            // 1) Tests obj (x0) against null (cbz/cbnz);
            // 2) Writes 1-byte has_value flag (strb wzr / strb wOne) into storage;
            // 3) Either calls Unbox / memcpy or performs inline payload copy from obj + sizeof(Il2CppObject),
            //    reading elementClass->instance_size from [x1, #imm].
            var end = _functionEnds.TryGetValue(entry, out var knownEnd)
                ? Math.Min(knownEnd, entry + 48 * 4)
                : entry + 36 * 4;
            var sawObjNullBranch = false;
            var sawByteStore = false;
            var sawObjectHeaderAdd = callsUnbox;
            var sawKlassSizeLoadFromX1 = false;
            for (var pc = entry; pc + 4 <= end; pc += 4)
            {
                if (!image.TryReadUInt32(pc, out var word))
                {
                    break;
                }

                // ldr wN, [x1, #imm] (instance_size / native_size from elementClass)
                if ((word & 0xFFC003E0u) == 0xB9400020u)
                {
                    sawKlassSizeLoadFromX1 = true;
                }

                // cbz/cbnz x0 (or moved copy of x0 in first 10 instructions)
                if ((word & 0x7E000000u) == 0x34000000u && pc <= entry + 10 * 4)
                {
                    sawObjNullBranch = true;
                }

                // strb wRt, [xRn, ...] (immediate or register-offset 1-byte store for has_value)
                if ((word & 0xFFC00000u) == 0x39000000u || (word & 0xFFE00C00u) == 0x38200800u)
                {
                    sawByteStore = true;
                }

                // add xRd, xRn, #16 (sizeof(Il2CppObject) == 16 on 64-bit)
                if ((word & 0xFFC00000u) == 0x91000000u && ((word >> 10) & 0xFFFu) == 16u)
                {
                    sawObjectHeaderAdd = true;
                }
            }

            return sawObjNullBranch
                && sawByteStore
                && (sawObjectHeaderAdd || callsMemcpy)
                && (callsTypeCheck || callsThrow || callsMemcpy || callsUnbox
                    || (sawKlassSizeLoadFromX1 && sawObjectHeaderAdd && calleeCount is >= 1 and <= 3));
        }

        /// <summary>
        /// 识别 Unity 2022.3+ / 6000 懒加载与全共享泛型核心运行时助手：
        /// <list type="bullet">
        /// <item>懒 RGCTX 表项读取 <c>il2cpp_rgctx_fetch(rgctx_data, index)</c>（Class / Type / Method 三变体）；</item>
        /// <item>懒虚表槽解析 <c>il2cpp_codegen_get_virtual_invoke_data(slot, obj)</c>；</item>
        /// <item>全共享泛型字段地址/设值 <c>il2cpp_codegen_get_field_data</c>、<c>get_static_field_data</c>、<c>SetFieldValue</c>。</item>
        /// </list>
        /// </summary>
        public void ClassifyLazyRuntimeHelpers(IReadOnlyDictionary<ulong, SiteStatistics> sites)
        {
            var candidates = sites.Keys
                .Concat(sites.Keys.SelectMany(BodyCallTargets))
                .Concat(sites.Keys.SelectMany(BodyExternalTailBranches))
                .Select(CanonicalizeVeneerTarget)
                .Distinct()
                .ToArray();

            var pass1Bound = false;
            foreach (var target in candidates)
            {
                if (!IsBindable(target))
                {
                    continue;
                }

                if (ClassifyLazyRgctxFetch(target) is { } rgctx)
                {
                    Bind(target, rgctx.Identity, rgctx.Rule, rgctx.Detail);
                    pass1Bound = true;
                }
                else if (ClassifyFieldDataPointerHelper(target) is { } fieldData)
                {
                    Bind(target, fieldData.Identity, fieldData.Rule, fieldData.Detail);
                    pass1Bound = true;
                }
                else if (ClassifyVirtualInvokeDataLookup(target) is { } vtableLookup)
                {
                    Bind(target, vtableLookup.Identity, vtableLookup.Rule, vtableLookup.Detail);
                    pass1Bound = true;
                }
            }

            if (pass1Bound)
            {
                Propagate(Known.Keys.ToArray());
                Close(candidates);
            }

            // Pass 2: SetFieldValue / SetStaticFieldValue (which call get_field_data + memcpy + WriteBarrier).
            var pass2Bound = false;
            foreach (var target in candidates)
            {
                if (!IsBindable(target))
                {
                    continue;
                }

                if (ClassifySetFieldValueHelper(target) is { } setField)
                {
                    Bind(target, setField.Identity, setField.Rule, setField.Detail);
                    pass2Bound = true;
                }
            }

            if (pass2Bound)
            {
                Propagate(Known.Keys.ToArray());
            }
        }

        private Classified? ClassifyLazyRgctxFetch(ulong rawEntry)
        {
            var entry = UnwrapUnconditionalTrampolines(CanonicalizeVeneerTarget(rawEntry));
            if (!IsExecutable(entry)
                || boundaries.TryGetMethod(entry, out _)
                || BodyHasIndirectBranch(entry)
                || !BodyReadsEntryArguments(entry, 2)
                || BodyReadsEntryArguments(entry, 3))
            {
                return null;
            }

            var callees = BodyCallTargets(entry).Distinct().ToArray();
            if (callees.Length != 1
                || boundaries.TryGetMethod(callees[0], out _)
                || (Known.TryGetValue(callees[0], out var knownCallee)
                    && knownCallee.Operation is RuntimeOperation.Throw or RuntimeOperation.Terminate
                        or RuntimeOperation.ObjectNew or RuntimeOperation.ArrayNew or RuntimeOperation.Box))
            {
                return null;
            }

            var end = _functionEnds.TryGetValue(entry, out var fnEnd)
                ? Math.Min(fnEnd, entry + 20 * 4)
                : entry + 20 * 4;

            // Track copies/extensions of entry x0 (rgctx_data) and entry x1 (index) up to the fast-path load + cbnz/cbz.
            var argOrigin = new int[32];
            Array.Fill(argOrigin, -1);
            argOrigin[0] = 0;
            argOrigin[1] = 1;

            var sawScaledRgctxLoad = false;
            var fastReg = -1;
            var sawNullCheckOnFast = false;
            for (var pc = entry; pc + 4 <= end; pc += 4)
            {
                if (!image.TryReadUInt32(pc, out var word))
                {
                    return null;
                }

                // mov xd, xm / mov wd, wm
                if ((word & 0x7FE0FFE0u) == 0x2A0003E0u)
                {
                    var rd = (int)(word & 0x1Fu);
                    var rm = (int)((word >> 16) & 0x1Fu);
                    if (rd < 31) argOrigin[rd] = rm < 31 ? argOrigin[rm] : -1;
                    continue;
                }

                // sxtw xd, wn (93407C00) / uxtw
                if ((word & 0xFFFFFC00u) == 0x93407C00u)
                {
                    var rd = (int)(word & 0x1Fu);
                    var rn = (int)((word >> 5) & 0x1Fu);
                    if (rd < 31) argOrigin[rd] = rn < 31 ? argOrigin[rn] : -1;
                    continue;
                }

                // ldr xFast, [xBase, wIdx/xIdx, uxtw/lsl/sxtw #3]
                if (!sawScaledRgctxLoad
                    && (word & 0xFFE00C00u) == 0xF8600800u
                    && ((word >> 12) & 1u) == 1u)
                {
                    var option = (word >> 13) & 7u;
                    var rn = (int)((word >> 5) & 0x1Fu);
                    var rm = (int)((word >> 16) & 0x1Fu);
                    var rt = (int)(word & 0x1Fu);
                    if (option is 0b010u or 0b011u or 0b110u
                        && rn < 31 && rm < 31
                        && argOrigin[rn] == 0
                        && argOrigin[rm] == 1)
                    {
                        sawScaledRgctxLoad = true;
                        fastReg = rt;
                        if (rt < 31) argOrigin[rt] = -1;
                        continue;
                    }
                }

                // cbnz/cbz xFast, label
                if (sawScaledRgctxLoad && !sawNullCheckOnFast && (word & 0xFE000000u) == 0xB4000000u)
                {
                    var rt = (int)(word & 0x1Fu);
                    if (rt == fastReg && fastReg == 0)
                    {
                        sawNullCheckOnFast = true;
                        break;
                    }
                }

                if ((word & 0xFC000000u) == 0x94000000u || word == 0xD65F03C0u)
                {
                    break;
                }
            }

            if (!sawScaledRgctxLoad || !sawNullCheckOnFast)
            {
                return null;
            }

            return new Classified(
                new HelperIdentity(
                    RuntimeOperation.Rgctx,
                    "il2cpp_rgctx_fetch",
                    HelperOperationMap.DefaultEffects(RuntimeOperation.Rgctx),
                    ArgumentCount: 2,
                    ArgumentMap: [0, 1]),
                "helper.lazy-rgctx-fetch",
                $"0x{rawEntry:X}：ldr x0, [x0, x1<<3]; cbnz → ret; 慢路径填充 0x{callees[0]:X} 后返回槽值");
        }

        private Classified? ClassifyFieldDataPointerHelper(ulong rawEntry)
        {
            var entry = UnwrapUnconditionalTrampolines(CanonicalizeVeneerTarget(rawEntry));
            if (!IsExecutable(entry)
                || boundaries.TryGetMethod(entry, out _)
                || BodyHasIndirectBranch(entry)
                || BodyCallTargets(entry).Any())
            {
                return null;
            }

            var fieldParentOff = options.RuntimeLayout?.Structures?.Find("FieldInfo")?.Member("parent")?.Offset ?? 16L;
            var fieldOffsetOff = options.RuntimeLayout?.Structures?.Find("FieldInfo")?.Member("offset")?.Offset ?? 24L;
            var staticFieldsOff = options.RuntimeLayout?.Structures?.Find("Il2CppClass")?.Member("static_fields")?.Offset;

            var hasKnownEnd = _functionEnds.TryGetValue(entry, out var fnEnd);
            var end = hasKnownEnd ? Math.Min(fnEnd, entry + 14 * 4) : entry + 14 * 4;

            // 1) Instance get_field_data(void* obj, FieldInfo* field): reads (x0, x1) only.
            if (BodyReadsEntryArguments(entry, 2) && !BodyReadsEntryArguments(entry, 3))
            {
                var parentReg = -1;
                var offsetReg = -1;
                var sawObjPlusOffset = false;
                var sawReturn = false;
                for (var pc = entry; pc + 4 <= end; pc += 4)
                {
                    if (!image.TryReadUInt32(pc, out var word)) break;
                    if ((word & 0xFFC00000u) == 0xF9400000u
                        && ((word >> 5) & 0x1Fu) == 1u
                        && (long)(((word >> 10) & 0xFFFu) * 8u) == fieldParentOff)
                    {
                        parentReg = (int)(word & 0x1Fu);
                    }
                    else if (((word & 0xFFC00000u) is 0xB9800000u or 0xB9400000u)
                        && ((word >> 5) & 0x1Fu) == 1u
                        && (long)(((word >> 10) & 0xFFFu) * 4u) == fieldOffsetOff)
                    {
                        offsetReg = (int)(word & 0x1Fu);
                    }
                    else if (offsetReg >= 0 && (word & 0xFFE0FC00u) == 0x8B000000u)
                    {
                        var rn = (int)((word >> 5) & 0x1Fu);
                        var rm = (int)((word >> 16) & 0x1Fu);
                        if ((rn == 0 && rm == offsetReg) || (rn == offsetReg && rm == 0))
                        {
                            sawObjPlusOffset = true;
                        }
                    }
                    else if (word == 0xD65F03C0u)
                    {
                        sawReturn = true;
                        break;
                    }
                }

                if (parentReg >= 0 && offsetReg >= 0 && sawObjPlusOffset && sawReturn)
                {
                    return new Classified(
                        new HelperIdentity(
                            RuntimeOperation.FieldData,
                            "il2cpp_codegen_get_field_data",
                            HelperOperationMap.DefaultEffects(RuntimeOperation.FieldData),
                            ArgumentCount: 2,
                            ArgumentMap: [0, 1]),
                        "helper.field-data",
                        $"0x{rawEntry:X}：纯叶子计算 obj + field->offset（含值类型头部修正）");
                }
            }

            // 2) Static get_static_field_data(FieldInfo* field): reads x0 only -> field->parent->static_fields + field->offset.
            if (BodyReadsEntryArguments(entry, 1) && !BodyReadsEntryArguments(entry, 2))
            {
                var parentReg = -1;
                var offsetReg = -1;
                var staticsReg = -1;
                var sawSumToX0 = false;
                for (var pc = entry; pc + 4 <= end; pc += 4)
                {
                    if (!image.TryReadUInt32(pc, out var word)) break;
                    if ((word & 0xFFC00000u) == 0xF9400000u
                        && ((word >> 5) & 0x1Fu) == 0u
                        && (long)(((word >> 10) & 0xFFFu) * 8u) == fieldParentOff)
                    {
                        parentReg = (int)(word & 0x1Fu);
                    }
                    else if (((word & 0xFFC00000u) is 0xB9800000u or 0xB9400000u)
                        && ((word >> 5) & 0x1Fu) == 0u
                        && (long)(((word >> 10) & 0xFFFu) * 4u) == fieldOffsetOff)
                    {
                        offsetReg = (int)(word & 0x1Fu);
                    }
                    else if (parentReg >= 0
                        && (word & 0xFFC00000u) == 0xF9400000u
                        && (int)((word >> 5) & 0x1Fu) == parentReg)
                    {
                        var disp = (long)(((word >> 10) & 0xFFFu) * 8u);
                        if (staticFieldsOff is { } expectedStatics ? disp == expectedStatics : disp is >= 0x80 and <= 0x140)
                        {
                            staticsReg = (int)(word & 0x1Fu);
                        }
                    }
                    else if (staticsReg >= 0 && offsetReg >= 0
                        && (word & 0xFFE0FC1Fu) == 0x8B000000u)
                    {
                        var rn = (int)((word >> 5) & 0x1Fu);
                        var rm = (int)((word >> 16) & 0x1Fu);
                        if ((rn == staticsReg && rm == offsetReg) || (rn == offsetReg && rm == staticsReg))
                        {
                            sawSumToX0 = true;
                        }
                    }
                    else if (word == 0xD65F03C0u)
                    {
                        if (sawSumToX0)
                        {
                            return new Classified(
                                new HelperIdentity(
                                    RuntimeOperation.FieldData,
                                    "il2cpp_codegen_get_static_field_data",
                                    HelperOperationMap.DefaultEffects(RuntimeOperation.FieldData),
                                    ArgumentCount: 1,
                                    ArgumentMap: [0]),
                                "helper.static-field-data",
                                $"0x{rawEntry:X}：纯叶子计算 field->parent->static_fields + field->offset");
                        }

                        break;
                    }
                }
            }

            return null;
        }
    }
}
