using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// IL2CPP 运行时调用的规范化语义名称。
/// </summary>
public enum RuntimeOperation
{
    ClassInit,
    TypeInit,
    ObjectNew,
    ArrayNew,
    Box,
    Unbox,
    IsInst,
    CastClass,
    WriteBarrier,
    Throw,
    Rgctx,
    MetadataInit,
    FieldData,
    Virtual,
    Interface,
    Delegate,

    /// <summary>造一个运行时异常对象（<c>Exception::FromNameMsg</c> 一族）：结果是新对象，类型在 <see cref="HelperIdentity.ManagedType"/>。</summary>
    ExceptionNew,

    /// <summary><c>Class::IsAssignableFrom(klass, oklass)</c>。</summary>
    IsAssignableFrom,

    /// <summary>C++ 异常机制的兜底（<c>__clang_call_terminate</c>：<c>__cxa_begin_catch</c> 后 <c>std::terminate</c>），不返回。</summary>
    Terminate,

    /// <summary><c>il2cpp_codegen_atomic_compare_exchange_pointer(dest, exchange, comparand)</c>。</summary>
    CompareExchange,

    /// <summary><c>Interlocked::ExchangePointer(location, value)</c>。</summary>
    Exchange,

    /// <summary>
    /// <c>il2cpp_codegen_memory_barrier()</c>：<c>volatile.</c> 前缀的字段访问两侧插的全屏障，编译出来就是 <c>dmb ish; ret</c>。
    /// 源码里没有这条语句（它是 <c>volatile</c> 字段修饰符的产物），语句直接删。
    /// </summary>
    MemoryBarrier,

    /// <summary>
    /// libunwind 的 <c>_Unwind_Resume(exc)</c>：C++ cleanup 落地点做完清理后继续向外层展开，不返回。
    /// 源码里对应"finally 结束、异常继续传播"，结构化层把它当 personality 残渣。
    /// </summary>
    UnwindResume,

    /// <summary>
    /// clang 描出的 16×float / 64 字节矩阵乘法叶子：<c>x0</c>/<c>x1</c> 是左右矩阵，
    /// <c>x8</c> 是 sret。不是 il2cpp_codegen helper，是 <c>Matrix4x4.operator *</c> 一类的描出体。
    /// </summary>
    FloatAggregateMultiply,

    /// <summary>
    /// il2cpp 的 <c>NullCheck(p)</c>（<c>if (!p) ThrowNullReferenceException()</c>）被描成了函数：<c>cbz x0, L; ret</c>，
    /// L 抛 NullReferenceException。p 非空时原样返回 p。C# 里成员访问自带空检查，源码里没有这条语句。
    /// </summary>
    NullCheck,

    /// <summary>
    /// il2cpp 的 <c>ArrayElementTypeCheck(array, value)</c>（引用数组写元素前的协变检查：值非空又不是元素类型的实例就抛
    /// ArrayTypeMismatchException）被描成了函数。C# 的 <c>arr[i] = v</c> 自己做这个检查，源码里没有这条语句。
    /// </summary>
    ArrayStoreCheck,

    /// <summary>
    /// clang <c>-moutline</c> 描出的数组带越界检查元素读取 helper：
    /// <c>ldr wT, [x0, #0x18]; cmp w1, wT; b.hs raise_index_out_of_range; add xA, x0, x1, lsl #S; ldr {w0|x0|s0|d0}, [xA, #0x20]; ret</c>。
    /// 对应 C# <c>arr[idx]</c>。
    /// </summary>
    ArrayElementLoad,

    /// <summary>
    /// <c>il2cpp_codegen_get_executing_assembly(const RuntimeMethod* method)</c>（libil2cpp 2020–6000）：
    /// 取 <c>method-&gt;klass-&gt;image-&gt;assembly</c> 并调 <c>Reflection::GetAssemblyObject</c>，对应源码 <c>Assembly.GetExecutingAssembly()</c>。
    /// </summary>
    GetExecutingAssembly,

    /// <summary>
    /// Unity 6000.3–6000.4 <c>il2cpp_codegen_runtime_constrained_call(type, constrainedMethod, boxBuffer, objBuffer, args, retVal)</c>：
    /// 6 参 void 运行时受限调用助手（通用寄存器 x0–x5，绝不读 v0–v7）。
    /// </summary>
    ConstrainedCall,

    /// <summary>
    /// Unity 6000.5–6000.6 <c>il2cpp_codegen_get_runtime_constrained_call_data(type, constrainedMethod, objBuffer, data, boxBuffer)</c>：
    /// 5 参受限调用数据解析助手，返回 <c>Il2CppMethodPointer</c> 并填充 <c>Il2CppConstrainedCallData</c>。
    /// </summary>
    ConstrainedCallData,

    /// <summary>
    /// Unity 6000.5–6000.6 <c>il2cpp_codegen_get_runtime_static_constrained_call_data(type, constrainedMethod, resolvedMethod)</c>：
    /// 3 参静态抽象接口受限调用解析助手，返回 <c>Il2CppMethodPointer</c>。
    /// </summary>
    StaticConstrainedCallData,

    /// <summary>
    /// Unity 6000.5+ <c>il2cpp_codegen_box_unbox[_change_class](from, to, size, fromClass, toClass)</c>：
    /// 5 参值/引用共享泛型搬运与装箱转换助手，绝非 2 参 <see cref="Unbox"/>。
    /// </summary>
    BoxUnbox,

    /// <summary>
    /// Unity 6000.5+ <c>il2cpp_codegen_isinst_runtime[_check][_class|_sealed](fromClass, toClass, objBuffer)</c>：
    /// 3 参运行时类型检查/转换助手，绝非 2 参 <see cref="IsInst"/>。
    /// </summary>
    IsInstRuntime,

    /// <summary>
    /// Unity 6000.5+ <c>il2cpp_codegen_read_memory_barrier()</c>：Acquire 读内存屏障（非 Full 屏障）。
    /// </summary>
    ReadMemoryBarrier,

    /// <summary>
    /// Unity 6000.6 <c>il2cpp_codegen_delegate_invoke_*(methodPtr, method, thisPtr, args, result)</c>：
    /// 5 参外联委托分派助手（与 InvokerMethod 协议同构）。
    /// </summary>
    DelegateInvoke,

    /// <summary>
    /// Unity 6000.5+ <c>il2cpp_codegen_runtime_helpers_initialize_array(array, rvaData)</c>：
    /// 2 参静态只读数组 RVA 初值填充助手。
    /// </summary>
    InitializeArray,

    /// <summary>
    /// <c>il2cpp_codegen_get_generic_virtual_method_internal(vtableMethod, genericMethod)</c> /
    /// <c>il2cpp::metadata::GenericMethod::GetGenericVirtualMethod(methodDefinition, inflatedMethod)</c>：
    /// 2 参纯运行时查询助手，按虚表槽方法和膨胀原型查找具体泛型虚方法 <c>MethodInfo*</c>，不派发也不调用托管代码。
    /// </summary>
    GenericVirtualMethodLookup,

    /// <summary>ThreadPoolMs::DelegateBeginInvoke(delegate, params, callback, state)。</summary>
    DelegateBeginInvoke,

    /// <summary>ThreadPoolMs::DelegateEndInvoke(result, out_args)，写回 ref/out，可能重新抛出异步异常。</summary>
    DelegateEndInvoke,

    /// <summary>
    /// <c>il2cpp_codegen_get_thread_static_data(Il2CppClass* klass)</c> / <c>Thread::GetThreadStaticData(int32_t offset)</c>（libil2cpp 2020–6000）：
    /// 接收 <c>Il2CppClass*</c> 并返回当前线程该类型的 <c>[ThreadStatic]</c> 字段存储块基址。
    /// </summary>
    ThreadStaticData
}

[Flags]
public enum HelperEffect
{
    None = 0,
    ReadsMemory = 1 << 0,
    WritesMemory = 1 << 1,
    Allocates = 1 << 2,
    MayThrow = 1 << 3,
    NoReturn = 1 << 4,
    InitializesRuntime = 1 << 5,
    UsesMetadata = 1 << 6,
    DispatchesCall = 1 << 7,
    InvokesManagedCode = 1 << 8
}

/// <param name="ArgumentMap">
/// 操作的规范实参各来自调用点的第几个实参（<c>Il2CppCodeGenWriteBarrierForType(type, dest, value)</c> 的
/// dest 在 1）。-1 表示不知道：降层时按位置顺延补。空表示恒等。
/// </param>
/// <param name="Message">
/// 造异常 / 抛异常的 helper 里写死的消息串（<c>il2cpp_codegen_raise_overflow_exception</c> 传的常量），
/// 有则 <c>new T("…")</c>。
/// </param>
public sealed record HelperIdentity(
    RuntimeOperation Operation,
    string Name,
    HelperEffect Effects,
    int? ArgumentCount = null,
    TypeConstraint? ReturnType = null,
    TypeKey? ManagedType = null,
    ImmutableArray<int> ArgumentMap = default,
    string? Message = null)
{
    public int AtomicWidth { get; init; }
    public bool MarksReference { get; init; }

    public string DisplayName =>
        string.IsNullOrWhiteSpace(Name) ? Operation.CanonicalName() : Name;

    /// <summary>
    /// 按 <see cref="ArgumentMap"/> 从调用点实参里挑出操作的规范实参：映射到的照映射取，没映射到的按"最大已用下标之后
    /// 顺延"补位，取不到就到此为止。
    /// </summary>
    public ImmutableArray<T> MapArguments<T>(ImmutableArray<T> callSiteArguments)
    {
        if (ArgumentMap.IsDefaultOrEmpty)
        {
            return ArgumentCount is { } count
                ? callSiteArguments.Take(Math.Max(0, count)).ToImmutableArray()
                : callSiteArguments;
        }

        var result = ImmutableArray.CreateBuilder<T>(ArgumentMap.Length);
        var next = ArgumentMap.Where(index => index >= 0).DefaultIfEmpty(-1).Max() + 1;
        foreach (var index in ArgumentMap)
        {
            var source = index;
            if (source < 0)
            {
                source = next++;
            }

            if (source >= callSiteArguments.Length)
            {
                continue;
            }

            result.Add(callSiteArguments[source]);
        }

        return result.ToImmutable();
    }
}

public sealed record HelperAddressBinding(
    ulong Address,
    HelperIdentity Identity,
    EvidenceConfidence Confidence,
    EvidenceSet Evidence)
{
    public bool CanRewrite =>
        Confidence == EvidenceConfidence.Fact
        && Evidence.Confidence == EvidenceConfidence.Fact;
}

/// <summary>
/// 地址可能因版本或注册方式产生冲突；冲突的 Fact 会保守地拒绝改写。
/// Candidate 仅供显示名称使用，绝不从本表取得数据流语义。
/// </summary>
public sealed class HelperAddressBindingTable
{
    private readonly ImmutableDictionary<ulong, ImmutableArray<HelperAddressBinding>> _bindings;
    private readonly Func<ulong, ulong>? _canonicalResolver;
    internal GuardedHelperBindings? Guarded { get; private init; }

    public HelperAddressBindingTable(IEnumerable<HelperAddressBinding>? bindings = null)
        : this(
            (bindings ?? [])
                .GroupBy(binding => binding.Address)
                .ToImmutableDictionary(
                    group => group.Key,
                    group => group
                        .OrderByDescending(binding => binding.Confidence)
                        .ThenBy(binding => binding.Identity.DisplayName, StringComparer.Ordinal)
                        .ToImmutableArray()),
            canonicalResolver: null)
    {
    }

    private HelperAddressBindingTable(
        ImmutableDictionary<ulong, ImmutableArray<HelperAddressBinding>> bindings,
        Func<ulong, ulong>? canonicalResolver)
    {
        _bindings = bindings;
        _canonicalResolver = canonicalResolver;
    }

    public HelperAddressBindingTable WithCanonicalResolver(Func<ulong, ulong> canonicalResolver)
    {
        ArgumentNullException.ThrowIfNull(canonicalResolver);
        return new HelperAddressBindingTable(_bindings, canonicalResolver) { Guarded = Guarded };
    }

    internal HelperAddressBindingTable WithGuards(GuardedHelperBindings? guards) =>
        guards is null ? this : new(_bindings, _canonicalResolver) { Guarded = guards };

    private bool TryLookupBindings(ulong address, out ImmutableArray<HelperAddressBinding> bindings)
    {
        if (_bindings.TryGetValue(address, out bindings))
        {
            return true;
        }

        if (_canonicalResolver is not null)
        {
            var canonical = _canonicalResolver(address);
            if (canonical != 0 && canonical != address && _bindings.TryGetValue(canonical, out bindings))
            {
                return true;
            }
        }

        bindings = default;
        return false;
    }

    public IReadOnlyList<HelperAddressBinding> GetBindings(ulong address) =>
        TryLookupBindings(address, out var bindings) ? bindings : [];

    public IEnumerable<ulong> Addresses => _bindings.Keys;

    public bool TryGetDisplayName(ulong address, out string name) =>
        TryGetDisplayName(address, out name, out _);

    public bool TryGetDisplayName(
        ulong address,
        out string name,
        out EvidenceSet evidence)
    {
        name = string.Empty;
        evidence = EvidenceSet.Empty;
        if (!TryLookupBindings(address, out var bindings))
        {
            return false;
        }

        var names = bindings
            .Where(binding => binding.Confidence != EvidenceConfidence.Unknown)
            .Select(binding => binding.Identity.DisplayName)
            .Distinct(StringComparer.Ordinal)
            .ToArray();
        if (names.Length != 1)
        {
            return false;
        }

        var resolvedName = names[0];
        name = resolvedName;
        evidence = bindings
            .Where(binding =>
                binding.Confidence != EvidenceConfidence.Unknown
                && string.Equals(
                    binding.Identity.DisplayName,
                    resolvedName,
                    StringComparison.Ordinal))
            .Aggregate(
                EvidenceSet.Empty,
                (current, binding) => current.Union(binding.Evidence));
        return true;
    }

    public bool TryGetFact(
        ulong address,
        out HelperIdentity identity,
        out EvidenceSet evidence)
    {
        identity = default!;
        evidence = EvidenceSet.Empty;
        if (!TryLookupBindings(address, out var bindings))
        {
            return false;
        }

        var facts = bindings
            .Where(binding => binding.CanRewrite)
            .ToArray();
        var identities = facts
            .Select(binding => binding.Identity)
            .Distinct()
            .ToArray();
        if (identities.Length != 1)
        {
            return false;
        }

        identity = identities[0];
        evidence = facts.Aggregate(
            EvidenceSet.Empty,
            (current, binding) => current.Union(binding.Evidence));
        return true;
    }
}

public static class RuntimeOperationNames
{
    public static string CanonicalName(this RuntimeOperation operation) => operation switch
    {
        RuntimeOperation.ClassInit => "class_init",
        RuntimeOperation.TypeInit => "type_init",
        RuntimeOperation.ObjectNew => "object_new",
        RuntimeOperation.ArrayNew => "array_new",
        RuntimeOperation.Box => "box",
        RuntimeOperation.Unbox => "unbox",
        RuntimeOperation.IsInst => "isinst",
        RuntimeOperation.CastClass => "castclass",
        RuntimeOperation.WriteBarrier => "write_barrier",
        RuntimeOperation.Throw => "throw",
        RuntimeOperation.Rgctx => "rgctx",
        RuntimeOperation.MetadataInit => "metadata_init",
        RuntimeOperation.FieldData => "field_data",
        RuntimeOperation.Virtual => "virtual",
        RuntimeOperation.Interface => "interface",
        RuntimeOperation.Delegate => "delegate",
        RuntimeOperation.ExceptionNew => "exception_new",
        RuntimeOperation.IsAssignableFrom => "is_assignable_from",
        RuntimeOperation.Terminate => "terminate",
        RuntimeOperation.CompareExchange => "compare_exchange",
        RuntimeOperation.Exchange => "exchange",
        RuntimeOperation.MemoryBarrier => "memory_barrier",
        RuntimeOperation.UnwindResume => "unwind_resume",
        RuntimeOperation.FloatAggregateMultiply => "float_aggregate_multiply",
        RuntimeOperation.NullCheck => "null_check",
        RuntimeOperation.ArrayStoreCheck => "array_store_check",
        RuntimeOperation.ArrayElementLoad => "array_element_load",
        RuntimeOperation.GetExecutingAssembly => "get_executing_assembly",
        RuntimeOperation.ConstrainedCall => "constrained_call",
        RuntimeOperation.ConstrainedCallData => "constrained_call_data",
        RuntimeOperation.StaticConstrainedCallData => "static_constrained_call_data",
        RuntimeOperation.BoxUnbox => "box_unbox",
        RuntimeOperation.IsInstRuntime => "isinst_runtime",
        RuntimeOperation.ReadMemoryBarrier => "read_memory_barrier",
        RuntimeOperation.DelegateInvoke => "delegate_invoke",
        RuntimeOperation.InitializeArray => "initialize_array",
        RuntimeOperation.GenericVirtualMethodLookup => "generic_virtual_method_lookup",
        RuntimeOperation.DelegateBeginInvoke => "delegate_begin_invoke",
        RuntimeOperation.DelegateEndInvoke => "delegate_end_invoke",
        RuntimeOperation.ThreadStaticData => "thread_static_data",
        _ => throw new ArgumentOutOfRangeException(nameof(operation), operation, null)
    };

    public static string IntrinsicName(this RuntimeOperation operation) =>
        $"il2cpp.{operation.CanonicalName()}";

    public static bool TryParseIntrinsic(string name, out RuntimeOperation operation)
    {
        const string prefix = "il2cpp.";
        operation = default;
        if (!name.StartsWith(prefix, StringComparison.Ordinal))
        {
            return false;
        }

        var canonical = name[prefix.Length..];
        foreach (var candidate in Enum.GetValues<RuntimeOperation>())
        {
            if (string.Equals(candidate.CanonicalName(), canonical, StringComparison.Ordinal))
            {
                operation = candidate;
                return true;
            }
        }

        return false;
    }
}
