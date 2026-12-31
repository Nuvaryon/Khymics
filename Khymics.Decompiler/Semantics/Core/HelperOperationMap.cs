using Khymics.Decompiler.Profiles;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 把 codegen helper / C API 名字折成 <see cref="RuntimeOperation"/>。
/// 源码里 <c>il2cpp_codegen_object_new</c> 调 <c>Object::New</c>，C API
/// <c>il2cpp_object_new</c> 也是；<c>SZArrayNew</c> 调 <c>Array::NewSpecific</c>，
/// 导出符号是 <c>il2cpp_array_new_specific</c>。名字对上才授权，不靠运行时探针。
/// </summary>
public static class HelperOperationMap
{
    public static RuntimeOperation? FromName(string? name)
    {
        if (string.IsNullOrWhiteSpace(name))
        {
            return null;
        }

        // Itanium 改名的 C++ 符号（`_ZNSt20bad_array_new_lengthD0Ev` 一类 libc++ 导出）不是 il2cpp 的 C API / codegen
        // helper；名字里恰好带 "array_new" 这种子串也不能按子串授权。
        if (name.StartsWith("_Z", StringComparison.Ordinal))
        {
            return null;
        }

        var n = name.ToLowerInvariant();

        // 精确/高优先级跨版本助手分类（优先于宽泛后缀/子串规则，杜绝 Unity 6000.3–6000.6 新助手被错误归类）：
        if (n is "il2cpp_codegen_runtime_constrained_call"
            || n.EndsWith("_runtime_constrained_call", StringComparison.Ordinal))
        {
            return RuntimeOperation.ConstrainedCall;
        }

        if (n is "il2cpp_codegen_get_runtime_constrained_call_data"
            || n.EndsWith("_get_runtime_constrained_call_data", StringComparison.Ordinal))
        {
            return RuntimeOperation.ConstrainedCallData;
        }

        if (n is "il2cpp_codegen_get_runtime_static_constrained_call_data"
            || n.EndsWith("_get_runtime_static_constrained_call_data", StringComparison.Ordinal))
        {
            return RuntimeOperation.StaticConstrainedCallData;
        }

        if (n.Contains("box_unbox", StringComparison.Ordinal))
        {
            return RuntimeOperation.BoxUnbox;
        }

        if (n.Contains("is_fake_boxed_object", StringComparison.Ordinal)
            || n.Contains("box_constrained_this", StringComparison.Ordinal)
            || n.Contains("check_ldftn_constrained", StringComparison.Ordinal)
            || n.Contains("object_get_class_constrained", StringComparison.Ordinal))
        {
            return null;
        }

        if (n.Contains("isinst_runtime", StringComparison.Ordinal))
        {
            return RuntimeOperation.IsInstRuntime;
        }

        if (n.Contains("read_memory_barrier", StringComparison.Ordinal))
        {
            return RuntimeOperation.ReadMemoryBarrier;
        }

        if (n == "il2cpp_codegen_delegate_begin_invoke")
        {
            return RuntimeOperation.DelegateBeginInvoke;
        }

        if (n == "il2cpp_codegen_delegate_end_invoke")
        {
            return RuntimeOperation.DelegateEndInvoke;
        }

        if (n.Contains("delegate_invoke_", StringComparison.Ordinal))
        {
            return RuntimeOperation.DelegateInvoke;
        }

        if (n.Contains("runtime_helpers_initialize_array", StringComparison.Ordinal))
        {
            return RuntimeOperation.InitializeArray;
        }

        if (n.Contains("is_assignable_from", StringComparison.Ordinal)
            || n.Contains("isassignablefrom", StringComparison.Ordinal))
        {
            return RuntimeOperation.IsAssignableFrom;
        }

        // `il2cpp_exception_from_name_msg` / `il2cpp_get_exception_argument_null` /
        // `il2cpp_codegen_get_argument_null_exception`：造异常对象，不抛。
        if (n.Contains("exception_from_name", StringComparison.Ordinal)
            || (n.Contains("get_", StringComparison.Ordinal) && n.EndsWith("exception", StringComparison.Ordinal))
            || (n.Contains("get_exception_", StringComparison.Ordinal)))
        {
            return RuntimeOperation.ExceptionNew;
        }

        if (n.Contains("compare_exchange", StringComparison.Ordinal))
        {
            return RuntimeOperation.CompareExchange;
        }

        if (n.Contains("exchange_pointer", StringComparison.Ordinal)
            || n.Contains("atomic_exchange", StringComparison.Ordinal))
        {
            return RuntimeOperation.Exchange;
        }

        if (n is "szarraynew" or "genarraynew"
            || n.Contains("array_new", StringComparison.Ordinal)
            || n.Contains("arraynew", StringComparison.Ordinal))
        {
            return RuntimeOperation.ArrayNew;
        }

        if (n.Contains("object_new", StringComparison.Ordinal)
            || n.Contains("objectnew", StringComparison.Ordinal))
        {
            return RuntimeOperation.ObjectNew;
        }

        if (n.Contains("runtime_class_init", StringComparison.Ordinal)
            || n.Contains("class_init", StringComparison.Ordinal)
            || n.Contains("classinit", StringComparison.Ordinal))
        {
            return RuntimeOperation.ClassInit;
        }

        if (n.Contains("unbox", StringComparison.Ordinal))
        {
            return RuntimeOperation.Unbox;
        }

        if (n is "box"
            || n.EndsWith("_box", StringComparison.Ordinal)
            || n.Contains("value_box", StringComparison.Ordinal)
            || n.Contains("object_box", StringComparison.Ordinal)
            || n.Contains("codegen_box", StringComparison.Ordinal))
        {
            return RuntimeOperation.Box;
        }

        if (n.Contains("isinst", StringComparison.Ordinal))
        {
            return RuntimeOperation.IsInst;
        }

        if (n.Contains("castclass", StringComparison.Ordinal))
        {
            return RuntimeOperation.CastClass;
        }

        // `il2cpp_gc_has_strict_wbarriers` / `il2cpp_gc_set_external_wbarrier_tracker` 只是查询 / 配置，不是屏障本身。
        if (n.Contains("write_barrier", StringComparison.Ordinal)
            || n.Contains("wbarrier_set", StringComparison.Ordinal)
            || n.Contains("writebarrier", StringComparison.Ordinal))
        {
            return RuntimeOperation.WriteBarrier;
        }

        if (n.Contains("memory_barrier", StringComparison.Ordinal)
            || n.Contains("memorybarrier", StringComparison.Ordinal))
        {
            return RuntimeOperation.MemoryBarrier;
        }

        if (n.Contains("raise_exception", StringComparison.Ordinal)
            || (n.Contains("raise_", StringComparison.Ordinal) && n.EndsWith("_exception", StringComparison.Ordinal))
            || n.EndsWith("throw", StringComparison.Ordinal))
        {
            return RuntimeOperation.Throw;
        }

        if (n.Contains("runtime_metadata", StringComparison.Ordinal)
            || n.Contains("metadata_init", StringComparison.Ordinal))
        {
            return RuntimeOperation.MetadataInit;
        }

        if (n.Contains("type_init", StringComparison.Ordinal)
            || n.Contains("typeinit", StringComparison.Ordinal))
        {
            return RuntimeOperation.TypeInit;
        }

        if (n.Contains("field_data", StringComparison.Ordinal))
        {
            return RuntimeOperation.FieldData;
        }

        if (n.Contains("rgctx", StringComparison.Ordinal))
        {
            return RuntimeOperation.Rgctx;
        }

        if (n.Contains("get_generic_virtual_method", StringComparison.Ordinal)
            || n.Contains("getgenericvirtualmethod", StringComparison.Ordinal))
        {
            return RuntimeOperation.GenericVirtualMethodLookup;
        }

        if (n.Contains("getvirtualmethod", StringComparison.Ordinal)
            || n.Contains("virtual_method", StringComparison.Ordinal))
        {
            return RuntimeOperation.Virtual;
        }

        if (n.Contains("getinterfacemethod", StringComparison.Ordinal)
            || n.Contains("interface_method", StringComparison.Ordinal))
        {
            return RuntimeOperation.Interface;
        }

        if (n.Contains("get_executing_assembly", StringComparison.Ordinal))
        {
            return RuntimeOperation.GetExecutingAssembly;
        }

        if (n.Contains("get_thread_static_data", StringComparison.Ordinal)
            || n.Contains("getthreadstaticdata", StringComparison.Ordinal))
        {
            return RuntimeOperation.ThreadStaticData;
        }

        if (n.Contains("delegate", StringComparison.Ordinal)
            && !n.Contains("set_closed_delegate", StringComparison.Ordinal))
        {
            return RuntimeOperation.Delegate;
        }

        return null;
    }

    public static HashSet<RuntimeOperation> AuthorizedOperations(
        IEnumerable<CodegenHelperProfile>? helpers)
    {
        var authorized = new HashSet<RuntimeOperation>();
        foreach (var helper in helpers ?? [])
        {
            if (FromName(helper.Name) is { } operation)
            {
                authorized.Add(operation);
            }
        }

        return authorized;
    }

    public static HelperEffect DefaultEffects(RuntimeOperation operation) =>
        operation switch
        {
            RuntimeOperation.ObjectNew or RuntimeOperation.ArrayNew or RuntimeOperation.Box =>
                HelperEffect.Allocates | HelperEffect.WritesMemory | HelperEffect.MayThrow,
            RuntimeOperation.ClassInit or RuntimeOperation.TypeInit
                or RuntimeOperation.MetadataInit =>
                HelperEffect.InitializesRuntime | HelperEffect.WritesMemory,
            RuntimeOperation.Unbox => HelperEffect.ReadsMemory | HelperEffect.MayThrow,
            RuntimeOperation.WriteBarrier => HelperEffect.WritesMemory,
            RuntimeOperation.MemoryBarrier => HelperEffect.ReadsMemory | HelperEffect.WritesMemory,
            RuntimeOperation.Throw => HelperEffect.MayThrow | HelperEffect.NoReturn,
            RuntimeOperation.IsInst => HelperEffect.ReadsMemory,
            RuntimeOperation.CastClass => HelperEffect.ReadsMemory | HelperEffect.MayThrow,
            RuntimeOperation.Virtual or RuntimeOperation.Interface
                or RuntimeOperation.Delegate =>
                HelperEffect.DispatchesCall | HelperEffect.InvokesManagedCode,
            RuntimeOperation.Rgctx or RuntimeOperation.FieldData =>
                HelperEffect.UsesMetadata | HelperEffect.ReadsMemory,
            RuntimeOperation.ExceptionNew => HelperEffect.Allocates | HelperEffect.WritesMemory,
            RuntimeOperation.IsAssignableFrom => HelperEffect.ReadsMemory,
            RuntimeOperation.Terminate or RuntimeOperation.UnwindResume => HelperEffect.NoReturn,
            RuntimeOperation.CompareExchange or RuntimeOperation.Exchange => HelperEffect.ReadsMemory | HelperEffect.WritesMemory,
            RuntimeOperation.FloatAggregateMultiply =>
                HelperEffect.ReadsMemory | HelperEffect.WritesMemory,
            RuntimeOperation.NullCheck => HelperEffect.MayThrow,
            RuntimeOperation.ArrayStoreCheck => HelperEffect.ReadsMemory | HelperEffect.MayThrow,
            RuntimeOperation.ArrayElementLoad => HelperEffect.ReadsMemory | HelperEffect.MayThrow,
            RuntimeOperation.GetExecutingAssembly => HelperEffect.UsesMetadata | HelperEffect.ReadsMemory,
            RuntimeOperation.ConstrainedCall =>
                HelperEffect.DispatchesCall | HelperEffect.InvokesManagedCode | HelperEffect.ReadsMemory | HelperEffect.WritesMemory | HelperEffect.Allocates | HelperEffect.MayThrow,
            RuntimeOperation.ConstrainedCallData =>
                HelperEffect.ReadsMemory | HelperEffect.WritesMemory | HelperEffect.Allocates | HelperEffect.MayThrow,
            RuntimeOperation.StaticConstrainedCallData =>
                HelperEffect.ReadsMemory | HelperEffect.WritesMemory | HelperEffect.MayThrow,
            RuntimeOperation.BoxUnbox =>
                HelperEffect.ReadsMemory | HelperEffect.WritesMemory | HelperEffect.Allocates | HelperEffect.MayThrow,
            RuntimeOperation.IsInstRuntime => HelperEffect.ReadsMemory,
            RuntimeOperation.ReadMemoryBarrier => HelperEffect.ReadsMemory,
            RuntimeOperation.DelegateInvoke =>
                HelperEffect.DispatchesCall | HelperEffect.InvokesManagedCode | HelperEffect.ReadsMemory | HelperEffect.WritesMemory | HelperEffect.MayThrow,
            RuntimeOperation.DelegateBeginInvoke =>
                HelperEffect.DispatchesCall | HelperEffect.InvokesManagedCode | HelperEffect.ReadsMemory | HelperEffect.WritesMemory | HelperEffect.Allocates | HelperEffect.MayThrow,
            RuntimeOperation.DelegateEndInvoke =>
                HelperEffect.ReadsMemory | HelperEffect.WritesMemory | HelperEffect.MayThrow,
            RuntimeOperation.InitializeArray => HelperEffect.ReadsMemory | HelperEffect.WritesMemory | HelperEffect.MayThrow,
            RuntimeOperation.GenericVirtualMethodLookup => HelperEffect.UsesMetadata | HelperEffect.ReadsMemory,
            RuntimeOperation.ThreadStaticData => HelperEffect.UsesMetadata | HelperEffect.ReadsMemory,
            _ => HelperEffect.None
        };
}
