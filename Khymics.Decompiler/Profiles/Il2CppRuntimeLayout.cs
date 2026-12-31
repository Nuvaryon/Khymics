using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Profiles;

/// <summary>
/// 语义恢复要用到的 libil2cpp 运行时结构偏移。值来自画像的 <c>compiled_layouts</c>
/// ——即对该 Unity 版本的头文件真编一遍 <c>offsetof</c> 量出来的，不是猜的常量，
/// 所以换版本、换目标平台都会跟着变。量不到就是 <c>null</c>，对应的恢复直接不做，
/// 绝不退化成写死的数字。
/// </summary>
public sealed record Il2CppRuntimeLayout(
    long StaticFields,
    InterfaceDispatchLayout? InterfaceDispatch,
    long? MethodInfoKlass = null,
    long? ClassRgctxData = null,
    long PointerSize = 8,
    DelegateInvokeLayout? DelegateInvoke = null,
    long? ObjectHeaderSize = null,
    long? CastClass = null,
    long? MethodInfoRgctxData = null,
    long? TypeHierarchy = null,
    long? TypeHierarchyDepth = null,
    MethodInfoInvokeLayout? MethodInfoInvoke = null,
    long? StackSlotSize = null,
    long? InstanceSize = null,
    long? ByvalArg = null,
    long? TypeValuetype = null,
    long? ClassFields = null,
    long? FieldInfoSize = null,
    long? FieldInfoOffset = null,
    long? ClassName = null,
    long? ClassNamespace = null,
    long? ClassElementClass = null,
    long? DefaultsStringClass = null,
    IReadOnlyDictionary<long, TypeKey>? DefaultsClasses = null,
    long? DefaultsCorlib = null,
    long? DefaultsSize = null,
    long? ClassParent = null,
    long? ClassCctorFinished = null,
    long? ClassElementSize = null,
    IReadOnlyDictionary<long, TypeKey>? DefaultsInitClasses = null,
    long? FieldInfoParent = null)
{
    /// <summary>
    /// <c>Il2CppClass.static_fields</c>：静态字段存储的基址。运行时取静态字段就是
    /// <c>(char*)field-&gt;parent-&gt;static_fields + field-&gt;offset</c>
    /// （il2cpp 源码 <c>vm/Field.cpp</c>），codegen 发出的访存也是这个形状。
    ///
    /// <see cref="InterfaceDispatch"/> 是接口/虚方法内联派发要用到的那一组偏移
    /// （<c>Il2CppClass.interface_offsets_count/interfaceOffsets/vtable</c> 与
    /// <c>Il2CppRuntimeInterfaceOffsetPair</c> 的元素宽度）。缺任何一个，折叠快路径就没有
    /// 可证事实，整体置 <c>null</c>、该折叠不做。
    ///
    /// <see cref="MethodInfoKlass"/> / <see cref="ClassRgctxData"/> /
    /// <see cref="MethodInfoRgctxData"/> 是共享泛型把 <c>MethodInfo*</c> 走到膨胀类
    /// <c>static_fields</c> 时要用的偏移（<c>MethodInfo.klass</c>、
    /// <c>Il2CppClass.rgctx_data</c>、<c>MethodInfo.rgctx_data</c>）。量不到就不跟
    /// 那条链，不影响 TypeInfo 槽那条已经能认的静态字段。泛型方法的 T 在 method_inst
    /// 里时，codegen 走的是 <c>method-&gt;rgctx_data[i]</c> 而不是
    /// <c>klass-&gt;rgctx_data</c>（libil2cpp <c>il2cpp_rgctx_data</c>）。
    ///
    /// <see cref="DelegateInvoke"/> 是委托 <c>Invoke</c> 内联调用要用的
    /// <c>Il2CppDelegate.invoke_impl / method</c>。2021+ 还有
    /// <c>invoke_impl_this</c>；2020.3 没有这个字段，折叠改认 <c>method_ptr</c>。
    /// 缺 <c>invoke_impl</c> 或 <c>method</c> 时委托折叠就不做。
    ///
    /// <see cref="StackSlotSize"/> / <see cref="ByvalArg"/> /
    /// <see cref="TypeValuetype"/> 是完整泛型共享给开放 T 开栈时读的
    /// <c>il2cpp_codegen_sizeof</c> 与 <c>klass-&gt;byval_arg.valuetype</c>。
    /// 2020/2021 没有 <c>stack_slot_size</c>，量不到就不走那条，不能把
    /// 2022 的 252 当成 <c>actual_size</c>。
    ///
    /// <see cref="ClassName"/> / <see cref="ClassNamespace"/> 是
    /// <c>Il2CppClass.name</c> / <c>namespaze</c>。TypeInfo 上这两读是
    /// <c>typeof(T).Name</c> / <c>.Namespace</c>，不能收成数组下标。
    ///
    /// <see cref="ClassElementClass"/> 是 <c>Il2CppClass.element_class</c>。
    /// 内联 <c>UnBox(obj, expected)</c> 的类型守卫是
    /// <c>obj-&gt;klass-&gt;element_class == expected-&gt;element_class</c>
    /// （libil2cpp 2020–6000 的 <c>il2cpp-codegen.h</c> 没变过）。量不到就不折。
    ///
    /// <see cref="ClassElementSize"/> 是 <c>Il2CppClass.element_size</c>。完整泛型共享里 T 的数组元素宽到运行时才知道，
    /// 下标寻址是 <c>arr + kIl2CppSizeOfArray + i * arr-&gt;klass-&gt;element_size</c>（<c>il2cpp_array_calc_byte_offset</c>）。
    /// </summary>
    /// <summary>
    /// 运行时结构的完整成员表（<see cref="RuntimeStructureModel"/>）：上面那些具名位移是历史上「哪条规则用到哪个就加哪个」留下的子集，
    /// 新的分析一律按「结构 + 位移 + 宽度」查这张表。
    /// </summary>
    public RuntimeStructureModel? Structures { get; init; }

    internal string? AsyncDelegateProfile { get; init; }

    // 只有两个外联声明与线程池的实参协议都匹配时，才能依据调用方识别无符号的转发入口。
    internal static string? AsyncDelegateProfileOf(SourceProfileBundle profile)
    {
        bool Matches(string name, string signature) => profile.Helper?.Helpers?.Any(helper =>
            helper.Name == name && !helper.IsInline && !helper.IsNoReturn
            && helper.ImplementationPaths is { Count: > 0 }
            && string.Concat(helper.Declaration.Where(c => !char.IsWhiteSpace(c))) == signature) == true;
        return Matches("il2cpp_codegen_delegate_begin_invoke",
            "Il2CppAsyncResult*il2cpp_codegen_delegate_begin_invoke(RuntimeDelegate*delegate,void**params,RuntimeDelegate*asyncCallback,RuntimeObject*state);")
            && Matches("il2cpp_codegen_delegate_end_invoke",
                "RuntimeObject*il2cpp_codegen_delegate_end_invoke(Il2CppAsyncResult*asyncResult,void**out_args);")
            ? profile.ContentHash : null;
    }

    public static Il2CppRuntimeLayout? FromProfile(SourceProfileBundle? profile) =>
        FromProfile(
            profile,
            profile?.DataModel == TargetDataModel.ILP32 ? 4L : 8L,
            abi: null);

    public static Il2CppRuntimeLayout? FromProfile(
        SourceProfileBundle? profile,
        long pointerSize,
        TargetAbi? abi = null)
    {
        if (profile is null)
        {
            return null;
        }

        var targetModel = abi?.DataModel
            ?? (pointerSize == 4 ? TargetDataModel.ILP32 : profile.DataModel ?? TargetDataModel.LP64);
        var profileModel = profile.DataModel ?? TargetDataModel.LP64;
        if ((profile.Layout?.Structs.Count ?? 0) > 0 || (profile.Registration?.Structs.Count ?? 0) > 0)
        {
            if (abi is not null)
            {
                var spec = abi.ToSpec();
                if (!PortableRegistrationLayout.MatchesAbi(profile, spec))
                {
                    profile = PortableRegistrationLayout.Attach(profile, spec);
                }
            }
            else if (profileModel != targetModel)
            {
                profile = PortableRegistrationLayout.Attach(
                    profile,
                    TargetAbiSpec.ForPointerSize(checked((int)pointerSize)));
            }
        }

        var klass = CompiledLayoutLookup.Find(profile.CompiledLayouts, "Il2CppClass");
        if (!CompiledLayoutLookup.TryOffset(klass, "static_fields", out var staticFields)
            || staticFields > long.MaxValue)
        {
            return null;
        }

        long? methodInfoKlass = null;
        long? methodInfoRgctx = null;
        var methodInfo = CompiledLayoutLookup.Find(profile.CompiledLayouts, "MethodInfo");
        if (CompiledLayoutLookup.TryOffset(methodInfo, "klass", out var klassOffset)
            && klassOffset <= long.MaxValue)
        {
            methodInfoKlass = checked((long)klassOffset);
        }

        if (CompiledLayoutLookup.TryOffset(methodInfo, "rgctx_data", out var methodRgctxOffset)
            && methodRgctxOffset <= long.MaxValue)
        {
            methodInfoRgctx = checked((long)methodRgctxOffset);
        }

        long? classRgctx = null;
        if (CompiledLayoutLookup.TryOffset(klass, "rgctx_data", out var rgctxOffset)
            && rgctxOffset <= long.MaxValue)
        {
            classRgctx = checked((long)rgctxOffset);
        }

        long? objectHeader = null;
        var il2CppObject = CompiledLayoutLookup.Find(profile.CompiledLayouts, "Il2CppObject");
        if (il2CppObject is { Size: > 0 and <= long.MaxValue })
        {
            objectHeader = checked((long)il2CppObject.Size);
        }

        long? castClass = null;
        if (CompiledLayoutLookup.TryOffset(klass, "cast_class", out var castOffset)
            && castOffset <= long.MaxValue)
        {
            castClass = checked((long)castOffset);
        }

        long? typeHierarchy = null;
        if (CompiledLayoutLookup.TryOffset(klass, "typeHierarchy", out var hierarchyOffset)
            && hierarchyOffset <= long.MaxValue)
        {
            typeHierarchy = checked((long)hierarchyOffset);
        }

        long? typeHierarchyDepth = null;
        if (CompiledLayoutLookup.TryOffset(klass, "typeHierarchyDepth", out var depthOffset)
            && depthOffset <= long.MaxValue)
        {
            typeHierarchyDepth = checked((long)depthOffset);
        }

        long? stackSlotSize = null;
        if (CompiledLayoutLookup.TryOffset(klass, "stack_slot_size", out var slotSize)
            && slotSize <= long.MaxValue)
        {
            stackSlotSize = checked((long)slotSize);
        }

        long? instanceSize = null;
        if (CompiledLayoutLookup.TryOffset(klass, "instance_size", out var instSize)
            && instSize <= long.MaxValue)
        {
            instanceSize = checked((long)instSize);
        }

        long? byvalArg = null;
        if (CompiledLayoutLookup.TryOffset(klass, "byval_arg", out var byval)
            && byval <= long.MaxValue)
        {
            byvalArg = checked((long)byval);
        }

        long? typeValuetype = TypeValuetypeOffset(profile, pointerSize);

        long? classFields = null;
        if (CompiledLayoutLookup.TryOffset(klass, "fields", out var fieldsOffset)
            && fieldsOffset <= long.MaxValue)
        {
            classFields = checked((long)fieldsOffset);
        }

        long? fieldInfoSize = null;
        long? fieldInfoOffset = null;
        long? fieldInfoParent = null;
        var fieldInfo = CompiledLayoutLookup.Find(profile.CompiledLayouts, "FieldInfo");
        if (fieldInfo is { Size: > 0 and <= long.MaxValue })
        {
            fieldInfoSize = checked((long)fieldInfo.Size);
        }

        if (CompiledLayoutLookup.TryOffset(fieldInfo, "offset", out var fieldOffset)
            && fieldOffset <= long.MaxValue)
        {
            fieldInfoOffset = checked((long)fieldOffset);
        }

        if (CompiledLayoutLookup.TryOffset(fieldInfo, "parent", out var parentFieldOffset)
            && parentFieldOffset <= long.MaxValue)
        {
            fieldInfoParent = checked((long)parentFieldOffset);
        }

        long? className = null;
        if (CompiledLayoutLookup.TryOffset(klass, "name", out var nameOffset)
            && nameOffset <= long.MaxValue)
        {
            className = checked((long)nameOffset);
        }

        long? classNamespace = null;
        if (CompiledLayoutLookup.TryOffset(klass, "namespaze", out var namespaceOffset)
            && namespaceOffset <= long.MaxValue)
        {
            classNamespace = checked((long)namespaceOffset);
        }

        long? classElementClass = null;
        if (CompiledLayoutLookup.TryOffset(klass, "element_class", out var elementClassOffset)
            && elementClassOffset <= long.MaxValue)
        {
            classElementClass = checked((long)elementClassOffset);
        }

        // Il2CppDefaults.string_class：2020.3 实测 136，2021–6000 实测 144。
        // 和 Il2CppClass.properties 在 6000 上撞号，所以只能从这份布局读，不能写死。
        long? defaultsStringClass = null;
        var defaults = CompiledLayoutLookup.Find(profile.CompiledLayouts, "Il2CppDefaults");
        if (CompiledLayoutLookup.TryOffset(defaults, "string_class", out var stringClassOffset)
            && stringClassOffset <= long.MaxValue)
        {
            defaultsStringClass = checked((long)stringClassOffset);
        }

        // Il2CppDefaults.corlib 与整张表的大小：il2cpp_get_corlib() 返回的就是 corlib 这一格，
        // 由它反推 il2cpp_defaults 的地址（2020–6000 的 Image::GetCorlib 都是 return il2cpp_defaults.corlib）。
        long? defaultsCorlib = null;
        if (CompiledLayoutLookup.TryOffset(defaults, "corlib", out var corlibOffset)
            && corlibOffset <= long.MaxValue)
        {
            defaultsCorlib = checked((long)corlibOffset);
        }

        long? defaultsSize = defaults is { Size: > 0 and <= long.MaxValue }
            ? checked((long)defaults.Size)
            : null;
        long? classParent = null;
        if (CompiledLayoutLookup.TryOffset(klass, "parent", out var parentOffset)
            && parentOffset <= long.MaxValue)
        {
            classParent = checked((long)parentOffset);
        }

        long? classElementSize = null;
        if (CompiledLayoutLookup.TryOffset(klass, "element_size", out var elementSizeOffset)
            && elementSizeOffset <= long.MaxValue)
        {
            classElementSize = checked((long)elementSizeOffset);
        }

        // 类初始化守卫读的那一格（codegen 里只有这一处读它）：2021–6000 是
        // `if (!klass->cctor_finished_or_no_cctor) il2cpp_codegen_runtime_class_init(klass)`；
        // 2020 是 `if (klass->has_cctor && !klass->cctor_finished) …`。
        long? classCctorFinished = null;
        if ((CompiledLayoutLookup.TryOffset(klass, "cctor_finished_or_no_cctor", out var cctorFinished)
                || CompiledLayoutLookup.TryOffset(klass, "cctor_finished", out cctorFinished))
            && cctorFinished <= long.MaxValue)
        {
            classCctorFinished = checked((long)cctorFinished);
        }

        return new Il2CppRuntimeLayout(
            checked((long)staticFields),
            InterfaceDispatchLayout.FromProfile(profile, klass, pointerSize),
            methodInfoKlass,
            classRgctx,
            PointerSize: pointerSize,
            DelegateInvoke: DelegateInvokeLayout.FromProfile(profile),
            ObjectHeaderSize: objectHeader,
            CastClass: castClass,
            MethodInfoRgctxData: methodInfoRgctx,
            TypeHierarchy: typeHierarchy,
            TypeHierarchyDepth: typeHierarchyDepth,
            MethodInfoInvoke: MethodInfoInvokeLayout.FromCompiled(methodInfo, profile),
            StackSlotSize: stackSlotSize,
            InstanceSize: instanceSize,
            ByvalArg: byvalArg,
            TypeValuetype: typeValuetype,
            ClassFields: classFields,
            FieldInfoSize: fieldInfoSize,
            FieldInfoOffset: fieldInfoOffset,
            ClassName: className,
            ClassNamespace: classNamespace,
            ClassElementClass: classElementClass,
            DefaultsStringClass: defaultsStringClass,
            DefaultsClasses: DefaultsClassSlots(defaults, DefaultsClassTypes),
            DefaultsInitClasses: DefaultsClassSlots(defaults, DefaultsInitTypes),
            DefaultsCorlib: defaultsCorlib,
            DefaultsSize: defaultsSize,
            ClassParent: classParent,
            ClassCctorFinished: classCctorFinished,
            ClassElementSize: classElementSize,
            FieldInfoParent: fieldInfoParent)
        {
            Structures = RuntimeStructureModel.FromProfile(profile, pointerSize, targetModel),
            AsyncDelegateProfile = AsyncDelegateProfileOf(profile)
        };
    }

    /// <summary>
    /// <c>Il2CppDefaults</c> 里指向密封基元 / 字符串类的槽。字段名跨 2020–6000 不变，
    /// 位移由画像的 <c>offsetof</c> 给出。用来把 <c>obj-&gt;klass == defaults-&gt;string_class</c>
    /// 收成 <c>obj is string</c>。
    /// </summary>
    private static IReadOnlyDictionary<long, TypeKey>? DefaultsClassSlots(
        ClangTypeLayout? defaults,
        IEnumerable<(string Field, string Namespace, string TypeName)> types)
    {
        if (defaults is null)
        {
            return null;
        }

        var slots = new Dictionary<long, TypeKey>();
        foreach (var (field, ns, typeName) in types)
        {
            if (!CompiledLayoutLookup.TryOffset(defaults, field, out var offset)
                || offset > long.MaxValue)
            {
                continue;
            }

            slots.TryAdd(checked((long)offset), new TypeKey("mscorlib.dll", ns, typeName));
        }

        return slots.Count == 0 ? null : slots;
    }

    // int_class / uint_class 是 IntPtr / UIntPtr（vm/Runtime.cpp：`DEFAULTS_INIT_TYPE(int_class, "System", "IntPtr", intptr_t)`、
    // `DEFAULTS_INIT(uint_class, "System", "UIntPtr")`，2020–6000 都是），不是 Int32 / UInt32：记错了，
    // `obj->klass == defaults->int_class` 会写成 `obj is int`。
    private static readonly (string Field, string Namespace, string TypeName)[] DefaultsClassTypes =
    [
        ("boolean_class", "System", "Boolean"),
        ("char_class", "System", "Char"),
        ("byte_class", "System", "Byte"),
        ("sbyte_class", "System", "SByte"),
        ("int16_class", "System", "Int16"),
        ("uint16_class", "System", "UInt16"),
        ("int32_class", "System", "Int32"),
        ("uint32_class", "System", "UInt32"),
        ("int64_class", "System", "Int64"),
        ("uint64_class", "System", "UInt64"),
        ("single_class", "System", "Single"),
        ("double_class", "System", "Double"),
        ("int_class", "System", "IntPtr"),
        ("uint_class", "System", "UIntPtr"),
        ("string_class", "System", "String"),
        // object_class 是 catch-all：is_assignable_from(object, ex->klass) 对每个托管异常都成立。
        // 2020.3 在 8，2021–6000 在 16，只认画像里的 offsetof。
        ("object_class", "System", "Object"),
        ("exception_class", "System", "Exception"),
    ];

    /// <summary>
    /// <c>Runtime::Init</c> 里 <c>DEFAULTS_INIT(field, ns, name)</c> 填的那些类（libil2cpp <c>vm/Runtime.cpp</c>，2020–6000 字段名不变，
    /// 位移只问画像；画像里没有的字段跳过）。只用来把对这些槽的读认成「这个类的 klass」——是不是能写成 <c>is T</c> 由用的地方决定：
    /// codegen 对非密封类走继承表检查（<c>value is Type</c> 经 <c>defaults-&gt;systemtype_class</c>），klass 相等只对密封类成立。
    /// 泛型定义（<c>IList`1</c> …）和运行时内部类型不收。
    /// </summary>
    private static readonly (string Field, string Namespace, string TypeName)[] DefaultsInitTypes =
    [
        .. DefaultsClassTypes,
        ("void_class", "System", "Void"),
        ("enum_class", "System", "Enum"),
        ("array_class", "System", "Array"),
        ("value_type_class", "System", "ValueType"),
        ("delegate_class", "System", "Delegate"),
        ("multicastdelegate_class", "System", "MulticastDelegate"),
        ("asyncresult_class", "System.Runtime.Remoting.Messaging", "AsyncResult"),
        ("manualresetevent_class", "System.Threading", "ManualResetEvent"),
        ("typehandle_class", "System", "RuntimeTypeHandle"),
        ("methodhandle_class", "System", "RuntimeMethodHandle"),
        ("fieldhandle_class", "System", "RuntimeFieldHandle"),
        ("systemtype_class", "System", "Type"),
        ("runtimetype_class", "System", "RuntimeType"),
        ("thread_class", "System.Threading", "Thread"),
        ("appdomain_class", "System", "AppDomain"),
        ("appdomain_setup_class", "System", "AppDomainSetup"),
        ("member_info_class", "System.Reflection", "MemberInfo"),
        ("field_info_class", "System.Reflection", "FieldInfo"),
        ("method_info_class", "System.Reflection", "MethodInfo"),
        ("property_info_class", "System.Reflection", "PropertyInfo"),
        ("event_info_class", "System.Reflection", "EventInfo"),
        ("stringbuilder_class", "System.Text", "StringBuilder"),
        ("stack_frame_class", "System.Diagnostics", "StackFrame"),
        ("stack_trace_class", "System.Diagnostics", "StackTrace"),
        ("typed_reference_class", "System", "TypedReference"),
        ("version", "System", "Version"),
        ("culture_info", "System.Globalization", "CultureInfo"),
        ("assembly_class", "System.Reflection", "RuntimeAssembly"),
        ("assembly_name_class", "System.Reflection", "AssemblyName"),
        ("module_class", "System.Reflection", "RuntimeModule"),
        ("parameter_info_class", "System.Reflection", "RuntimeParameterInfo"),
        ("dbnull_class", "System", "DBNull"),
        ("attribute_class", "System", "Attribute"),
        ("customattribute_data_class", "System.Reflection", "CustomAttributeData"),
        ("customattribute_typed_argument_class", "System.Reflection", "CustomAttributeTypedArgument"),
        ("customattribute_named_argument_class", "System.Reflection", "CustomAttributeNamedArgument"),
        ("marshalbyrefobject_class", "System", "MarshalByRefObject"),
        ("safe_handle_class", "System.Runtime.InteropServices", "SafeHandle"),
        ("system_exception_class", "System", "SystemException"),
        ("argument_exception_class", "System", "ArgumentException"),
        ("system_guid_class", "System", "Guid"),
        // Unity 6000.5+ / CoreCLR 新增 Il2CppDefaults 槽位（旧版本画像中不存在时自动跳过）。
        ("void_ptr_class", "System", "Void*"),
        ("app_context_class", "System", "AppContext"),
        ("assembly_load_context_class", "System.Runtime.Loader", "AssemblyLoadContext"),
        ("stream_class", "System.IO", "Stream"),
        ("runtime_customattribute_data_class", "System.Reflection", "RuntimeCustomAttributeData"),
        ("generic_readonlycollection_class", "System.Collections.ObjectModel", "ReadOnlyCollection`1"),
    ];

    /// <summary>判断程序集名是否属于核心基类库（兼容 Unity 2020–6000.4 Mono <c>mscorlib.dll</c> 与 Unity 6000.5+ CoreCLR <c>System.Private.CoreLib.dll</c>）。</summary>
    public static bool IsCorlibAssembly(string? assemblyName) =>
        !string.IsNullOrEmpty(assemblyName)
        && (string.Equals(assemblyName, "mscorlib.dll", StringComparison.OrdinalIgnoreCase)
            || string.Equals(assemblyName, "mscorlib", StringComparison.OrdinalIgnoreCase)
            || string.Equals(assemblyName, "System.Private.CoreLib.dll", StringComparison.OrdinalIgnoreCase)
            || string.Equals(assemblyName, "System.Private.CoreLib", StringComparison.OrdinalIgnoreCase)
            || string.Equals(assemblyName, "netstandard.dll", StringComparison.OrdinalIgnoreCase)
            || string.Equals(assemblyName, "netstandard", StringComparison.OrdinalIgnoreCase));

    /// <summary>
    /// 2020.x 的 <c>Il2CppType</c> 用 6 位表示 num_mods，最高位为 pinned。
    /// 2021.1 起 num_mods 缩为 5 位，最高位才是 valuetype。两者可能共用 metadata v27。
    /// </summary>
    private static long? TypeValuetypeOffset(SourceProfileBundle profile, long pointerSize)
    {
        var il2CppType = CompiledLayoutLookup.Find(profile.CompiledLayouts, "Il2CppType");
        var fields = profile.Layout?.Structs.FirstOrDefault(item => item.Name == "Il2CppType")?.Fields;
        if (fields?.Any(field => field is { Name: "num_mods", BitWidth: 6 }) == true)
        {
            return null;
        }

        // 精简探针可能只保留 attrs 或结构大小。没有明确的位域声明时，先确认版本支持这一位。
        if (fields?.Any(field => field.Name == "valuetype") != true
            && !CompiledLayoutLookup.TryOffset(il2CppType, "valuetype", out _)
            && (!UnityVersionComparer.IsVersion(profile.UnityVersion)
                || UnityVersionComparer.Instance.Compare(profile.UnityVersion, "2021.1.0") < 0))
        {
            return null;
        }

        foreach (var name in new[] { "valuetype", "pinned", "byref", "attrs", "type", "num_mods" })
        {
            if (CompiledLayoutLookup.TryOffset(il2CppType, name, out var offset)
                && offset <= long.MaxValue)
            {
                return checked((long)offset);
            }
        }

        if (il2CppType is { Size: > 0 and <= long.MaxValue }
            && il2CppType.Size >= (ulong)pointerSize + 4)
        {
            return pointerSize;
        }

        return null;
    }
}

/// <summary>
/// <c>MethodInfo</c> 上跟调用约定有关的三个指针域。偏移来自画像
/// <c>compiled_layouts</c>，不是写死的 8/16：2020 没有
/// <c>virtualMethodPointer</c>，<c>invoker_method</c> 紧跟 <c>methodPointer</c>；
/// 2021–6000 中间多了一格。量不到 <c>methodPointer</c> 或
/// <c>invoker_method</c> 时整份置空，折叠按实参序认 Invoker ABI，不猜位移。
/// </summary>
public sealed record MethodInfoInvokeLayout(
    long MethodPointer,
    long InvokerMethod,
    long? VirtualMethodPointer = null,
    bool? HasReturnPointerOverride = null)
{
    /// <summary>
    /// Unity 2021.1+ 的 <c>InvokerMethod</c> 均为五实参 <c>(methodPointer, method, obj, void** args, void* ret)</c>；
    /// 2020.x 是四实参 <c>(methodPointer, method, obj, void** args)</c>，返回值走 x0。
    /// 注意 Unity 2021.1 尚未引入 <c>virtualMethodPointer</c>（2021.2 才引入），不能仅用 <c>VirtualMethodPointer != null</c> 判断。
    /// </summary>
    public bool HasReturnPointer => HasReturnPointerOverride ?? (VirtualMethodPointer is not null);

    public static MethodInfoInvokeLayout? FromCompiled(ClangTypeLayout? methodInfo, SourceProfileBundle? profile = null)
    {
        if (!CompiledLayoutLookup.TryOffset(methodInfo, "methodPointer", out var methodPointer)
            || !CompiledLayoutLookup.TryOffset(methodInfo, "invoker_method", out var invoker)
            || methodPointer > long.MaxValue
            || invoker > long.MaxValue)
        {
            return null;
        }

        long? virtualPointer = null;
        if (CompiledLayoutLookup.TryOffset(methodInfo, "virtualMethodPointer", out var virtualOffset)
            && virtualOffset <= long.MaxValue)
        {
            virtualPointer = checked((long)virtualOffset);
        }

        bool? hasReturnPointer = null;
        if (virtualPointer is not null)
        {
            hasReturnPointer = true;
        }
        else if (profile is not null && !string.IsNullOrWhiteSpace(profile.UnityVersion))
        {
            hasReturnPointer = UnityVersionComparer.Instance.Compare(profile.UnityVersion, "2021.1.0") >= 0;
        }

        return new MethodInfoInvokeLayout(
            checked((long)methodPointer),
            checked((long)invoker),
            virtualPointer,
            hasReturnPointer);
    }
}

/// <summary>
/// 委托 <c>Invoke</c> 内联调用的布局事实。偏移来自画像 <c>compiled_layouts</c> 里的
/// <c>Il2CppDelegate</c>，不是写死的魔数。
/// </summary>
public sealed record DelegateInvokeLayout(
    long InvokeImpl,
    long Method,
    long? InvokeImplThis,
    long? MethodPtr = null,
    long? Target = null)
{
    public static DelegateInvokeLayout? FromProfile(SourceProfileBundle profile)
    {
        var layout = CompiledLayoutLookup.Find(profile.CompiledLayouts, "Il2CppDelegate");
        if (!CompiledLayoutLookup.TryOffset(layout, "invoke_impl", out var invokeImpl)
            || !CompiledLayoutLookup.TryOffset(layout, "method", out var method)
            || invokeImpl > long.MaxValue
            || method > long.MaxValue)
        {
            return null;
        }

        long? invokeThis = null;
        if (CompiledLayoutLookup.TryOffset(layout, "invoke_impl_this", out var thisOffset)
            && thisOffset <= long.MaxValue)
        {
            invokeThis = checked((long)thisOffset);
        }

        long? methodPtr = null;
        if (CompiledLayoutLookup.TryOffset(layout, "method_ptr", out var pointer)
            && pointer <= long.MaxValue)
        {
            methodPtr = checked((long)pointer);
        }

        if (invokeThis is null && methodPtr is null)
        {
            return null;
        }

        long? target = null;
        if (CompiledLayoutLookup.TryOffset(layout, "target", out var targetOffset)
            && targetOffset <= long.MaxValue)
        {
            target = checked((long)targetOffset);
        }

        return new DelegateInvokeLayout(
            checked((long)invokeImpl),
            checked((long)method),
            invokeThis,
            methodPtr,
            target);
    }
}

/// <summary>
/// 接口内联派发的布局事实。字段偏移全部来自画像的 <c>compiled_layouts</c>（对目标 Unity 版本
/// 头文件真编 <c>offsetof</c> 量出），不是写死的魔数——换个版本、换个目标平台会跟着 profile 变。
/// </summary>
public sealed record InterfaceDispatchLayout(
    long InterfaceOffsetsCount,
    long InterfaceOffsets,
    long Vtable,
    long InterfaceOffsetPairSize)
{
    public static InterfaceDispatchLayout? FromProfile(
        SourceProfileBundle profile,
        ClangTypeLayout? klass,
        long pointerSize = 8)
    {
        // Unity 2020–6000.5 使用 interfaceOffsets (Il2CppRuntimeInterfaceOffsetPair*)；
        // Unity 6000.6 (v108) 合并为 interfaces (Il2CppRuntimeInterfaceData*)，前 interface_offsets_count 项仍保持完全相同的热派发布局（interfaceType@0, offset@pointerSize, stride=pointerSize*2）。
        var hasOffsets = CompiledLayoutLookup.TryOffset(klass, "interfaceOffsets", out var offsets)
            || CompiledLayoutLookup.TryOffset(klass, "interfaces", out offsets);
        if (!CompiledLayoutLookup.TryOffset(klass, "interface_offsets_count", out var count)
            || !hasOffsets
            || !CompiledLayoutLookup.TryOffset(klass, "vtable", out var vtable))
        {
            return null;
        }

        // 快路径循环按 pair 宽度步进；宽度取 pair/data 类型的实测大小，认不出就按第二个字段偏移 + pointerSize 推。
        var pair = CompiledLayoutLookup.Find(profile.CompiledLayouts, "Il2CppRuntimeInterfaceOffsetPair")
            ?? CompiledLayoutLookup.Find(profile.CompiledLayouts, "Il2CppRuntimeInterfaceData");
        long pairSize;
        if (pair is not null && pair.Size > 0)
        {
            pairSize = (long)pair.Size;
        }
        else if (CompiledLayoutLookup.TryOffset(pair, "offset", out var secondField)
                 && secondField > 0)
        {
            // pair = { Il2CppClass* interfaceType; int32_t offset; }，指针 + 4 字节偏移，
            // 对齐后元素宽度按「第二个字段偏移 + 指针域宽」推不出来就放弃。
            pairSize = checked((long)secondField + pointerSize);
        }
        else
        {
            return null;
        }

        if (count > long.MaxValue || offsets > long.MaxValue
            || vtable > long.MaxValue || pairSize <= 0)
        {
            return null;
        }

        return new InterfaceDispatchLayout(
            checked((long)count), checked((long)offsets), checked((long)vtable), pairSize);
    }
}

/// <summary>
/// 完全共享泛型（FGS）协议描述符：统一汇总当前 Unity 版本画像（2020–6000.6）与目标 ABI（ARM64/x64/ARM32）的 FGS 协议布局，
/// 消除各语义 pass 各自零散推算位移或硬编码魔数的耦合。
/// </summary>
public sealed record FgsProtocolDescriptor(
    long PointerSize,
    long ObjectHeaderSize,
    long? StackSlotSizeOffset,
    long? InstanceSizeOffset,
    long? ValueTypeWordOffset,
    ulong ValueTypeBitMask,
    long? ElementSizeOffset,
    long? MethodInfoKlassOffset,
    long? ClassRgctxDataOffset,
    long? MethodInfoRgctxDataOffset,
    bool HasInvokerReturnPointer,
    bool UsesTwoStepConstrainedCall,
    bool HasFieldOffsetRgctx)
{
    /// <summary>从已量出的 <see cref="Il2CppRuntimeLayout"/> 构造 FGS 协议描述符。</summary>
    public static FgsProtocolDescriptor FromLayout(Il2CppRuntimeLayout layout, int metadataVersion = 0)
    {
        ArgumentNullException.ThrowIfNull(layout);
        // Unity 2021.1+（md27+）把 valuetype 放在 Il2CppType bitfield 字的最高位（bit 31，有符号 < 0）；
        // Unity 6000.5+（md107+）引入两步式 constrained_call_data；6000.6（md108）引入 RGCTX FieldOffset。
        var usesTwoStepConstrained = metadataVersion >= 107;
        var hasFieldOffsetRgctx = metadataVersion >= 108;
        var hasInvokerReturn = layout.MethodInfoInvoke?.HasReturnPointer ?? false;
        return new FgsProtocolDescriptor(
            PointerSize: layout.PointerSize,
            ObjectHeaderSize: layout.ObjectHeaderSize ?? (layout.PointerSize * 2),
            StackSlotSizeOffset: layout.StackSlotSize,
            InstanceSizeOffset: layout.InstanceSize,
            ValueTypeWordOffset: layout.TypeValuetype,
            ValueTypeBitMask: 0x8000_0000UL,
            ElementSizeOffset: layout.ClassElementSize,
            MethodInfoKlassOffset: layout.MethodInfoKlass,
            ClassRgctxDataOffset: layout.ClassRgctxData,
            MethodInfoRgctxDataOffset: layout.MethodInfoRgctxData,
            HasInvokerReturnPointer: hasInvokerReturn,
            UsesTwoStepConstrainedCall: usesTwoStepConstrained,
            HasFieldOffsetRgctx: hasFieldOffsetRgctx);
    }
}
