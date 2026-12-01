using System.Diagnostics;
using Khymics.Decompiler.Disassembly;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Pipeline;

public sealed class DefaultSemanticAnalysisStage(
    ISemanticTypeModel typeModel,
    SemanticResolverSet? resolvers = null,
    HelperAddressBindingTable? helperBindings = null,
    IVirtualDispatchResolver? dispatchResolver = null,
    IInstanceFieldLookup? fieldLookup = null,
    IClosureMethodResolver? closures = null,
    IDelegateSignatureLookup? delegateSignatures = null,
    JumpTableRegistry? jumpTables = null,
    ICalleeOutliningFacts? callees = null) : ISemanticAnalysisStage
{
    private readonly SemanticLowerer _lowerer = new(
        typeModel ?? throw new ArgumentNullException(nameof(typeModel)),
        resolvers,
        helperBindings,
        jumpTables);
    private readonly IVirtualDispatchResolver? _dispatchResolver = dispatchResolver;
    private readonly IInstanceFieldLookup? _fieldLookup = fieldLookup;

    /// <summary>委托类型的元数据事实：流水线分析每个方法时设成线程上下文（<see cref="DelegateTypes"/>）。</summary>
    public IDelegateTypeLookup? DelegateFacts => _fieldLookup as IDelegateTypeLookup;
    private readonly IInlinedGetterLookup? _getters = fieldLookup as IInlinedGetterLookup;
    private readonly IAbiLayoutClassifier? _abi = resolvers?.Abi
        ?? fieldLookup as IAbiLayoutClassifier;
    private readonly IConstantMemoryReader? _constants = resolvers?.Constants;
    private readonly IClosureMethodResolver? _closures = closures;
    private readonly IDelegateSignatureLookup? _delegateSignatures = delegateSignatures;
    private readonly ICalleeOutliningFacts? _callees = callees;

    /// <summary>这次调用的被调方是按地址认定的运行时 helper（直接调用的目标，或经 GOT 取的目标）：它的身份。</summary>
    private HelperIdentity? HelperOf(SsaMethod ssa, SsaOperation operation)
    {
        if (helperBindings is null)
        {
            return null;
        }

        if (_lowerer.Resolvers.Addresses?.ResolveAddress(ssa, operation) is { CanRewrite: true } address
            && helperBindings.TryGetFact(address.Value, out var direct, out _))
        {
            return direct;
        }

        return _lowerer.Resolvers.Got?.ResolveGot(ssa, operation) is { CanRewrite: true, Value.TargetAddress: { } target }
            && helperBindings.TryGetFact(target, out var imported, out _)
                ? imported
                : null;
    }

    /// <summary>这个方法的根的定性（来源引擎 ②）：形参按签名、镜像里的格子按 usage、运行时结构按画像。没有布局查询时为空。</summary>
    private Analysis.Origins.OriginTypes? OriginTypesFor(SsaMethod ssa, Analysis.Origins.OriginFacts facts) =>
        _fieldLookup is IInstanceFieldLookup layout
            ? new Analysis.Origins.OriginTypes(
                facts,
                Describe(ssa),
                layout,
                _lowerer.Resolvers.Calls,
                _lowerer.Resolvers.MetadataUsages,
                _fieldLookup as IRuntimeStructureFacts,
                _abi,
                _lowerer.Resolvers.EntryUses,
                operation => HelperOf(ssa, operation),
                operation => Analysis.Origins.CallSlots.DirectTarget(operation) is { } target
                    && _lowerer.Resolvers.ImportedSymbols?.TryGetName(target, out var name) == true
                        ? name
                        : null,
                type => ShapeOf(type) switch
                {
                    { IsArray: true } or { IsValueType: false } => 8,
                    { IsValueType: true, ValueSize: { } size } => size,
                    _ => null
                },
                (type, slot) => _dispatchResolver?.ResolveVirtualMethodAlongChain(type, slot)?.Method is { } slotted
                    ? (_fieldLookup as IInvokedCallPlanner)?.InstantiateOn(type, slotted) ?? slotted
                    : null,
                _lowerer.Resolvers.EntryStackArguments,
                (type, slot) => _dispatchResolver?.ResolveInterfaceMethod(type, slot)?.Method is { } declared
                    ? declared.DeclaringType.Arguments.IsDefaultOrEmpty && !type.Arguments.IsDefaultOrEmpty
                        ? declared with { DeclaringType = type }
                        : declared
                    : null,
                type => ShapeOf(type) is { } shape ? !shape.IsValueType : null)
            : null;

    /// <summary>
    /// 进入这份 SSA 的来源环境。同一份 SSA 的事实与定性只算一份（拆尾的方案和语义阶段先后各进一次），由这一次分析自己带着
    /// （<see cref="Analysis.Origins.MethodOriginState"/>）；不经管线直接调（没有带）时现算。
    /// </summary>
    private IDisposable EnterOrigins(SsaMethod ssa, Analysis.Origins.MethodOriginState? state)
    {
        if (state is null)
        {
            return Analysis.Origins.OriginScope.Enter(ssa, facts => OriginTypesFor(ssa, facts));
        }

        var (facts, types) = state.For(ssa, facts => OriginTypesFor(ssa, facts));
        return Analysis.Origins.OriginScope.Enter(facts, types);
    }

    /// <summary>
    /// 这份 SSA 里有没有被编译器合并掉的尾巴要拆（<see cref="Analysis.Origins.StaticJoinPlanner"/>）：有就给出这一轮的方案，
    /// 管线带着它重新提升、重建 SSA 再来问，直到没有。只用机器 SSA 与 metadata 事实，不看语义层。
    /// </summary>
    public Disassembly.TailUnmergePlan? PlanUnmerge(SsaMethod ssa, int instructionBudget, int blockBudget, Analysis.Origins.MethodOriginState? state = null)
    {
        ArgumentNullException.ThrowIfNull(ssa);
        using var origins = EnterOrigins(ssa, state);
        return Analysis.Origins.OriginScope.CurrentTypes is { } types
            ? Analysis.Origins.StaticJoinPlanner.Plan(Analysis.Origins.OriginScope.Current!, types, instructionBudget, blockBudget)
            : null;
    }

    private static readonly bool SpecializeTraced = Environment.GetEnvironmentVariable("IL2CPP_TRACE_SPECIALIZE") == "1";

    private Analysis.Specialization.RuntimeClassImage? _classImage;
    private volatile bool _classImageBuilt;
    private readonly object _classImageLock = new();

    /// <summary>某个地址上的小原生函数的直线体（<see cref="ImageNativeBodyResolver.BodyOf"/>）；没有就不做 helper 并入。</summary>
    public Func<ulong, System.Collections.Immutable.ImmutableArray<DecodedInstruction>>? NativeBodies { get; init; }

    /// <summary>某个地址上的原生函数带控制流的体（<see cref="ImageNativeBodyResolver.FlowOf"/>）；没有就不做这种并入。</summary>
    public Func<ulong, NativeFlow?>? NativeFlows { get; init; }

    /// <summary>方法的签名模型；隐藏返回缓冲已经换成私有帧槽的方法按标准约定返回（<see cref="FullySharedGenericAbi.WithPrivateReturnBuffer"/>）。</summary>
    private SemanticMethodModel Describe(SsaMethod ssa) =>
        FullySharedGenericAbi.WithPrivateReturnBuffer(ssa, _lowerer.Describe(ssa));

    /// <summary>
    /// 类 <paramref name="owner"/> 的第 <paramref name="index"/> 个字段在这份方法体的实例化里的位移（<c>FieldInfo.offset</c>：从对象起点算）。
    /// 要和「按位移找字段」对得上：换成位移之后就是靠那一条解回字段的。
    /// 值类型的 <c>FieldInfo.offset</c> 也是从装箱对象的起点算的（含对象头）：未装箱布局里的位移加上对象头；
    /// 拿着未装箱的值的指针去取字段地址的 helper 自己会按「字段所在的类是不是值类型」把对象头减回去，那是它的机器码说的。
    /// </summary>
    private long? FieldOffsetOf(SsaMethod ssa, Model.TypeKey owner, int index)
    {
        if (_fieldLookup is { } values && ShapeOf(owner) is { IsValueType: true })
        {
            return values.FindClassFieldByIndex(owner, index, ssa.Method.DeclaringType) is { } member
                && (values as IRuntimeStructureFacts)?.RuntimeLayout?.ObjectHeaderSize is { } header and > 0
                && values.ValueTypeInstanceFields(owner, ssa.Method.DeclaringType) is { IsDefaultOrEmpty: false } fields
                && fields.Where(candidate => string.Equals(candidate.Key.Name, member.Key.Name, StringComparison.Ordinal)).ToList() is [var only]
                && values.FindInstanceField(owner, only.Offset, ssa.Method.DeclaringType) is { } found
                && string.Equals(found.Key.Name, member.Key.Name, StringComparison.Ordinal)
                    ? only.Offset + header
                    : null;
        }

        if (_fieldLookup is not { } lookup
            || ShapeOf(owner) is not { IsValueType: false }
            || lookup.FindClassFieldByIndex(owner, index, ssa.Method.DeclaringType) is not { } binding
            || lookup.InstanceFieldOffset(owner, binding.Key, ssa.Method.DeclaringType) is not { } offset
            || offset <= 0
            || lookup.FindInstanceField(owner, offset, ssa.Method.DeclaringType) is not { } back
            || !string.Equals(back.Key.Name, binding.Key.Name, StringComparison.Ordinal))
        {
            return null;
        }

        return offset;
    }

    /// <summary>
    /// 方法经隐藏缓冲返回（完全共享体的 T / 布局随 T 变的值），而返回类型在这份方法体的实例化里是引用：按标准约定就是 x0 里的一枚指针。
    /// </summary>
    private Analysis.Specialization.ReturnBufferPlan? ReturnBufferPlanOf(SsaMethod ssa)
    {
        if (ssa.EntryAddress is not { } entry)
        {
            return null;
        }

        var model = Describe(ssa);
        if (model.SharedGenericReturnValue is not { } buffer
            || model.SharedGenericReturnStackOffset is not null
            || !ssa.Values.TryGetValue(buffer, out var value)
            || value.Variable is not ['x', >= '0' and <= '7'])
        {
            return null;
        }

        var returned = model.ReturnType switch
        {
            TypeConstraint.ManagedReference { Type: { } type } => type,
            TypeConstraint.ManagedValue { Type: { } type } => type,
            _ => (Model.TypeKey?)null
        };
        return returned is { } key && ShapeOf(key) is { IsValueType: false }
            ? new Analysis.Specialization.ReturnBufferPlan(entry, value.Variable[1] - '0', [new RegisterPiece(0, 0, 8)])
            : null;
    }

    /// <summary>
    /// 这份 SSA 里按运行时类的形状能定下来的指令（<see cref="Analysis.Specialization.RuntimeSpecializer"/>）：读到的是常数、条件有定论、
    /// 定长的块拷贝。管线带着方案重新提升、重建 SSA 再来问，直到没有新的。只用机器 SSA 与 metadata / 画像事实，不看语义层。
    /// </summary>
    public IReadOnlyDictionary<ulong, InstructionSubstitution> PlanSpecialization(
        SsaMethod ssa,
        Func<SsaOperation, ulong?> addressOf,
        bool specialized,
        Analysis.Origins.MethodOriginState? state = null,
        int cellRegister = 128,
        ICollection<ulong>? unsettled = null,
        IReadOnlySet<ulong>? keptInMemory = null)
    {
        ArgumentNullException.ThrowIfNull(ssa);
        if (!_classImageBuilt)
        {
            lock (_classImageLock)
            {
                if (!_classImageBuilt)
                {
                    _classImage = Analysis.Specialization.RuntimeClassImage.Create((_fieldLookup as IRuntimeStructureFacts)?.RuntimeLayout);
                    _classImageBuilt = true;
                }
            }
        }

        if (_classImage is not { } image)
        {
            return System.Collections.Immutable.ImmutableDictionary<ulong, InstructionSubstitution>.Empty;
        }

        using var origins = EnterOrigins(ssa, state);
        return Analysis.Origins.OriginScope.CurrentTypes is { } types
            ? Analysis.Specialization.RuntimeSpecializer.Plan(
                Analysis.Origins.OriginScope.Current!,
                types,
                image,
                ShapeOf,
                addressOf,
                specialized,
                SpecializeTraced ? line => Console.Error.WriteLine($"[specialize] {ssa.Method.Name}: {line}") : null,
                new Analysis.Specialization.SpecializationModel(
                    (owner, index) => FieldOffsetOf(ssa, owner, index),
                    NativeBodies,
                    ReturnBufferPlanOf(ssa),
                    (_fieldLookup as IInvokedCallPlanner) is { } planner ? planner.PlanInvokedCall : null,
                    // 语义层按地址认得的 helper（分配、装箱、类型测试……）是它的词汇，不拆成机器码。
                    NativeFlows is { } flows ? target => helperBindings is not null && helperBindings.GetBindings(target).Count > 0 ? null : flows(target) : null),
                cellRegister,
                unsettled,
                keptInMemory)
            : System.Collections.Immutable.ImmutableDictionary<ulong, InstructionSubstitution>.Empty;
    }

    /// <summary>
    /// 一个类型在这份方法体里的形状。具体类型按 metadata；数组是引用，元素宽按元素类型的形状；
    /// 还是类型形参（共享体里的 T、完全共享体的占位类型）的按引用类型实例化——反编译的是泛型源码，它对每个实参都是同一份，
    /// 引用实例化正是 <c>&lt;object&gt;</c> 共享体的样子；带值类型约束的形参（实参只能是值类型）没有引用实例化，不表态。
    /// </summary>
    private Analysis.Specialization.ClassShape? ShapeOf(Model.TypeKey type)
    {
        if (_fieldLookup is not { } lookup)
        {
            return null;
        }

        if (ManagedArrayType.RankOf(type.Name) is var rank and >= 1)
        {
            var element = type with { Name = type.Name[..^ManagedArrayType.RankSuffix(rank).Length] };
            return ShapeOf(element) switch
            {
                { IsValueType: false } => new Analysis.Specialization.ClassShape(
                    false,
                    null,
                    IsArray: true,
                    ElementSize: (int)(lookup is IRuntimeStructureFacts { RuntimeLayout.PointerSize: var pointer } ? pointer : 8),
                    ArrayRank: rank,
                    IsEnum: false,
                    IsNullable: false,
                    IsByRefLike: false,
                    IsGenericDefinition: false),
                { IsValueType: true, ValueSize: { } size } => new Analysis.Specialization.ClassShape(
                    false,
                    null,
                    IsArray: true,
                    ElementSize: size,
                    ArrayRank: rank,
                    IsEnum: false,
                    IsNullable: false,
                    IsByRefLike: false,
                    IsGenericDefinition: false),
                _ => new Analysis.Specialization.ClassShape(
                    false,
                    null,
                    IsArray: true,
                    ArrayRank: rank,
                    IsEnum: false,
                    IsNullable: false,
                    IsByRefLike: false,
                    IsGenericDefinition: false)
            };
        }

        if (type.Name.Contains(FullySharedGenericAbi.StructTypeName, StringComparison.Ordinal)
            || type.Name.Contains(FullySharedGenericAbi.StructTypedefName, StringComparison.Ordinal))
        {
            return null;
        }

        if (FullySharedGenericAbi.ContainsMarker(type.Name) && type.Arguments.IsDefaultOrEmpty)
        {
            return new Analysis.Specialization.ClassShape(
                false,
                null,
                IsEnum: false,
                IsNullable: false,
                IsByRefLike: false,
                IsGenericDefinition: false);
        }

        // 具体类型（含这份实例体的实参、布局随 T 变的泛型值类型——大小按引用实例化量）。
        if (lookup.IsValueType(type) is { } isValue)
        {
            var isGenericDefinition = type.Name.Contains('`', StringComparison.Ordinal) && type.Arguments.IsDefaultOrEmpty;
            if (!isValue)
            {
                return new Analysis.Specialization.ClassShape(
                    false,
                    null,
                    IsEnum: false,
                    IsNullable: false,
                    IsByRefLike: false,
                    IsGenericDefinition: isGenericDefinition);
            }

            var isNullable = type.Namespace == "System" && type.Name == "Nullable`1";
            var isEnum = lookup is FactDbSemanticAdapters facts
                ? facts.IsEnumValue(new TypeConstraint.ManagedValue(type, Evidence.EvidenceSet.Empty))
                : (bool?)null;
            var isByRefLike = lookup is FactDbSemanticAdapters refStructFacts
                ? refStructFacts.IsByRefLike(type)
                : (bool?)null;
            var hasInlineArray = lookup is FactDbSemanticAdapters inlineArrayFacts
                ? inlineArrayFacts.HasInlineArray(type)
                : (bool?)null;
            return new Analysis.Specialization.ClassShape(
                true,
                lookup.UnboxedInstanceSize(type),
                IsEnum: isEnum,
                IsNullable: isNullable,
                IsByRefLike: isByRefLike,
                IsGenericDefinition: isGenericDefinition,
                HasInlineArray: hasInlineArray);
        }

        return FactDbSemanticAdapters.IsBareTypeParameter(type) && !lookup.HasValueTypeConstraint(type)
            ? new Analysis.Specialization.ClassShape(
                false,
                null,
                IsEnum: false,
                IsNullable: false,
                IsByRefLike: false,
                IsGenericDefinition: false)
            : null;
    }

    public SemanticMethod Lower(
        SsaMethod ssa,
        MethodAnalysisRequest request,
        CancellationToken cancellationToken)
    {
        // 语义阶段里删不可达块要知道跳转表的目标（见 SemanticReachability.KeepReachable）。
        using var tables = SemanticReachability.UseJumpTables(jumpTables);
        // 把读定义抄到使用点要判两点之间读的东西有没有被写过；readonly 字段在构造函数以外不会被写（见 SemanticValueStability）。
        using var initOnly = SemanticValueStability.UseInitOnlyFields(_fieldLookup as IInitOnlyFieldLookup);
        // 这个方法的来源事实（SSA 上一次算出、只读）：整个语义阶段都可以问「这颗值 / 这个地址是什么」，答案与问的时刻无关。
        using var origins = EnterOrigins(ssa, request.Origins);
        Analysis.Origins.OriginTrace.DumpFrame(Analysis.Origins.OriginScope.Current!, Analysis.Origins.OriginScope.CurrentTypes);
        var lowered = LowerCore(ssa, request, cancellationToken);
        cancellationToken.ThrowIfCancellationRequested();
        // 泛型实例上的调用按接收者的静态类型重新代换签名（共享实例化擦掉了 TKey / TValue）。
        lowered = GenericReceiverSignatureTyping.Apply(lowered, _fieldLookup as IMethodReturnTypeLookup);
        // 编译器按字段拆开的 φ（每条来路一组叶子标量、汇合后逐叶子写满一颗值类型局部）并回整颗值。
        lowered = PerFieldPhiReassembly.Apply(lowered, _fieldLookup).Method;
        // 反内联放在最后：访问路径已解析完、字段与调用都具名，结构化与发射（CSharpNames 改名、
        // WellKnownBclMembers 属性映射）都还没发生，写 `_size` 这类不可访问成员仍是触发点。
        // 旧的按形状折叠（CollectionAddFolding 等）在前面照跑，这里只收剩下的。
        if (_callees is null)
        {
            return Audited(Analyse(PrimitiveValueFieldFolding.NormalizeTypes(PrimitiveValueFieldFolding.DemoteValueOnlyEnumLocals(PrimitiveValueFieldFolding.Apply(lowered), _fieldLookup)), request, ssa.PartitionedMemory, cancellationToken));
        }

        // 晚趟字段折叠可能又按 0 偏移造出基元的 m_value；先收掉，反内联才不会把这次读认成 GetHashCode。
        var outlined = CalleeOutliningFolding.Apply(PrimitiveValueFieldFolding.DemoteValueOnlyEnumLocals(PrimitiveValueFieldFolding.Apply(lowered), _fieldLookup), _callees, cancellationToken);
        TraceStage("o01_outlined", outlined.Method);
        var afterOutline = outlined.Method;
        if (outlined.Folded > 0)
        {
            // 反内联可能把先前展开的辅助表达式（如 Vector3.Normalize）收成了具名调用，此时纯变换 setter 模板（如 Ray.set_direction 的 `value.normalized`）才得以合一。
            var outlinedSetters = InlinedSetterFolding.Apply(afterOutline, _getters);
            if (outlinedSetters.Folded > 0)
            {
                afterOutline = DeadLocalElimination.Apply(outlinedSetters.Method).Method;
            }
        }

        return Audited(Analyse(PrimitiveValueFieldFolding.NormalizeTypes(LeftoverAllocationFolding.Apply(afterOutline, _fieldLookup)), request, ssa.PartitionedMemory, cancellationToken));
    }

    private static SemanticMethod Audited(SemanticMethod method)
    {
        SemanticPhaseRunner.SyncAndAudit(method);
        if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_UNDEF") == "1")
        {
            SemanticDefUse.ReportReadsBeforeDefinition(method);
        }

        if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_FIELDKEYS") == "1")
        {
            SemanticDefUse.ReportMixedFieldKeys(method);
        }

        return method;
    }

    /// <summary>
    /// 语义阶段的统一收口：通过 <see cref="Semantics.JointSolver.UnifiedJointSolver"/> 联立不动点引擎
    /// 协同完成线性地址/动态 alloca 提升、字节精确帧前递、调用结果寄存器绑定与位切片寄存器格归约，
    /// 不再使用本地 LLM 兜底，也不再在瀑布流中反复散落补跑。
    /// </summary>
    private SemanticMethod Analyse(
        SemanticMethod method,
        MethodAnalysisRequest request,
        Analysis.BytePartitionedMemorySsa? memorySsa,
        CancellationToken cancellationToken)
    {
        cancellationToken.ThrowIfCancellationRequested();
        // finally（枚举器的 Dispose）折掉之后，try 区出口的选择子才和 return 连上。
        var selected = EdgeConstantReturnSplitting.Apply(method);
        if (selected.Folded > 0)
        {
            method = DeadLocalElimination.Apply(selected.Method).Method;
        }

        // 乘逆元再循环右移的一次无符号比较就是「能否被常数整除」。
        method = DivisibilityTestFolding.Apply(method).Method;
        if (Engine("runtime"))
        {
            var runtime = RuntimeStructureFolding.Apply(
                method,
                _fieldLookup as IRuntimeStructureFacts,
                _fieldLookup as IStaticFieldLookup,
                _dispatchResolver);
            if (runtime.Folded > 0)
            {
                method = DeadLocalElimination.Apply(runtime.Method).Method;
            }
        }

        // invoker 的 ret 槽这类在降层之后才收成具名调用的写回：再按字节到达定义把读到的栈槽换成调用结果。
        if (Engine("framebytes"))
        {
            var forwarded = FrameCopyPropagation.Apply(method, _fieldLookup, forwardOnly: true, jumpTables, dropDeadStores: true);
            if (forwarded.Folded > 0)
            {
                method = DeadLocalElimination.Apply(forwarded.Method).Method;
                var slicedForwarded = AccessPathFolding.SliceLeftoverStores(method, _fieldLookup, _constants);
                if (slicedForwarded.Folded > 0)
                {
                    method = DeadLocalElimination.Apply(slicedForwarded.Method).Method;
                }

                // 帧前递把跨字节拼出的标量/位运算代进 `insert.register_lane`（或小结构体槽）后，再做一次按位构造折叠。
                var builtForwarded = RegisterValueConstructionFolding.Apply(method, _fieldLookup);
                if (builtForwarded.Folded > 0)
                {
                    var shiftedForwarded = RegisterValueFieldShiftFolding.Apply(builtForwarded.Method, _fieldLookup).Method;
                    method = DeadLocalElimination.Apply(shiftedForwarded).Method;
                }
            }
        }

        // 宽读的 lane、写到对象上的宽写，按访存本身的位移与宽度落到字段上。
        cancellationToken.ThrowIfCancellationRequested();
        if (Engine("precise"))
        {
            // 强度削减的指针归纳变量（p 与下标同步前进）上的读写换回 arr[i + d].f。
            var inductions = InductionPointerFolding.Apply(method, _fieldLookup);
            if (inductions.Folded > 0)
            {
                // 归纳量写回成元素地址之后，经它的整颗搬运（il2cpp_codegen_memcpy）才认得出是哪一格：这一趟在所有拷贝折叠之后，再收一次。
                method = DeadLocalElimination.Apply(ValueTypeCopyFolding.Apply(inductions.Method, _fieldLookup).Method).Method;
                // 认出了格、却一次跨几个字段的宽写换成了规范元素地址：主流水线末尾那次按叶子切早已跑过，这里再切一次。
                method = AccessPathFolding.SliceLeftoverStores(method, _fieldLookup).Method;
            }

            // 游标与延迟定型全部收完之后再做一趟地址 φ 拆分与同步指针重基（如 WeakDictionary.AddToBuckets 的链表节点与字段地址同步更新、
            // DefaultSerializationBinder.ParseName 的双 out 形参尾合并写、knot[i][axis] 归并读），并回收新暴露出的字段读写。
            var latePhiLoads = AddressPhiLoadFolding.Apply(method, (_fieldLookup as IStaticFieldLookup)?.StaticFieldsDisplacement, _fieldLookup);
            if (latePhiLoads.Folded > 0)
            {
                var phiAccess = AccessPathFolding.Apply(latePhiLoads.Method, _fieldLookup).Method;
                var phiStores = UnknownStoreFolding.Apply(phiAccess, _fieldLookup, memory: _constants);
                method = DeadLocalElimination.Apply(UnknownLoadFolding.Apply(phiStores.Method, _fieldLookup).Method).Method;
                method = AccessPathFolding.SliceLeftoverStores(method, _fieldLookup).Method;
            }

            // IL2CPP_TRACE_SEMANTIC=inductions：Analyse 里没有 Trace 点，归纳折叠之后的 IR 在这里单独打。
            if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_SEMANTIC") is { Length: > 0 } stages
                && stages.Split(',', StringSplitOptions.TrimEntries).Contains("inductions"))
            {
                Console.Error.WriteLine($"[semantic-dump inductions]\n{SemanticDump.Render(method)}");
            }

            var precise = PreciseAccessFolding.Apply(method, _fieldLookup);
            if (precise.Folded > 0)
            {
                method = DeadLocalElimination.Apply(precise.Method).Method;
            }

            // 统一 SSA / 语义联立不动点引擎（Phase 2C）：
            // 在单一单调不动点内协同求解：线性地址与动态 alloca 链提升、FGS 指针实参字节精确槽提升、
            // 调用结果寄存器/第二字返回绑定、以及位切片寄存器格（load.compound_part 标量归约、Nullable 位切片、
            // 寄存器值构造/移位/字段投影/首字投影）。
            method = Semantics.JointSolver.UnifiedJointSolver.Solve(
                method,
                _fieldLookup,
                _abi,
                memorySsa,
                includeFirstWord: true,
                finalizeLateReturns: false).Method;
        }

        // 两头都已是同一种值类型左值、长度正好是它体积的 memcpy 是赋值（只看这一句自己，放在末尾做一遍即完备）。
        method = AccessPathFolding.NormalizeValueBlockCopies(method, _fieldLookup);

        // 入口栈上的读（地址的线性形是入口 sp + c，c ≥ 0）按 AAPCS64 的排布落到栈传形参上：旧层按写法认剩下的。
        var stackArguments = OriginStackArgumentLanding.Apply(method, _fieldLookup);
        if (stackArguments.Landed > 0)
        {
            method = DeadLocalElimination.Apply(stackArguments.Method).Method;
        }

        // 浮点位置（赋值目标、形参、返回、浮点运算的另一侧）上的裸整数常量是 fmov / dup 按位搬进来的位串：
        // 签名、字段到这里都已解出，按位置定成 float / double，发射端写 IEEE 字面量。32 位位置上的 double 常量（d 寄存器清零）定成 float。
        method = FloatContextConstantTyping.Apply(method, _abi).Method;

        // 值类型位置（返回、按值形参、值类型局部）上的裸整数常量是那颗值的字节像（AAPCS64 单寄存器复合类型）：按布局解成 new T { … }。
        method = ValueContextConstantTyping.Apply(method, _fieldLookup).Method;

        // 布局相同的两种结构体之间的整颗搬运是被内联的构造：逐字段写回。
        method = ValueReinterpretFolding.Apply(method, _fieldLookup, _fieldLookup as IConstructorSignatureLookup);
        method = GenericReceiverSignatureTyping.RestoreDeclaredObjectReturns(method, _fieldLookup as IMethodReturnTypeLookup);
        method = ReceiverDowncastFolding.Apply(method, _fieldLookup);
        // 按字段打包出来的值类型只在 T 有这个元数的构造函数时才能写成位置实参，否则是对象初始化器。
        method = FieldwiseValueConstruction.Apply(method, _fieldLookup, _fieldLookup as IConstructorSignatureLookup).Method;
        // 模板是构造函数走完这一整趟的样子（一次搬 8 字节的常量已按字段拆开）：调用方里内联进来的无参构造体到这里才写成一样的字段写。
        method = CalleeOutliningFolding.DropInlinedConstructors(method, _callees);

        // 终态联立求解收尾：捕获上述常数/构造/入栈实参暴露出的剩余调用结果寄存器、第二返回字与位切片，并清理终态未知返回标记。
        method = Semantics.JointSolver.UnifiedJointSolver.Solve(
            method,
            _fieldLookup,
            _abi,
            memorySsa,
            includeFirstWord: false,
            finalizeLateReturns: true).Method;

        // 全部托管字段 / 归纳指针 / 帧前递 / 寄存器值构造 / 值重解释收完之后，再收剩余的非托管位重解释与裸非托管指针访存，
        // 避免提前抢走 InductionPointerFolding / RegisterValueConstructionFolding / Span 构造的输入。
        method = RawValueReinterpretationFolding.Apply(method, _fieldLookup);
        method = ArrayDataPointerFolding.LowerLocAlloc(method, out var locAllocFolded);
        if (locAllocFolded > 0)
        {
            method = DeadLocalElimination.Apply(method).Method;
        }

        method = ArrayDataPointerFolding.Apply(method, _fieldLookup);
        method = UnmanagedPointerTyping.Apply(method, _fieldLookup);
        method = ArrayDataPointerFolding.LowerUnmanagedMemoryAccesses(method, _fieldLookup);
        method = ArrayDataPointerFolding.LowerDynamicBlockMemoryCalls(method, out _);
        method = ConcurrencyAndPInvokeFolding.Apply(method, out _, _fieldLookup, _fieldLookup as IMethodDeclarationLookup);

        cancellationToken.ThrowIfCancellationRequested();
        GuardExpressionDepth("z1_analysed", method);
        TraceStage("z1_analysed", method);
        return ResidueCensus.Report(method);
    }

    private SemanticMethod LowerCore(
        SsaMethod ssa,
        MethodAnalysisRequest request,
        CancellationToken cancellationToken)
    {
        ArgumentNullException.ThrowIfNull(ssa);
        cancellationToken.ThrowIfCancellationRequested();
        var address = request.EntryAddress;
        var trace = Environment.GetEnvironmentVariable("IL2CPP_TRACE_PHASES") == "1";
        // IL2CPP_TRACE_LOCAL=<局部号>：每个阶段之后打印该局部当前的类型，用来定位
        // 哪一趟把寄存器定错了型（整数游标被改成 float 之类）。
        var tracedLocal = int.TryParse(
            Environment.GetEnvironmentVariable("IL2CPP_TRACE_LOCAL"),
            out var tracedId)
            ? tracedId
            : (int?)null;
        SemanticMethod? latest = null;
        var clock = Stopwatch.StartNew();
        // IL2CPP_TRACE_SEMANTIC=<阶段名[,阶段名…]|all>：在这些 Trace 点把整份语义 IR 打到 stderr，
        // 用来看某一趟之前 / 之后语句长什么样（IL2CPP_TRACE_LOCAL 只报一个局部）。
        var dumpStage = Environment.GetEnvironmentVariable("IL2CPP_TRACE_SEMANTIC");
        var dumpStages = dumpStage is { Length: > 0 }
            ? dumpStage.Split(',', StringSplitOptions.RemoveEmptyEntries | StringSplitOptions.TrimEntries).ToHashSet(StringComparer.Ordinal)
            : null;
        // IL2CPP_TRACE_DEFUSE=1：每个 Trace 点之后检查定义-使用一致性，报出哪一趟新引入了「被读却从未被定义」的局部。
        var traceDefUse = Environment.GetEnvironmentVariable("IL2CPP_TRACE_DEFUSE") == "1";
        HashSet<int>? undefinedBefore = null;
        // IL2CPP_TRACE_MOVEDREADS=1：每个 Trace 点之后查哪一趟把读内存的节点抄 / 搬过了可能写那块内存的语句（MovedReadAudit）。
        var movedReads = Environment.GetEnvironmentVariable("IL2CPP_TRACE_MOVEDREADS") == "1" ? new MovedReadAudit() : null;
        string? renderedBefore = null;
        // IL2CPP_TRACE_CALLSIG=子串：每个 Trace 点打印文本含这个子串的具名调用 / 构造的形参类型（形参类型不在 dump 里，查是哪一趟换了重载 / 签名）。
        var callSignature = Environment.GetEnvironmentVariable("IL2CPP_TRACE_CALLSIG") is { Length: > 0 } signatureFilter ? signatureFilter : null;
        var lastSignatures = new Dictionary<string, string>(StringComparer.Ordinal);
        void Trace(string name, SemanticMethod? current = null)
        {
            // 每趟之后看一眼取消令牌：导出给单个方法设了时间预算，几千语句的病态方法要在趟间停下来。
            cancellationToken.ThrowIfCancellationRequested();
            if (callSignature is not null && current is not null)
            {
                var index = 0;
                foreach (var node in current.Blocks.SelectMany(block => block.Statements).SelectMany(SemanticExpressionWalk.All))
                {
                    if (node is not (SemanticExpression.Call or SemanticExpression.NewObject))
                    {
                        continue;
                    }

                    var text = SemanticDump.Expression(node);
                    if (!text.Contains(callSignature, StringComparison.Ordinal))
                    {
                        continue;
                    }

                    var types = node switch
                    {
                        SemanticExpression.Call call => call.ParameterTypes,
                        SemanticExpression.NewObject created => created.ParameterTypes,
                        _ => default
                    };
                    var signature = types.IsDefault ? "（无形参类型）" : string.Join(", ", types.Select(SemanticDump.Type));
                    var key = $"#{index++}";
                    if (!lastSignatures.TryGetValue(key, out var previous) || previous != signature)
                    {
                        lastSignatures[key] = signature;
                        Console.Error.WriteLine($"[callsig {name}] {key} ({signature}) :: {(text.Length > 200 ? text[..200] : text)}");
                    }
                }
            }

            if (StageHits.Enabled && current is not null)
            {
                var rendered = SemanticDump.Render(current);
                StageHits.Note(name, renderedBefore is not null && rendered != renderedBefore);
                renderedBefore = rendered;
            }

            latest = current ?? latest;
            if (traceDefUse && current is not null)
            {
                var undefined = SemanticDefUse.UndefinedReads(current);
                if (undefinedBefore is not null)
                {
                    var introduced = undefined.Except(undefinedBefore).Order().ToArray();
                    if (introduced.Length > 0)
                    {
                        Console.Error.WriteLine(
                            $"[defuse] {current.Method} stage={name} introduced=[{string.Join(",", introduced.Take(8))}]");
                    }
                }

                undefinedBefore = undefined;
            }

            if (movedReads is not null && current is not null)
            {
                foreach (var finding in movedReads.Check(name, current))
                {
                    Console.Error.WriteLine(finding);
                }
            }
            if (dumpStages is not null && latest is not null
                && (dumpStages.Contains("all") || dumpStages.Contains(name)))
            {
                Console.Error.WriteLine($"[semantic-dump {name}]\n{SemanticDump.Render(latest)}");
            }

            if (current is not null)
            {
                GuardExpressionDepth(name, current);
            }

            if (tracedLocal is { } id && latest is not null)
            {
                var statements = latest.Blocks.SelectMany(block => block.Statements).ToArray();
                var type = statements
                    .SelectMany(SemanticExpressionWalk.All)
                    .OfType<SemanticExpression.Local>()
                    .FirstOrDefault(local => local.Id == id)?.Type;
                var definitions = statements
                    .OfType<SemanticStatement.Assign>()
                    .Where(assign => assign.Target is SemanticExpression.Local local && local.Id == id)
                    .Select(assign => string.Join(
                        " ",
                        SemanticExpressionWalk.All(assign.Value).Select(item => item switch
                        {
                            SemanticExpression.Field field => "Field:" + field.Key.Name,
                            SemanticExpression.Call call => "Call:" + call.DisplayName,
                            SemanticExpression.RuntimeIntrinsic intrinsic => "Intrinsic:" + intrinsic.Name,
                            SemanticExpression.Local local => "Local#" + local.Id,
                            SemanticExpression.Constant constant => "Const=" + constant.Value,
                            _ => item.GetType().Name
                        })));
                Console.Error.WriteLine(
                    $"[semantic {name}] local#{id} : {(type is null ? "-" : SemanticDump.Type(type))} = {string.Join(" | ", definitions)}");
            }

            if (!trace)
            {
                return;
            }

            Console.Error.WriteLine(
                $"[semantic {name} 0x{address:X}] {clock.ElapsedMilliseconds}ms");
            Console.Error.Flush();
            clock.Restart();
        }

        // 先删死局部：调用破坏 caller-saved 的占位、序言尾声里的 callee-saved 存取，
        // 都是 ABI 的账而非程序语义，去掉之后剩下的才值得往表达式里折。占位经 φ 汇合后
        // 会伪装成"有定义"的局部，得先把这条传播链剪掉，死局部才认得出它们。
        var raw = _lowerer.Lower(ssa);
        if (trace)
        {
            Console.Error.WriteLine(
                $"[semantic lower 0x{address:X}] {clock.ElapsedMilliseconds}ms blocks={raw.Blocks.Count}");
            Console.Error.Flush();
            clock.Restart();
        }

        // IL2CPP_TRACE_SEMANTIC=lowered：降层刚出来、还没剪 ABI 占位的 IR。
        Trace("lowered", raw);
        // 由来源引擎驱动的落地：语句与指令还一一对应时，引擎说得清地址的内存写按字节区间落到存储上（目前是静态存储块上的清零）。
        raw = OriginMaterialization.Apply(raw, _fieldLookup as IInstanceFieldLookup);
        // 调用时 sp 已经挪到运行期栈块之下的栈传实参（完全共享泛型里八个以上实参的调用）：按引擎的事实把占位填上。
        raw = OriginOutgoingArgumentLanding.Apply(raw).Method;
        // 溢出到帧上再读回的值换成存进去的那颗局部（提升不了的帧：有 alloca 的方法、带栈保护的、取过地址的）。
        if (Environment.GetEnvironmentVariable("IL2CPP_NO_RELOAD_LANDING") != "1")
        {
            raw = OriginSpillReloadLanding.Apply(raw).Method;
        }

        // 拼在一颗寄存器里的几颗标量（一条宽指令一起写下去的相邻字段）按存储落在哪几个字段上拆开（寄存器字节模型的第一块）。
        if (Environment.GetEnvironmentVariable("IL2CPP_NO_PIECE_LANDING") != "1")
        {
            raw = OriginRegisterPieceLanding.Apply(raw, _fieldLookup as IInstanceFieldLookup, _constants).Method;
        }

        Trace("originLanded", raw);
        raw = FloatBitViewFolding.Apply(raw, _fieldLookup as IMethodDeclarationLookup);
        raw = LaneReversalFolding.Apply(raw, _fieldLookup);
        // 泛型实例上的调用先按接收者的静态类型代换签名：`e = dict.GetEnumerator()` 的 e 带上实参，后面的字段绑定按闭合布局算
        // （Dictionary<int, X>.Enumerator 的 _current 占 16 字节，开放定义表里只算 8，读 _current.value 会落到 _getEnumeratorRetType）。
        var pruned = AbiPlaceholderPruning.Apply(GenericReceiverSignatureTyping.CorrectRecordedInstances(raw, _fieldLookup as IMethodReturnTypeLookup)).Method;
        // 出 SSA 时 φ 合并进同一个局部的几段无关寿命（同一个寄存器先后装 int 和数组）：赶在类型求解之前
        // 按到达定义拆成各自的局部。与结构化阶段是同一个 web 分析，那时类型早已按合并后的变量定好，
        // 拆开也只能沿用混出来的类型。先删死局部：抄进没人读的 φ 变量的那些拷贝也算「读」，
        // 会把本来不相干的几段连成一个 web。
        pruned = DeadLocalElimination.Apply(pruned).Method;
        pruned = WritebackFolding.RebaseAccesses(pruned);
        pruned = Structuring.LocalWebSplitting.Apply(
            pruned,
            Structuring.ControlFlowGraph.Build(pruned, jumpTables is null ? null : new Structuring.JumpTableSwitchProvider(jumpTables)),
            dropDeadPureDefinitions: true);
        // 同一个 v 寄存器在一条路上装整颗 HFA 返回值（按首 lane 代表整颗）、另一条路上只装一个分量：拆成整值局部加首个分量。
        pruned = HfaCarrierPhiSplitting.Apply(pruned, _abi, _fieldLookup).Method;
        // 下标存在高 32 位（`v = i << 32`，取元素时 `v >> 30` 一次做完符号扩展和乘 4）：整族搬回下标本身，后面的数组寻址才看得见下标。
        pruned = UpperHalfIndexFolding.Apply(pruned).Method;
        // x0:x1 两寄存器值经汇合（一条路是调用返回的整颗值、另一条路两个都清零）：两条 lane 的汇合并成一颗整值的汇合。
        pruned = RegisterPairPhiMerging.Apply(pruned).Method;
        // 拆出来的各段沿用合并时的类型标注：只剩非零整数常量赋值的那段不可能是托管引用。
        pruned = ConstantReferenceRetyping.Apply(pruned).Method;
        // 循环前和回边上各物化一次的同一个立即数：每次赋值都是它，读就是它。
        pruned = UniformConstantLocals.Apply(pruned).Method;
        // 地址算好之后、访存之前排进来的计数器步进（`p = &a[i]; i++; *p = v`）：访存提回步进之前，
        // 后面按定义看穿地址的各趟在访存处读到的还是这一圈的 i。
        pruned = ShadowedStoreNarrowing.Apply(MemoryAccessHoisting.Apply(pruned).Method);
        // 帧地址按 16 对齐，clang 拿 `orr x, x, #4` 当加法取帧上的字段地址：赶在帧上的前递和槽恢复之前换回加法。
        pruned = AlignedFrameOrFolding.Apply(pruned).Method;
        // 位移装不进一条访存指令时基址是「栈指针 ± 常数」的派生地址：并进位移，帧上各趟只见 (栈指针, 位移) 一种写法。
        pruned = FrameOperandCanonicalization.Apply(pruned).Method;
        // 成对读只剩一条 lane 在用（尾声 `ldp x30, x0, [sp, #0x10]` 的 x30 那路是 ABI 的账、已删）：换成那一条的窄读。
        pruned = SoleLaneLoadNarrowing.Apply(pruned).Method;
        // 一颗 8 字节值两条路上拆成两半、汇合后 `(x & LOW) | y` 拼回去：就是 x。
        pruned = RegisterHalvesMerging.Apply(pruned).Method;
        Trace("webs", pruned);
        // NEON 并进一条 d / q 寄存器按 lane 算的几个 float（Bounds.Encapsulate 的 x、y）：拆成每 lane 一个标量局部，
        // 后面各趟按标量收，不再把整颗寄存器当 double、或按 8 字节一段前递丢掉 lane。
        if (Engine("lanes"))
        {
            pruned = SimdByteShuffleFolding.Apply(VectorPairLoadSplitting.Apply(pruned), _fieldLookup);
            // 先把 4 字节与 8 字节插入混着拼的向量统一成 4 字节 lane：逐 lane 标量化按 4 字节数下标。
            pruned = MixedWidthLaneInsertSplitting.Apply(pruned).Method;
            pruned = PackedLaneScalarization.Apply(pruned, _fieldLookup).Method;
        }

        Trace("lanes", pruned);
        // 本方法自己读过的最低帧位移：趁帧读都还在时量（之后一趟趟被换成写进去的值），栈槽转发按它定出参区的上界。
        var ownFrameReads = StackSlotForwarding.OwnFrameReadFloors(pruned);
        // out / ref 基元形参经指针的整宽读写就是变量本身，不是 `x.m_value`。
        pruned = PrimitiveValueFieldFolding.Apply(pruned);
        // 槽地址上的零偏移读收成槽值，后面所有趟看到的 klass / MethodInfo* 都是同一种写法。
        // 要在剪掉 ABI 占位之后：callee-saved 寄存器里的槽地址经循环 φ 抄写时，占位输入会让拷贝链断掉。
        if (EnginesEnabled)
        {
            if (Engine("slot"))
            {
                pruned = MetadataSlotDerefFolding.Apply(pruned).Method;
            }

            // 引擎三：运行时结构来源推断。klass / MethodInfo / 类型句柄 / 静态字段不管经哪条链取到，
            // 都换成降层的标准写法，后面按形状认 il2cpp 惯用法的各趟看到的是同一种写法。
            // vtable 槽这里不解（不给虚表解析器）：虚调用识别要看原始的 VirtualInvokeData 一对读——
            // blr 的 methodPtr 和 +8 上那颗隐藏的 MethodInfo*；先把后者写成 metadata.method，
            // 隐藏实参就认不出来，会被当成用户实参。没认成虚调用的（ldvirtftn 建委托）留给 Analyse 那一趟。
            if (Engine("runtime"))
            {
                pruned = RuntimeStructureFolding.Apply(
                    pruned,
                    _fieldLookup as IRuntimeStructureFacts,
                    _fieldLookup as IStaticFieldLookup).Method;
            }

            // 引擎四：栈帧逐字节的到达定义。经栈中转的读换成原来那颗值，经栈拷贝的写按来源拆开。
            if (Engine("framebytes"))
            {
                // 先选地址再读（`a ?? b` 把 Nullable 抄到栈上再选地址）：读先拆进两臂，帧地址不再经 select 「交出去」。
                pruned = ConditionalAddressLoadFolding.Apply(PhiAddressLoadSplitting.Apply(pruned, frameOnly: true).Method, frameOnly: true).Method;
                // 单块内条件地址写（`csel(c, &a, &b)` / 对齐 `orr(sp+K, c ? 0 : 4)`）：赶在 FrameCopyPropagation 前拆回两臂，
                // 让逐字节前递看得见每条臂上精确的栈槽写入，既不把写前旧值穿透转发过循环，也不把整片帧状态盲目清空。
                pruned = SelectAddressSplitting.Apply(pruned).Method;
                pruned = FrameCopyPropagation.Apply(pruned, _fieldLookup, jumpTables: jumpTables).Method;
                // 栈传实参的占位按调用前写进出参区的值填上（那几次写留到这里还活着）。
                pruned = StackArgumentBinding.Apply(pruned, _fieldLookup).Method;
                // 运行时结构的指针也会溢出到帧上再读回（寄存器不够时 `&method->klass` 存在帧里，每次用 RGCTX 前重读）：读换回原值之后
                // 再推一遍，那些经帧中转的 klass / rgctx 链才有根。留到后面的话，类 RGCTX 表第 39 项起的位移正好落进 vtable 的范围，
                // 虚调用识别先把 `rgctx_data[39]` 当成 `vtable[0]`（`awaiter.SourceOnCompleted(…)` 成了 `action.Equals(awaiter)`）。
                if (Engine("runtime"))
                {
                    pruned = RuntimeStructureFolding.Apply(
                        pruned,
                        _fieldLookup as IRuntimeStructureFacts,
                        _fieldLookup as IStaticFieldLookup).Method;
                }
            }

            // 隐藏的 MethodInfo* 经栈传的调用（八个整型寄存器被 this 和形参占满）：这次调用是哪个实例由出参区那一格的值定。
            // 那颗值多半是 RGCTX 里读出来的，链子经帧中转的到这里才有根、才认得成方法 usage。
            pruned = StackArgumentBinding.BindStackPassedInstances(pruned).Method;

            // 引擎二：局部引用类型按定义求解，后面所有趟按同一份类型事实工作。
            if (Engine("solver"))
            {
                // 早期不用 catch 异常事实：落地点识别要先按无类型局部收掉 rethrow 残渣。
                pruned = LocalTypeSolver.Apply(pruned, _fieldLookup, useCatchFact: false).Method;
            }
        }
        Trace("abi", pruned);
        // 全程序 helper 识别钉下的操作先按语义处理（懒初始化的结果就是槽里的常量、类初始化删掉），
        // 剩下按形状认的趟才不会把它们当成分配去猜。
        var boundHelpers = BoundHelperFolding.ApplyEarly(pruned, _fieldLookup).Method;
        Trace("boundHelpers", boundHelpers);
        var lowered = DeadLocalElimination.Apply(boundHelpers).Method;
        // 汇合块里对 φ 地址的一次读（clang 下沉的公共 ldr）搬回各前驱，各读各的字段 / 静态字段。
        // 选择器降级留到后段 AddressPhiLoadFolding / LockstepAddressRebasing 之后再做，避免过早抢占循环游标与同位移引用地址 φ。
        lowered = PhiAddressLoadSplitting.Apply(lowered, frameOnly: false, allowSelectorDemotion: false).Method;
        // 同一种下沉也发生在写和调用上（共用的 strh / op_Implicit(φ)）：复制回各来路块，各写各的元素、各传各的帧槽。
        lowered = PhiAddressUseSplitting.Apply(lowered, _fieldLookup, jumpTables).Method;
        // 汇合处共用的整块拷贝拆回各来路之后，各路的源地址才是单一来源：帧上快照的转发与静态 / 形参存储的落地再做一遍（已经落过的不动）。
        lowered = OriginMaterialization.Apply(lowered, _fieldLookup as IInstanceFieldLookup);
        Trace("dce1", lowered);
        // 枚举 ToString 的 fake box 在这一趟还是
        // store.unknown(值, 槽, 16) + store.compound(klass, -1, 槽)。
        // 再晚字段折叠会把值那次写入收掉，调用就留在头局部上。
        var boxedEarly = BoxedInstanceCallFolding.Apply(lowered);
        Trace("boxedEarly", boxedEarly.Method);

        // 逐 SSA 值一行的流水账在这里合回表达式；名字已在 lowering 里解析完，
        // 折叠出来的是可读的形状而不是更长的一行。
        var substitutedRaw = SingleUseForwardSubstitution.Apply(boxedEarly.Method).Method;
        // ldp x0,x1 搬进来的 9–16 字节值类型实参：lane 0 就是整颗值。要赶在字段折叠
        // 之前，否则 load.compound_part(v, 0) 会被当成偏移 0 的 4 字节字段。
        var substituted = RegisterLaneArgumentFolding.Apply(substitutedRaw, _abi).Method;
        Trace("substitute", substituted);

        // rodata 字面量要尽早收成常量：后面的条件折叠、字段配对都要看见 0.15f 而不是
        // load.unknown(页, 位移)。
        // 降层已经按用法定下的字面量在这一次调用里也算「读过常量池」：它们本来是这一趟折的。
        var pooledRaw = ConstantPoolFolding.Apply(substituted, _constants, _abi, _fieldLookup, accountLoweredLiterals: true);
        // 调用结果的 φ 拷贝（`x1 = x0#N`）按 SSA 整方法改名，让后面的空检查 / 类初始化
        // 守卫折叠直接看到 x0#N；ConstantPool 不再把调用抄进拷贝点。
        var pooled = IdentityCopyFolding.Apply(pooledRaw.Method);
        pooled = pooled with { Method = FrameRootCopies.Restore(pooled.Method) };
        Trace("pooled", pooled.Method);

        // 比较与分支合回一个关系运算：要等表达式折叠完，NZCV 的定义才在使用点可见。
        // 整数比较 / 测位读的浮点是它的位型：要在比较合回关系运算之前标出来，那之后整数比较与浮点比较就分不开了。
        var folded = GuardedSelectFolding.FlattenWritebackOffsets(GuardedSelectFolding.Apply(ConditionCodeFolding.Apply(FloatBitPatternFolding.MarkBitReads(pooled.Method, _abi)).Method));
        folded = FloatBitPatternFolding.Apply(folded, _fieldLookup as IMethodDeclarationLookup, spellLeftovers: false).Method;
        // 栈保护是插桩：比较合回关系运算之后就能认，拆得越早，后面按直线段 / 汇合认形状的趟越不被它的失败边隔断。
        folded = FrameVariableRecovery.RemoveStackProtector(folded);
        // 单块内条件地址选择（`csel(c, &a.f, &b.g)` / 对齐 `orr(sp+K, c ? 0 : 4)`）：必须在早趟 StackSlotForwarding 之前拆开，
        // 否则转发看不到经条件地址写进栈槽的修改（如循环里 `vector2[i] = v`），会把循环前的初值直接穿透转发到循环后的读（静默错码）。
        folded = SelectAddressSplitting.Apply(folded).Method;
        Trace("conditions", folded);

        // 稠密 switch 的只读常量表：越界检查已经是 `e > N`，表基址是常量。
        var tables = ConstantLookupFolding.Apply(folded, _constants, _fieldLookup as IUsageAddressLookup, jumpTables);

        // 元数据序言 / Class::Init 会整段删掉跨 helper 的 callee-saved 溅写。
        // 那些 ldp 往往已经代入到汇合块，变成 load.compound(sp) / compound_part(sp, i)，
        // 必须先按槽转发，否则删序言之后只剩对空栈槽的 lane 读取。
        // 结构体的宽搬运要在这之前按类型切开：转发会把帧上的读代成别处的寄存器，一条搬运链就断成几截了。
        // 先把「拼进一个寄存器再拆开写」的写换回提供那几个字节的局部（StoreDemandedBytesFolding），拆开写的整颗拷贝才认得出。
        var wideCopies = FrameVariableRecovery.ApplyWideCopies(StoreDemandedBytesFolding.Apply(SimdExtLaneFolding.Apply(SinCosOutPointerLowering.Apply(tables.Method))), _fieldLookup);
        Trace("wideCopies", wideCopies);
        // 被 finally lambda 按引用捕获的 this / MethodInfo：读回来的就是形参。要在第一次按槽转发、解 RGCTX 之前。
        var capturedArguments = FrameAddressSlotFolding.ForwardCapturedArguments(wideCopies, _fieldLookup).Method;
        Trace("capturedArguments", capturedArguments);
        var spilledEarly = StackSlotForwarding.Apply(capturedArguments, _fieldLookup, ownReadFloors: ownFrameReads);
        Trace("forwardedEarly", spilledEarly.Method);
        // 按槽转发之后，经帧格 / callee-saved 寄存器中转的运行时结构指针（`&method->rgctx_data` 溢出到帧上、每次用表项前重读）才接回原值：
        // 再推一遍。要赶在第一次虚调用识别之前——方法 RGCTX 表第 39 项起的位移落在 vtable 的范围里，没解开的表项读会被当成
        // 虚表槽（UniTask.WhenAll<T1…T7>：`task5.GetAwaiter()` 成了 `task5.Finalize()`）。
        if (Engine("runtime"))
        {
            spilledEarly = spilledEarly with
            {
                Method = RuntimeStructureFolding.Apply(
                    spilledEarly.Method,
                    _fieldLookup as IRuntimeStructureFacts,
                    _fieldLookup as IStaticFieldLookup).Method
            };
        }

        Trace("spilledEarly", spilledEarly.Method);


        // 内联的接口查找快路径（interface_offsets_count 判零、逐项扫 interfaceOffsets）整段就是慢路径那次 helper 调用：判零分支接到慢路径。
        // 要在类初始化守卫之前认：判零那一下也是「测 load(p, 偏移) 是不是 0、冷侧只有拷贝」，守卫折叠会把它折向扫描那侧。
        var interfaceFastPaths = InterfaceLookupFastPathFolding.Apply(spilledEarly.Method, _fieldLookup as IStaticFieldLookup);
        // 每次静态成员访问前的类初始化守卫，同样是运行期簿记。
        var ready = ClassInitGuardFolding.Apply(interfaceFastPaths.Method);
        Trace("ready", ready.Method);
        // clang 把 `c ? a.f : b.g` 合成「各臂算地址、汇合后读一次」：拆回各臂各读一次，字段折叠才落得到字段上。
        var addressPhisRaw = AddressPhiLoadFolding.Apply(
            RuntimeHelperCallFolding.RectangularAllocations(ready.Method),
            (_fieldLookup as IStaticFieldLookup)?.StaticFieldsDisplacement,
            _fieldLookup);
        // 读拆回各臂之后，经同一个 φ 地址的写还留在汇合后面（`*p = op(*p)`：各臂取字段地址，汇合后读、算、写回）：照样搬回各臂，
        // 各写各的字段。留着的话 φ 写不到任何一个字段上，后面被当成对一份拷贝的写删掉。
        var addressUses = PhiAddressUseSplitting.Apply(addressPhisRaw.Method, _fieldLookup, jumpTables);
        // 同一类：两条臂各取一个 vtable 槽、汇合后 blr 一次的虚调用拆回各臂，虚分派才认得出槽。
        // 经栈传的隐藏 MethodInfo* 到这里还认不出实例的不再等：挂在调用上的值和位移只活到这一趟之前。
        var sunkCalls = SunkCallSplitting.Apply(
            StackArgumentBinding.BindStackPassedInstances(addressUses.Method, last: true).Method,
            _fieldLookup as IMethodReturnTypeLookup);
        // 调用挪回各臂之后，汇合时共用的接收者寄存器（φ 局部）在各臂上成了互不相干的几段：再拆一次 web，每段单定义，
        // 虚分派按各自的定义认接收者类型（合并的局部只剩公共基类，槽在基类上查不到）。
        var sunkWebs = sunkCalls.Split + addressUses.Split == 0
            ? sunkCalls.Method
            : SplitWebTyping.Apply(
                sunkCalls.Method,
                Structuring.LocalWebSplitting.Apply(
                    sunkCalls.Method,
                    Structuring.ControlFlowGraph.Build(sunkCalls.Method, jumpTables is null ? null : new Structuring.JumpTableSwitchProvider(jumpTables)),
                    dropDeadPureDefinitions: true),
                _fieldLookup);
        // 同一类：几条臂的接口派发慢路径并成一次 GetInterfaceInvokeDataFromVTable(obj, itf, φ 槽号)，按槽号的常数来路拆开。
        var slotSplits = InterfaceSlotPhiSplitting.Apply(TypedTailDuplication.Apply(sunkWebs, _fieldLookup));
        // 拆开的各份里，接收者 / 接口 klass 还是各臂汇合前共用的局部（每条臂各赋一次）：和 SunkCallSplitting 之后一样再拆一次 web，
        // 每份按自己那条臂的定义认（Newtonsoft CollectionWrapper.Count：`_genericCollection` 与 `_list` 两次接口调用共用的尾巴）。
        var addressPhis = slotSplits.Split == 0
            ? slotSplits
            : slotSplits with
            {
                Method = SplitWebTyping.Apply(
                    slotSplits.Method,
                    Structuring.LocalWebSplitting.Apply(
                        slotSplits.Method,
                        Structuring.ControlFlowGraph.Build(slotSplits.Method, jumpTables is null ? null : new Structuring.JumpTableSwitchProvider(jumpTables)),
                        dropDeadPureDefinitions: true),
                    _fieldLookup)
            };
        // 签名相同的几个 extern 方法（icall）的尾巴被 clang 并成一次 `br`、刚拆回各臂：目标现在是各臂自己的那颗本机函数指针。
        // 趁实参的寄存器标注还在（后面去隐藏实参的几趟会改实参表）把调用认回去。
        if (Engine("runtime") && RuntimeStructureFolding.HasInternalCallPointers(addressPhis.Method))
        {
            addressPhis = addressPhis with
            {
                Method = RuntimeStructureFolding.Apply(
                    addressPhis.Method,
                    _fieldLookup as IRuntimeStructureFacts,
                    _fieldLookup as IStaticFieldLookup).Method
            };
        }

        Trace("addressPhis", addressPhis.Method);
        var emptiedEarly = ArrayEmptyFolding.Apply(
            addressPhis.Method,
            _fieldLookup as IStaticFieldLookup);

        // LTO 死实参消除留下的接收者：显示类 lambda 里 `x8 = this.<>4__this; cbz x8; b Outer.M`，x0 还是显示类。
        // 要趁编译器留下的空检查还在（它就是那次真正的接收者读）先换一遍；末尾类型稳定后还会再跑一遍。
        var receiversEarly = DeadReceiverFolding.Apply(emptiedEarly.Method, _fieldLookup, nullChecksIntact: true);

        // 空引用检查与越界检查折进 a.b / arr[i]：条件得先折成关系运算才认得出形状。
        // 密封类的 klass 比较要先在这里折：下一趟也认它，但只删检查，`(T)x` 这个转换连同类型就都丢了，x 上的字段读全留成访存。
        var sealedCasts = CastclassCheckFolding.Apply(receiversEarly.Method, _fieldLookup as IStaticFieldLookup);
        var elidedChecks = ImplicitCheckFolding.Apply(sealedCasts.Method);
        // 内联的 CastclassClass：继承深度 / 继承槽测试失败就 RaiseInvalidCastException(x, T)。源码只是 (T)x。
        var elided = CastclassCheckFolding.Apply(elidedChecks.Method, _fieldLookup as IStaticFieldLookup);
        Trace("elide", elided.Method);

        // 虚/接口方法分发的内联代码折回一次方法调用。要等空检查剥离、表达式折叠都跑过，
        // receiver 才稳定成局部、slot 常量才在使用点可见；折叠会删掉整段 slot 计算子图
        // （含 interfaceOffsets 循环），因此后面必须再走死局部清理把临时值收掉。
        var pendingCallArguments = ResolvedCallWebSplitting.PendingArguments(elided.Method);
        var dispatched = VirtualDispatchFolding.Apply(GenericVirtualLookupNormalization.Apply(elided.Method), _dispatchResolver, _abi);
        // 调用有了名字和返回类型：拆开的 web 里只装整数调用结果、却还沿用合并时引用标注的局部降回整数。
        dispatched = dispatched with { Method = ConstantReferenceRetyping.Apply(dispatched.Method).Method };
        // 折掉的派发子图留下的临时值（接口慢路径 helper 的 itf 实参、klass 读）马上收掉：下面的 finally 识别看到的 Dispose 块里不能多出这几句。
        // 接口快路径折掉之后留下的 klass / interface_offsets_count 读没人用了：在这里清掉，后面 finally 的形状才认得出。
        // 只在确实折过快路径的方法上清 —— 这一刻别处看着死的赋值（建帧的 sp、循环上界的零扩展）后面的帧恢复和计数器还原还要用
        // （g3 SplineParser.Transformation.Apply 的游标循环少了 size 那一片）。
        var undefinedArguments = MethodInfoCallFolding.FoldUndefinedArguments(dispatched.Method);
        dispatched = dispatched with
        {
            Method = interfaceFastPaths.Folded > 0
                ? ThrowFreeBlockEdges.Apply(DeadLocalElimination.Apply(undefinedArguments).Method)
                : ThrowFreeBlockEdges.Apply(undefinedArguments)
        };
        Trace("dispatch1", dispatched.Method);

        // 委托 Invoke 的内联 blr：三个字段偏移来自画像，对得上才折成 handler.Invoke(args)。
        var invoked = DelegateInvokeFolding.Apply(
            dispatched.Method, _dispatchResolver, _delegateSignatures, _fieldLookup);

        // 泛型/共享方法的 call.unknown 带着 metadata.method 当隐藏 MethodInfo*。
        // 名字已经落地，这里按签名切掉隐藏实参，折回一次普通调用。
        var named = MethodInfoCallFolding.Apply(
            invoked.Method,
            _dispatchResolver as INamedMethodResolver,
            _abi,
            _fieldLookup as IStaticFieldLookup);
        Trace("named", named.Method);
        // 委托 Invoke、invoker 调用到这里才有名字：接它的局部若与 this 之类的引用并过 web、拆开后还标着引用，按返回整数的调用降回整数
        // （与虚分派之后那次同一个判据：DOTween UlongPlugin.SetFrom 的 `t.getter()` 结果标成 ref UlongPlugin，写成 FromPointer / ToPointer）。
        named = named with { Method = ConstantReferenceRetyping.Apply(named.Method).Method };
        // 目标刚解出来：声明返回 float / double 的调用，v0 就是返回值（AAPCS64），先接上再让构造折叠配实参。
        var namedReturns = CallResultClobberFolding.Apply(named.Method, declaredOnly: true);
        var baseCtors = BaseConstructorFolding.Apply(namedReturns.Method);
        Trace("baseCtors", baseCtors.Method);

        // 共享泛型的 object_new 吃的是 klass->rgctx_data[i]，不是 GOT TypeInfo。
        // 要等 Class::Init 钻石收掉，klass 局部才是单赋值的 method->klass。
        var rgctxTypes = RgctxTypeFolding.Apply(
            baseCtors.Method,
            _fieldLookup as IStaticFieldLookup);
        // 完全共享体的实例字段经 get_instance_field_data_pointer(obj, &klass->fields[i]) 读写，RGCTX 的 klass 一解开就收得成字段：
        // 接收者这才有类型，经它 vtable 槽里 MethodInfo 的 invoker 调虚方法（DOTween DoStartup 的 `t.tweenPlugin.ConvertToStartValue(t, t.getter())`）
        // 才定得了槽——下一趟要在帧变量恢复之前把它折掉。后面几处同一趟照旧收剩下的。
        var rgctxFields = SharedGenericFieldFolding.Apply(rgctxTypes.Method, _fieldLookup);
        // rgctx 里的 MethodInfo 这时才有名字：完全共享的 `mi->invoker_method(mi->methodPointer, mi, this, args, ret)` 要赶在帧变量恢复之前折，
        // 再晚 args 数组那段栈就按第一格的类型收成了一颗局部，读不出后面几格。
        var rgctxNamed = MethodInfoCallFolding.Apply(
            rgctxFields.Method,
            _dispatchResolver as INamedMethodResolver,
            _abi,
            _fieldLookup as IStaticFieldLookup);
        var fakeBoxesDropped = FullySharedValueFolding.DropDeadFakeBoxBuffers(
            rgctxNamed.Method,
            _fieldLookup as IStaticFieldLookup);
        // 双向 FGS 调用方侧解包（Unity 6000.4 md39 默认 FGS）：对非 FGS 调用方，赶在 AllocationCtor / FrameVariableRecovery / StackByRefFolding 前
        // 解包调用 FGS 被调方（List<int>.Add / Func<int,int>.Invoke / ValueTuple.ctor）的值参数栈槽与 il2cppRetVal 返回缓冲；
        // FGS 方法体内部留待 FullySharedValueFolding 先处理 alloca 与 &p 槽，再于晚趟补齐固定槽。
        var fgsCallerEarly = FullySharedGenericAbi.IsFullySharedGenericMethod(fakeBoxesDropped.Method)
            ? new FullySharedCallerFoldingResult(fakeBoxesDropped, 0)
            : FullySharedCallerFolding.Apply(fakeBoxesDropped, _fieldLookup);
        Trace("fgsCallerEarly", fgsCallerEarly.Method);

        // object_new + .ctor 合成 new T(args)。要等 MethodInfo 把 .ctor 的 usage 名留在
        // 调用点上；MethodInfo 自己不折 .ctor，就是留给这里配对。
        var allocated = AllocationCtorFolding.Apply(
            fgsCallerEarly.Method,
            _dispatchResolver as INamedMethodResolver,
            _fieldLookup);
        Trace("allocated", allocated.Method);
        // 方法在运行时才选定的委托 `new D(t, c ? M1 : M2)` 拆成两颗委托的选择：闭包折叠才认得出每一颗是哪个 lambda。
        var delegateChoices = DelegateMethodChoiceSplitting.Apply(allocated.Method);
        // Class::Init 有时被收成 new T()，要等 object_new+.ctor 合成之后再认一次。
        var classReady = ClassInitGuardFolding.Apply(delegateChoices.Method);
        var stackCtors = StackValueTypeCtorFolding.Apply(classReady.Method, _fieldLookup);
        var stackNew = StackAllocatedReturnFolding.Apply(stackCtors.Method);

        // 方法组是 new Action(target, methodPtr, 0)，要等 object_new+.ctor 合成之后
        // 才看得见 NewObject。第一趟 VirtualDispatch 只收得了 blr 的接口调用。
        var grouped = VirtualDispatchFolding.Apply(stackNew.Method, _dispatchResolver, _abi);
        Trace("grouped", grouped.Method);
        // 调用解出签名之后，降层挂在未解调用上的多余「可能实参」去掉了：只经它们的汇合拷贝连起来的几段寿命拆开、各按自己的定义定型，
        // 下面按局部类型取 lane 的各趟才不会把整颗值截成分量（见 ResolvedCallWebSplitting）。
        var resolvedWebs = ResolvedCallWebSplitting.Apply(
            grouped.Method,
            pendingCallArguments,
            method => Structuring.ControlFlowGraph.Build(method, jumpTables is null ? null : new Structuring.JumpTableSwitchProvider(jumpTables)),
            _fieldLookup);

        // HFA 返回值在 lowering 时可能被当成副作用丢掉，接口调用折完才带上 Vector3
        // 类型。这里按声明类型接到随后同类型的占位实参上。
        var connected = HfaReturnUseFolding.Apply(resolvedWebs, _abi, _fieldLookup);
        Trace("x1_hfaReturn", connected.Method);
        // x0/x1 两寄存器值类型：高字 lane 的那条 store 并进整颗写。
        var lanesMerged = RegisterLaneStoreFolding.Apply(connected.Method, _fieldLookup);
        Trace("x2_laneStore", lanesMerged.Method);
        // 标量 float/double 返回走 v0；类型未知时 lowering 按 x0 收，v0 被标成 clobber。
        var clobbered = CallResultClobberFolding.Apply(lanesMerged.Method);
        Trace("x3_clobber", clobbered.Method);
        var packedView = PackedConstructorArgumentView.Apply(clobbered.Method, _fieldLookup as IInstanceFieldLookup);
        Trace("x4a_packedView", packedView);
        var rewrittenConstructed = HfaValuePacking.RewriteConstructed(packedView, _abi, _fieldLookup as IValueTypePartLookup);
        Trace("x4b_hfaConstructed", rewrittenConstructed);
        var constructed = LaneSplatConstruction.Apply(rewrittenConstructed, _abi);
        // HFA 刚把 store 实参收成 .y / .z，立刻按槽转发，避免随后 UnknownLoad
        // 把 stp s1,s0 的内存顺序当成 Vector3 字段顺序。
        Trace("x4_hfaPack", constructed);
        var spilledAfterHfa = StackSlotForwarding.Apply(constructed, _fieldLookup, ownReadFloors: ownFrameReads);
        Trace("x5_slotForward", spilledAfterHfa.Method);
        // 槽转发只认同位移的读：整颗值写进槽、从槽中间按字段读回的那几次读，换成那颗值的字段。
        var interior = StackSlotInteriorForwarding.Apply(spilledAfterHfa.Method, _fieldLookup);
        Trace("spilledAfterHfa", interior);
        // List._size@24 折回 Count。必须先认出接收者是 List（new List、字段类型、
        // 已经折过的 get_Item），不能只凭偏移——数组 Length 也在 24。
        var counted = CollectionCountFolding.Apply(interior, _fieldLookup);
        Trace("counted", counted.Method);
        var added = CollectionAddFolding.Apply(counted.Method, _fieldLookup);
        Trace("added", added.Method);

        // 从未赋值、却拿来碰当前类型实例字段的局部就是 this。要赶在字段读写前面：
        // 地址还是 ptr.add(off, xN) 时，得先换成 this，偏移才能对上宿主布局。
        var thisified = UnassignedEnclosingThisFolding.Apply(added.Method, _fieldLookup);
        Trace("thisified", thisified.Method);

        // 描出去的小原生函数（FinallyHelper 的析构：F + 再抛检查；以及纯浮点数学本地副本）整段并进调用点；地址还是 sp+N，帧恢复照常收。
        var nativeInlined = NativeCalleeInlining.Apply(thisified.Method, _closures, _fieldLookup);
        if (nativeInlined.Folded > 0)
        {
            // 并进来的返回值带着调用点的身份：读那次调用结果寄存器的占位值随即接到它上面。
            nativeInlined = nativeInlined with { Method = CallResultRegisterBinding.Apply(nativeInlined.Method, _abi, _fieldLookup).Method };
        }

        // 帧上的读先问帧模型（机器 SSA 上的到达定义）：读到的正好是一颗入口值（this / 形参 / MethodInfo）的直接落成它——
        // 宿主自己的读按那条读指令的位置，并进来的被调函数体里经捕获指针的读按调用指令的位置。按写法认的各趟只见剩下的。
        nativeInlined = nativeInlined with { Method = OriginFrameReadLanding.Apply(nativeInlined.Method, nativeInlined.InlinedAt).Method };

        Trace("nativeInlined", nativeInlined.Method);
        // FinallyHelper 的 [&] lambda 格子里存的是被捕获局部的地址：经格子的读换成地址本身，
        // 帧恢复才看得见 lockTaken / 锁对象这些局部的直接访问。
        var addressSlots = FrameAddressSlotFolding.Apply(
            nativeInlined.Folded > 0 ? DeadReceiverFolding.Apply(nativeInlined.Method, _fieldLookup).Method : nativeInlined.Method,
            _fieldLookup);
        Trace("addressSlots", addressSlots.Method);
        // 描出去的 finally 清理函数：地址还是 sp+N，表里存的还是局部地址。
        // 帧恢复会把这块栈定成值类型，调用就变成 call.unknown(结构体)。
        var outlinedCleanup = OutlinedCleanupFolding.Apply(
            addressSlots.Method,
            _constants,
            _dispatchResolver as INamedMethodResolver);

        // 栈帧变量恢复：按 sret / byref 形参 / 值类型 this / 整颗读写的证据给帧槽定型，
        // 再把 sp+o 的读写与取址统一改写到有类型的局部上。要赶在所有字段折叠前面。
        // 先由帧模型认「只当过结果缓冲」的那几段帧（每次定义都是经 x8 写结果的调用、读之前到达的全是它们）：提升成一颗返回类型的变量。
        // 按字节、按路径判，调用的返回类型取语义层此刻已解出的；下面按写法收证据的帧变量恢复只见剩下的。
        var resultBuffers = OriginResultBufferPromotion.Apply(outlinedCleanup.Method, _fieldLookup);
        TraceStage("resultBuffers", resultBuffers.Method);
        // 入栈实参先于栈帧变量恢复折回形参：无帧尾调用直接从入口 sp+0 读入参并回写同格出参，
        // 栈帧变量恢复跑在前面会把入口 sp+0 吃成无初值的局部格，后续入栈实参折叠再也看不见那次读。
        var earlyIncoming = IncomingStackArgumentFolding.Apply(resultBuffers.Method, _abi, _fieldLookup).Method;
        var frameVariables = Environment.GetEnvironmentVariable("IL2CPP_DISABLE_FRAME_RECOVERY") == "1"
            ? new FrameVariableRecoveryResult(earlyIncoming, 0)
            : FrameVariableRecovery.Apply(earlyIncoming, _fieldLookup, jumpTables);
        frameVariables = frameVariables with { Method = SpilledThisForwarding.Apply(frameVariables.Method) };
        Trace("frameVariables", frameVariables.Method);
        // 两寄存器值类型实参的 lane 0 来自帧上临时量的成对读（`ldp x2, x3, [sp]` 读回刚构造好的 long?）时，降层那一趟
        // 那块栈还没有类型；帧变量定了型才认得出整颗实参，不然 lane 0 随后被当成首字段 hasValue。
        // 栈着色让几颗寿命不相交的同类型临时量共用一个槽，帧变量恢复把它收成了一颗局部：按到达定义（字段写、写进存储的访存、
        // 按引用交给调用都算部分定义）拆成各自的变量，后面按单赋值看穿局部的趟才不会把另一条路上的定义代过来。
        var slotWebs = ValueSlotWebSplitting.Apply(frameVariables.Method, _fieldLookup);
        // 出 SSA 的合并与溢出槽的读回留下的互抄网（同一个值在几颗局部之间来回抄）：使用点换回此刻还装着这个值的根，
        // 后面按「只写一次」看穿局部的各趟才看得见它的定义。
        var copyWebs = Engine("copywebs") ? CopyValuePropagation.Apply(slotWebs.Method).Method : slotWebs.Method;
        Trace("copyWebs", copyWebs);
        // 帧变量恢复之后 out 形参（如 TryGetConfig(out A) / TryGetConfig(out B)）才带回真实类型：
        // 再跑一次 TypedTailDuplication，把经栈槽写出的异类型共享尾巴拆回各臂。
        var lateTailSplits = TypedTailDuplication.Apply(copyWebs, _fieldLookup);
        var laneArguments = RegisterLaneArgumentFolding.Apply(lateTailSplits, _abi).Method;
        // 开帧之后才能看见入口 sp 上溢出的实参：writeback(default,-N)+load(N+off)。
        // 帧变量与入栈实参定下来以后，装 T* 的局部（指针形参的拷贝、指针加减整数、循环里往前推的游标）定成 T*：
        // 后面的读写折叠按元素宽把经它的访存收成 p[i]。
        var incomingArgs = UnmanagedPointerTyping.Apply(RecoverIncomingStackArguments(laneArguments), _fieldLookup);
        Trace("incomingArgs", incomingArgs);
        // il2cpp 的 finally 落地点：selector 检查、`if (ex == null)` 再抛检查、__last_unhandled_exception 溢出写，
        // 都是机器层面确定的多余物；去掉之后处理器就是"F；throw ex"，结构化后才能对着正常路的 F 收成 finally。
        // async 的 MoveNext：编译器那层 catch(Exception) → SetException 在源码里不存在，先把指向它的异常边摘掉，
        // 用户 finally 的再抛才是方法出口（下面几趟都按出口认）。
        var asyncCatchAll = AsyncCatchAllStripping.Apply(incomingArgs);
        Trace("asyncCatchAll", asyncCatchAll.Method);
        var finallyHandlers = FinallyHandlerFolding.Apply(asyncCatchAll.Method);
        Trace("finallyHandlers", finallyHandlers.Method);
        // 没有 LSDA 边时 FinallyHandlerFolding 整段跳过。personality 仍是
        // begin_catch + 帧溢出 + call.unknown(fp+off)，按 Itanium ABI 收掉。
        var landingPads = CxxLandingPadFolding.Apply(finallyHandlers.Method);
        Trace("landingPads", landingPads.Method);
        // 落地点汇回共用 F 的再抛检查 / leave 目标分派：按汇入的值分路（相关分支穿线）。
        var threaded = CorrelatedBranchThreading.Apply(landingPads.Method);
        Trace("threaded", threaded.Method);
        // 栈上值类型 / byref：要赶在字段读写前面，地址还是 sp-N 时先收成局部，
        // 随后 load.unknown(hit, off) 才能对上值类型字段。
        var byrefs = StackByRefFolding.Apply(threaded.Method, _fieldLookup);
        Trace("byrefs", byrefs.Method);
        // 栈槽收成局部之后，内联 Clear 的 dest 才是 List 局部 / 字段。
        var countedSlots = CollectionCountFolding.Apply(byrefs.Method, _fieldLookup);
        var framed = FramePointerAddressFolding.Apply(countedSlots.Method);
        var fieldByRefs = ByRefFieldAddressFolding.Apply(framed.Method, _fieldLookup);
        // 早趟先认出 sincos；调用先留着。后面代入才会长出
        // load.compound_part(load.compound(sp, 8), 0)，末趟再收成 Cos 并删调用。
        var sincos = SinCosFolding.Apply(fieldByRefs.Method, dropResolvedCalls: false);
        var modf = ModfFolding.Apply(sincos.Method);
        var copies = ValueTypeCopyFolding.Apply(modf.Method, _fieldLookup);
        // 汇合点上各路分别读出、再合并写回的宽读：先并成各路的整颗值，下面的整颗拷贝与逐字段拷才认得出同一个来源。
        var joinedReads = JoinedWideReadFolding.Apply(copies.Method);
        // clang 内联展开的结构体 memcpy（ldp/ldr q 读源 + stp/str q 写目的）先收回一次整颗写，
        // 否则下面的字段折叠会把每一段各自当成一个字段。
        var piecewise = PiecewiseCopyFolding.Apply(joinedReads.Method, _fieldLookup);
        Trace("piecewise", piecewise.Method);

        // store.unknown(v, obj, off) 按类型+偏移收成字段写。要赶在写屏障折叠前面：
        // 收成字段之后，writeback 才能跟这次写配对，把随后的再读也收成字段。
        // 循环计数的 i++ 先挪到经游标的访问和游标前进之后：按计数器配元素下标时才不会差一。
        // 整颗在入口栈上传进来的两寄存器值类型，高字要等 incomingArgs 认出来才看得见：这里再并一次进整颗写。
        // 先把「读走值类型局部一整个寄存器字」的读写清楚（第一个字就是那颗值、第二个字是它的第 1 格）：成对写的两格才对得上。
        var lanesAgain = RegisterLaneStoreFolding.Apply(RegisterLanes.KeepRegisterWordReads(piecewise.Method, _fieldLookup), _fieldLookup);
        var guardedLate = GuardedSelectFolding.Apply(lanesAgain.Method);
        var counters = LoopCounterSinking.Apply(guardedLate);
        var stored = FoldAccessPathsThenLegacy(counters.Method, includeStores: true, includeLoads: false, runSolver: true);
        Trace("store", stored);

        // 对称的字段读：load.unknown(obj, off) / load.compound(this, off)。
        // 要等类型从 new / 形参上稳定下来，ResolveField 在降层时对不上的这里再收一次。
        // 宽读出来的几条 lane 在读的那一刻拍下：源值类型局部随后被改写时，命名之后按「下一个字段」重读读到的是改写之后的值。
        var snapshots = WideReadSnapshot.Apply(stored, _fieldLookup);
        Trace("snapshots", snapshots.Method);
        // UnknownLoadFolding 会把 cselect/ssa.select 里的对象内部地址 `ptr.add(this, off)` 当字段值改写掉；
        // 先把经条件地址选择的读写拆进两臂（虚派发和条件折叠此时都已完成），再由 AccessPathFolding 主引擎先折、遗留趟兜底。
        var splitSelectedAddresses = ConditionalAddressLoadFolding.Apply(snapshots.Method);
        var unfoldedShiftedFields = ShiftedFieldReceiverFolding.Apply(splitSelectedAddresses.Method, _fieldLookup, out _);
        var loaded = FloatBitViewFolding.Apply(FoldAccessPathsThenLegacy(unfoldedShiftedFields, includeStores: false, includeLoads: true, runSolver: true), _fieldLookup as IMethodDeclarationLookup);
        Trace("loaded", loaded);
        var stackCtorsLate = StackValueTypeCtorFolding.Apply(loaded, _fieldLookup);
        Trace("stackCtorsLate", stackCtorsLate.Method);
        var thisifiedAgain = UnassignedEnclosingThisFolding.Apply(stackCtorsLate.Method, _fieldLookup);
        Trace("thisifiedAgain", thisifiedAgain.Method);
        var distances = Vector3MagnitudeFolding.Apply(thisifiedAgain.Method, _fieldLookup as IMethodDeclarationLookup);
        // 字段名稳定之后再收常数除法 / lea 乘法：smull 与移位还在局部里。
        var strength = IntegerStrengthFolding.Apply(distances.Method);
        var clamped = FloatClampFolding.Apply(strength.Method);
        var ieee = Arm64IeeeFloatFolding.Apply(clamped.Method);

        // 字段读收成 Field 之后，委托 Invoke 才能靠 Il2CppDelegate 字段名再认一次。
        // 第一趟只看得见 load.unknown(偏移)；偏移对不上或先被折成字段时，这里补上。
        Trace("ieeeAgain", ieee.Method);
        var invokedAgain = DelegateInvokeFolding.Apply(
            ieee.Method, _dispatchResolver, _delegateSignatures, _fieldLookup);
        Trace("invokedAgain", invokedAgain.Method);
        var namedAgain = MethodInfoCallFolding.Apply(
            invokedAgain.Method,
            _dispatchResolver as INamedMethodResolver,
            _abi,
            _fieldLookup as IStaticFieldLookup);
        var fgsCallerAgain = FullySharedGenericAbi.IsFullySharedGenericMethod(namedAgain.Method.Method)
            ? new FullySharedCallerFoldingResult(namedAgain.Method, 0)
            : FullySharedCallerFolding.Apply(namedAgain.Method, _fieldLookup);
        Trace("methodInfoCalls", fgsCallerAgain.Method);
        var clobberedAgain = CallResultClobberFolding.Apply(fgsCallerAgain.Method);
        Trace("clobberedAgain", clobberedAgain.Method);
        // 字段名刚定下来、还没换成取值器：清 bool 字段时读出来的那一次这时才是没副作用的字段读，掩码折掉之后能删。
        var maskedFields = BooleanMaskFolding.Apply(clobberedAgain.Method);
        if (!ReferenceEquals(maskedFields, clobberedAgain.Method))
        {
            clobberedAgain = clobberedAgain with { Method = DeadLocalElimination.Apply(maskedFields).Method };
        }

        Trace("namedAgain", clobberedAgain.Method);
        // 第二遍 HFA 打包才把一些广播局部定成同构聚合（ImageSliceWithUV 的 `dup v3.2s, w8` = 两 lane 的 +∞，w8 是位型 0x7F800000）：
        // 广播随之按 lane 写成构造，否则发射成 `FromPointer<Vector2>((long)float.PositiveInfinity)`。
        var constructedAgain = LaneSplatConstruction.Apply(
            HfaValuePacking.RewriteConstructed(
                clobberedAgain.Method,
                _abi,
                _fieldLookup as IValueTypePartLookup),
            _abi);
        var boxedCalls = BoxedInstanceCallFolding.Apply(constructedAgain);
        Trace("boxedCalls", boxedCalls.Method);
        var boxed = ValueBoxFolding.Apply(
            boxedCalls.Method,
            _fieldLookup as IStaticFieldLookup,
            jumpTables);
        Trace("boxedValues", boxed.Method);
        var copied = IdentityCopyFolding.Apply(boxed.Method);
        Trace("copied", copied.Method);
        var voided = VoidCallResultFolding.Apply(copied.Method);
        Trace("voided", voided.Method);
        // klass->vtable[slot] 还是 load.unknown 的时候先收虚调用。
        // 再晚一趟字段折叠会把槽位移收成实例字段（TMP 的 strikethrough 栈），槽号就没了。
        var dispatchedVoided = VirtualDispatchFolding.Apply(voided.Method, _dispatchResolver, _abi);
        var methodAfterDispatchVoided = dispatchedVoided.Folded > 0
            && FullySharedGenericAbi.IsFullySharedGenericMethod(dispatchedVoided.Method.Method)
            ? MethodInfoCallFolding.Apply(
                dispatchedVoided.Method,
                _dispatchResolver as INamedMethodResolver,
                _abi,
                _fieldLookup as IStaticFieldLookup).Method
            : dispatchedVoided.Method;
        // 帧变量恢复会把溢出的 MethodInfo* 收成 t:ref MethodInfo 局部；在 FGS/helper 折叠前先跑一次 RgctxTypeFolding，
        // 让经溢出 MethodInfo* 读出的 RGCTX 项在 FullySharedValueFolding 之前落地成 metadata.type / metadata.method。
        var methodAfterSpilledRgctx = FullySharedGenericAbi.IsFullySharedGenericMethod(methodAfterDispatchVoided.Method)
            ? RgctxTypeFolding.Apply(methodAfterDispatchVoided, _fieldLookup as IStaticFieldLookup).Method
            : methodAfterDispatchVoided;
        var helpers = RuntimeHelperCallFolding.Apply(
            methodAfterSpilledRgctx,
            _fieldLookup as IStaticFieldLookup,
            _fieldLookup as IFieldInitializerData);
        Trace("helpers", helpers.Method);
        var sharedFields = SharedGenericFieldFolding.Apply(helpers.Method, _fieldLookup);
        Trace("sharedFields", sharedFields.Method);
        // 完整泛型共享的 T 只以数据指针出现（alloca 槽、`is_value_type ? p : &p`、动态元素宽的数组元素、il2cppRetVal）：
        // 字段数据指针收好之后、别的趟把槽地址当整数用之前，换回 C# 的值。
        var sharedValues = FullySharedValueFolding.Apply(
            StackArgumentBinding.DropDeadNegativeOffsetFrameStores(
                StackArgumentBinding.DropHiddenMethodInfoStores(sharedFields.Method)),
            _fieldLookup as IStaticFieldLookup,
            FullySharedGenericAbi.IsFullySharedGenericMethod(sharedFields.Method.Method)
                ? IncomingStackArgumentFolding.StackParameterSlots(sharedFields.Method, _abi, _fieldLookup)
                : null);
        var sharedValuesMethod = sharedValues.Folded > 0
            ? DeadLocalElimination.Apply(sharedValues.Method).Method
            : sharedValues.Method;
        Trace("sharedValues", sharedValuesMethod);
        // 共享泛型的 InitRgctx 有时要等 MethodInfo 名字落地、占位剪完才看得出
        // `load(default, rgctx) == null` + `call.unknown(metadata.method:…)`。
        var classReadyAfterHelpers = ClassInitGuardFolding.Apply(sharedValuesMethod);
        Trace("classReadyAfterHelpers", classReadyAfterHelpers.Method);
        var emptiedAfterHelpers = ArrayEmptyFolding.Apply(
            classReadyAfterHelpers.Method,
            _fieldLookup as IStaticFieldLookup);
        Trace("emptiedAfterHelpers", emptiedAfterHelpers.Method);
        // array_new 收成 new T[n] 之后，抄进 φ / callee-saved 的指针还是 object。
        // 把 T[] 写回去，后面的 Length / 元素写 / 越界检查才能认。
        var typedArrays = ArrayLocalRetyping.Apply(emptiedAfterHelpers.Method, _fieldLookup);
        Trace("typedArrays", typedArrays.Method);
        var copiesAfterArrays = ValueTypeCopyFolding.Apply(typedArrays.Method, _fieldLookup);
        Trace("copiesAfterArrays", copiesAfterArrays.Method);
        var loadedAfterArrays = FoldAccessPathsThenLegacy(copiesAfterArrays.Method);
        Trace("loadedAfterArrays", loadedAfterArrays);
        var stackCtorsAfterArrays = StackValueTypeCtorFolding.Apply(loadedAfterArrays, _fieldLookup);

        // 栈上值类型往返：store.unknown(v, sp) 再读回，收成直接用 v。
        // 要等字段读/写先折完，剩下的两实参 store 才是栈槽而不是没对上的字段。
        var spilled = StackSlotForwarding.Apply(stackCtorsAfterArrays.Method, _fieldLookup, ownReadFloors: ownFrameReads);
        Trace("spilledAfterArrays", spilled.Method);

        // 字段赋值收成之后，整数位型才看得到目标是 float，0.15f 这种字面量才能落地。
        var literals = ConstantPoolFolding.Apply(spilled.Method, _constants, _abi, _fieldLookup);
        var tablesAgain = ConstantLookupFolding.Apply(literals.Method, _constants, _fieldLookup as IUsageAddressLookup, jumpTables);

        // 字段写入后的 GC 写屏障：值半已经是 this._field = v，基址半是 writeback
        // 地址，屏障自己是 call.unknown。源码里没有它；DCE 又不敢删 call.*，
        // 必须先按形状拿掉，writeback 局部才会变成死的。
        var writebacks = WritebackFolding.Apply(tablesAgain.Method, _fieldLookup);
        Trace("writebacks", writebacks.Method);

        // 被调方不读 this、调用点没给 x0 赋值的接收者：调用已经命名（知道上一次调用经不经 x0 交值）、castclass 的结果还没被当死代码删，
        // 这时按证据认回来（紧挨着的空检查、没人用的向下转型结果）。原来这里是按「全方法唯一的同类型值」填占位的猜测
        // （PlaceholderFieldArgumentFolding，11-19 删掉：对照里猜错的把别的值当实参写出去，静默错码）。
        var deadReceivers = DeadReceiverFolding.Apply(writebacks.Method, _fieldLookup).Method;
        Trace("placeholderFields", deadReceivers);

        // 显示类 + 委托构造折回 lambda。要等 new DisplayClass / 字段写 / new TweenCallback
        // 都收成之后，才能把 b__0 的方法体嵌进来。
        var closures = DisplayClassLambdaFolding.Apply(deadReceivers, _closures);
        Trace("closures", closures.Method);

        // 静态 lambda 的 <>c.__9__N 缓存。要等 new Predicate 已经收成 lambda，
        // 才能把判空回写整段换成直接使用那个 lambda。
        var cached = LambdaCacheCellFolding.Apply(closures.Method);

        // async 启动方法折回 await 方法体。要等显示类/委托都收完，MoveNext 里的
        // GetAwaiter 形状才稳定。
        var asyncMethods = AsyncStateMachineFolding.Apply(
            cached.Method,
            _closures,
            _fieldLookup,
            jumpTables is null ? null : new Structuring.JumpTableSwitchProvider(jumpTables));
        var iterators = IteratorStateMachineFolding.Apply(
            asyncMethods.Method,
            _closures,
            jumpTables is null ? null : new Structuring.JumpTableSwitchProvider(jumpTables),
            _fieldLookup);
        var readyHost = ClassInitGuardFolding.Apply(iterators.Method);
        Trace("iterators", readyHost.Method);

        // 状态机 / 闭包 / 写屏障实际改动了方法体时才进入宿主重折；未发生任何展开的方法跳过这 47 趟重复扫描。
        var stateMachineInlined = asyncMethods.Folded > 0 || iterators.Folded > 0;
        var hostLoweringChanged = stateMachineInlined
            || closures.Folded > 0
            || cached.Folded > 0
            || writebacks.Folded > 0
            || !ReferenceEquals(deadReceivers, writebacks.Method)
            || readyHost.Folded > 0;
        var cachedHostMethod = hostLoweringChanged
            ? FoldHostAfterStateMachineOrClosures(readyHost.Method, stateMachineInlined, ownFrameReads, jumpTables, Trace)
            : readyHost.Method;

        // 内联掉的 GetXxx / SetXxx 折回调用。要等字段读写已经收成 Field，显示类也折完，
        // 才不会把编译器字段和源码访问器搞混。共享泛型的 _object_ 要等调用名落地之后，
        // 才能按使用点把 T 填回去。Internal_FromEulerRad 要看见 Deg2Rad 常量才折。
        // 内联的无参构造体（new T() 之后、派生类构造入口的字段初始化）按构造函数自己的体删掉；要在访问器折回之前，那几句还是原始的字段写。
        var constructorsInlined = CalleeOutliningFolding.DropInlinedConstructors(cachedHostMethod, _callees);
        // 把一颗值的字段全写成零就是 default(T)。要在访问器折回之前：那之后其中几句会变成 setter 调用，就不再是「往这几个字节写零」了。
        var zeroedWhole = WholeValueZeroing.Apply(constructorsInlined, _fieldLookup);
        Trace("zeroedWhole", zeroedWhole.Method);
        // 在属性 setter 折回之前先清掉对从未读过的值类型局部的死字段写，避免死写被提升成不透明的 set_Xxx 调用留下未定义局部。
        constructorsInlined = DeadFrameStoreElimination.Apply(zeroedWhole.Method);
        var getters = InlinedGetterFolding.Apply(constructorsInlined, _getters);
        var setters = InlinedSetterFolding.Apply(getters.Method, _getters);
        // 同理，内联掉的转发方法：调不到的 internal / 私有嵌套类方法折回那个调得到、只是原样转发的方法。
        var forwarders = InlinedForwarderFolding.Apply(setters.Method, _getters);
        var shared = SharedGenericUseFolding.Apply(forwarders.Method);
        Trace("shared", shared.Method);
        // 定型里漏着枚举占位（Nullable<Int32Enum>）的局部，按装进去的值、交出去的位置统一出闭合的枚举。
        var enumPlaceholders = SharedEnumPlaceholderLocals.Apply(shared.Method, _fieldLookup as IInstanceFieldLookup);
        Trace("enumPlaceholders", enumPlaceholders);
        // Singleton<T>.Instance 这一趟才把接收者定成 T。早趟虚调用看见的还是
        // 未定型引用，vtable 槽对不上。Unity 2022 尤其爱把 Instance 再虚调用。
        var dispatchedShared = VirtualDispatchFolding.Apply(enumPlaceholders, _dispatchResolver, _abi);
        Trace("dispatchShared", dispatchedShared.Method);
        var eulers = QuaternionEulerFolding.Apply(dispatchedShared.Method, _fieldLookup as IMethodDeclarationLookup);
        var products = QuaternionMultiplyFolding.Apply(eulers.Method);

        // 检查一去，它读的长度、它传给抛出助手的接收者就都没人用了；分发折叠同样留下
        // 一堆只服务于 slot 计算的死局部。这些都是折叠的产物，只有再走一遍死局部才收得掉。
        // 再折一次表达式：检查块曾是 φ 拷贝的目标之一，同一个值因此"被用了好几次"，
        // 前一趟不敢代入。检查删掉后 `x = i + 1; i = x;` 才收成 `i = i + 1`，
        // 循环的步进也才认得出来。
        //
        // 接口调用折完才带上声明的返回类型，bool 上的 `& 1` / `== 0` 也要再收一次。
        var cleaned = DeadLocalElimination.Apply(products.Method).Method;
        Trace("dce2", cleaned);
        // 条件先收成 `== null`，隐式空检查才认得出。第一次 ImplicitCheck 跑得太早，
        // 接收者往往还是 call.unknown 的乱序实参，transform.forward 这种属性解引用
        // 要等分发/字段折叠之后才标得上。
        var compared = ConditionCodeFolding.Apply(cleaned).Method;
        var elidedAgain = ImplicitCheckFolding.Apply(compared);
        var inlined = SingleUseForwardSubstitution.Apply(elidedAgain.Method).Method;
        // 代入会把 GetComponents() 收进 new List<T>(…)；T 在构造类型上，
        // 这一趟才能把共享查询的 method inst 补回去。
        var sharedLate = SharedGenericUseFolding.Apply(inlined);
        var dispatchedLate = VirtualDispatchFolding.Apply(sharedLate.Method, _dispatchResolver, _abi);
        Trace("dispatchLate", dispatchedLate.Method);
        // 分派解出之后：降层时目标未解出的调用若返回两寄存器值类型，之后读到的 x1 是它的第二格。
        // 先由来源引擎按身份（调用指令 + 寄存器）接结果寄存器的占位；下面两趟按降层记下的局部号接，只见剩下的。
        var boundResults = CallResultRegisterBinding.Apply(dispatchedLate.Method, _abi, _fieldLookup);
        var lateLanes = LateSecondReturnLaneFolding.Apply(boundResults.Method, _abi);
        // 同理，返回 HFA 的那次调用之后读到的 v1..v3 按降层记下的身份接成它返回值的元素。
        var lateElements = LateHfaReturnElementFolding.Apply(lateLanes.Method, _abi, _fieldLookup).Method;
        // 接上第二格就趁两格还是 lane 的时候收回整颗（后面会先把第二格投成字段读，末尾的整颗构造就认不出了）。
        var lateWhole = lateLanes.Folded > 0 || boundResults.Bound > 0 ? RegisterValueConstructionFolding.Apply(lateElements, _fieldLookup).Method : lateElements;
        var recounted = CollectionAddFolding.Apply(
            CollectionCountFolding.Apply(
                ConstantPoolFolding.Apply(lateWhole, _constants, _abi, _fieldLookup).Method,
                _fieldLookup).Method,
            _fieldLookup);
        Trace("recounted", recounted.Method);
        var bases = BaseInstanceCallFolding.Apply(
            ConditionCodeFolding.Apply(recounted.Method).Method,
            _dispatchResolver);
        Trace("bases", bases.Method);
        var helpersAfterHeaders = RuntimeHelperCallFolding.Apply(
            bases.Method,
            _fieldLookup as IStaticFieldLookup);
        Trace("helpersLate", helpersAfterHeaders.Method);
        var sharedFieldsLate = SharedGenericFieldFolding.Apply(helpersAfterHeaders.Method, _fieldLookup);
        Trace("sharedFieldsLate", sharedFieldsLate.Method);
        var copiesLate = ValueTypeCopyFolding.Apply(sharedFieldsLate.Method, _fieldLookup);
        Trace("copiesLate", copiesLate.Method);
        var byrefsLate = StackByRefFolding.Apply(copiesLate.Method, _fieldLookup);
        Trace("byrefsLate", byrefsLate.Method);
        var framedLate = FramePointerAddressFolding.Apply(byrefsLate.Method);
        Trace("framedLate", framedLate.Method);
        var fieldByRefsLate = ByRefFieldAddressFolding.Apply(framedLate.Method, _fieldLookup);
        Trace("fieldByRefsLate", fieldByRefsLate.Method);
        var sincosLate = SinCosFolding.Apply(fieldByRefsLate.Method, dropResolvedCalls: false);
        var modfLate = ModfFolding.Apply(sincosLate.Method);
        // 单寄存器结构体（`struct S { T[] items; }`）被当访存基址：先换成 0 号字段，下面的字段 / 数组折叠才认得出。
        var pointerBases = FirstFieldProjectionFolding.ApplyPointerBases(modfLate.Method, _fieldLookup as IValueTypePartLookup);
        var scalarSlots = ScalarAddressSlotFolding.Apply(
            pointerBases.Method,
            _fieldLookup as IValueTypePartLookup);
        // NativeArray<T> 的 m_Buffer 上读写整颗元素：内联的下标访问器，写回 `a[i]`。
        var nativeElements = NativeArrayElementFolding.Apply(scalarSlots.Method, _fieldLookup);
        // 各条来路各算一次元素字段的地址、汇合后写一次（`(c ? a : b)[j].x = v`）：地址局部的几次赋值统一成「新数组局部 + 同一下标」再折写。
        var storedLate = FoldAccessPathsThenLegacy(AddressPhiElementFactoring.Apply(nativeElements, _fieldLookup).Method, includeStores: true, includeLoads: false, runSolver: true);
        Trace("storedLate", storedLate);
        var writebacksLate = WritebackFolding.Apply(storedLate, _fieldLookup);
        // 字段写回都收完了：仍留着的写屏障（存值在调用点内联，屏障本身不写字段）与初始化语句删掉。
        var barriersLate = BoundHelperFolding.ApplyLate(writebacksLate.Method);
        var atomicsLate = BoundHelperFolding.FoldAtomics(barriersLate.Method, _fieldLookup);
        var afterAtomics = atomicsLate.Method;
        if (atomicsLate.Folded > 0)
        {
            // 原子交换折出具体委托类型后（如 `Func<UniTask> f = Interlocked.Exchange(ref taskFactory, null)`），
            // 必须在 FirstFieldProjectionFolding 之前补全其 Invoke 返回类型并接回第二返回寄存器字，
            // 否则整颗结构体赋值会被误拆成只写首字段而丢失高位 lane。
            var refinedAfterAtomics = DelegateInvokeFolding.Apply(afterAtomics, _dispatchResolver, _delegateSignatures, _fieldLookup);
            var boundAfterAtomics = CallResultRegisterBinding.Apply(refinedAfterAtomics.Method, _abi, _fieldLookup);
            var lanesAfterAtomics = LateSecondReturnLaneFolding.Apply(boundAfterAtomics.Method, _abi);
            afterAtomics = lanesAfterAtomics.Method;
        }
        var loadedLate = FoldAccessPathsThenLegacy(afterAtomics, includeStores: false, includeLoads: true, runSolver: true);
        Trace("loadedLate", loadedLate);
        var rgctxLate = RgctxTypeFolding.Apply(
            loadedLate,
            _fieldLookup as IStaticFieldLookup);
        // 晚一趟 store 才露出「字段 = object_new」随后又被同一定义的局部盖住。
        var allocatedLate = AllocationCtorFolding.Apply(
            rgctxLate.Method,
            _dispatchResolver as INamedMethodResolver,
            _fieldLookup);
        // object_new() + .ctor(T[]) 常在这一趟才收成 new List<T>(GetComponents())。
        var sharedAfterAlloc = SharedGenericUseFolding.Apply(allocatedLate.Method);
        var addedLate = CollectionAddFolding.Apply(sharedAfterAlloc.Method, _fieldLookup);
        // 晚一趟才折出的宽值类型 Add，栈槽还没收成 T 局部。
        var byrefsAfterAdd = StackByRefFolding.Apply(addedLate.Method, _fieldLookup);
        var closuresLate = DisplayClassLambdaFolding.Apply(byrefsAfterAdd.Method, _closures);
        Trace("closuresLate", closuresLate.Method);
        // 晚一趟字段读才把 HFA lane 收成 .z；代入之后 MakePositive(t) 才看得见
        // t = ToEulerRad(q)。公开 API 要在这两种形状都露出来之后再认一次。
        var eulersLate = QuaternionEulerFolding.Apply(closuresLate.Method, _fieldLookup as IMethodDeclarationLookup);
        // 后面几趟条件码 / 代入会再露出一次 csel、HFA * 标量。算术结果的定型
        // 要在最后再收，不然 float 三元会落成 long 局部。
        var clobberedLate = CallResultClobberFolding.Apply(eulersLate.Method);
        var constructedLate = HfaValuePacking.RewriteConstructed(
            clobberedLate.Method,
            _abi,
            _fieldLookup as IValueTypePartLookup);
        // 晚一趟 HFA 才长出 load.compound_part；字段名要在这之后再收一次，
        // 否则首 lane 会停在 compound_part(..., 0) 而不是 .x。
        var loadedAfterHfa = FoldAccessPathsThenLegacy(constructedLate, includeStores: false, includeLoads: true, runSolver: false);

        // HFA 可能把已经折好的 `as T` 再拆成 compound_part(..., 0)。
        // 再收一次指针 lane，写屏障才不会把首 lane 当成另一个字段值。
        var helpersAfterHfa = RuntimeHelperCallFolding.Apply(
            loadedAfterHfa,
            _fieldLookup as IStaticFieldLookup);
        // HFA × 标量常在这一趟才收成 `v * Deg2Rad`。前面若已经按 z 分量收成
        // Euler(0,0,v.z)，这里要把整向量的 store 合回去。
        var eulersAfterHfa = QuaternionEulerFolding.Apply(helpersAfterHfa.Method, _fieldLookup as IMethodDeclarationLookup);
        var productsAfterHfa = QuaternionMultiplyFolding.Apply(eulersAfterHfa.Method);
        Trace("quatLate", productsAfterHfa.Method);
        // Euler 的 HFA 返回会被拆进 callee-saved；代入之后
        // `new Quaternion(q.x, q.y, q.z, q.w)` 才能收成 q。
        var inlinedAfterEuler = SingleUseForwardSubstitution.Apply(productsAfterHfa.Method).Method;
        var constructedAfterEuler = HfaValuePacking.RewriteConstructed(
            inlinedAfterEuler,
            _abi,
            _fieldLookup as IValueTypePartLookup);
        var strengthLate = IntegerStrengthFolding.Apply(constructedAfterEuler);
        var clampedLate = FloatClampFolding.Apply(strengthLate.Method);
        var ieeeLate = Arm64IeeeFloatFolding.Apply(clampedLate.Method);
        var magnitudesLate = Vector3MagnitudeFolding.Apply(ieeeLate.Method, _fieldLookup as IMethodDeclarationLookup);
        var tablesLate = ConstantLookupFolding.Apply(magnitudesLate.Method, _constants, _fieldLookup as IUsageAddressLookup, jumpTables);
        // HFA 打包、IEEE 折叠之后还会再露出 compare.f + condition.mi。
        // 末尾再收一次，三元里的 `x < 0` 才不会停在条件码上。
        var conditionsLate = ConditionCodeFolding.Apply(tablesLate.Method).Method;
        // 引用数组写入前的 IsInst(element_class) 是 codegen，不是用户转型。
        // 要赶在末趟越界检查前面：类型检查块一去，长度比较才直接对着 store。
        var typeChecked = ArrayElementTypeCheckFolding.Apply(conditionsLate);
        var typedLate = ArrayLocalRetyping.Apply(typeChecked.Method, _fieldLookup);
        // Peek / 字段已经是引用时，callee-saved 上那格 64 位整数就是那个对象。
        var referencesLate = ReferenceLocalRetyping.Apply(typedLate.Method, _fieldLookup);
        var typeCheckedAgain = ArrayElementTypeCheckFolding.Apply(referencesLate.Method);
        var elidedLate = ImplicitCheckFolding.Apply(typeCheckedAgain.Method);
        // 检查臂剥光之后两边空空汇合的分叉（协变检查的判空）直接改成 goto，数组初始化器才能连成一片。
        var trivialBranches = EmptyBranchCollapse.FoldTrivialBranches(elidedLate.Method);
        Trace("elidedLate", trivialBranches.Method);
        // 晚一趟 store 会重新收成 __1__state / 状态机字段。形参拷贝也要等字段读
        // 折完之后再收，IdentityCopy 才看得到 `action = onReachedPosition`。
        var refinedLate = IteratorStateMachineFolding.Refine(trivialBranches.Method);
        var stateFieldsLate = UnassignedStateMachineFieldFolding.Apply(
            refinedLate,
            _fieldLookup);
        var enumeratorsLate = EnumeratorUseFolding.Apply(stateFieldsLate.Method, _fieldLookup);
        Trace("enumeratorsLate", enumeratorsLate.Method);
        // Current 折完接收者才是 T；tag / 字段偏移要等这一趟才对得上布局。
        var loadedAfterEnumerators = FoldAccessPathsThenLegacy(
            enumeratorsLate.Method,
            includeStores: false,
            includeLoads: true,
            runSolver: true);
        Trace("dbgLoadedAfterEnum", loadedAfterEnumerators);
        var copiedLate = IdentityCopyFolding.Apply(loadedAfterEnumerators);
        Trace("dbgCopiedLate", copiedLate.Method);
        Trace("dbgNullChecks", copiedLate.Method);
        // 末趟字段名（含 compound_part 拆出的 .z）稳定之后再收一次 magnitude。
        var magnitudesFinal = Vector3MagnitudeFolding.Apply(copiedLate.Method, _fieldLookup as IMethodDeclarationLookup);
        // GetPoint / 位移：三分量 `a.x + b.x * t` 写回收成 `a + b * t`。
        var linearFinal = Vector3ArithmeticFolding.Apply(magnitudesFinal.Method);
        // 末趟字段名稳定之后再收一次 Hamilton 积。循环里的中间局部这会儿
        // 已经能顺着定义看回去。
        var productsFinal = QuaternionMultiplyFolding.Apply(linearFinal.Method);
        Trace("quatFinal", productsFinal.Method);
        var spilledFinal = StackSlotForwarding.Apply(productsFinal.Method, _fieldLookup, ownReadFloors: ownFrameReads);
        Trace("dbgSpilledFinal", spilledFinal.Method);
        var byrefsFinal = StackByRefFolding.Apply(spilledFinal.Method, _fieldLookup);
        Trace("dbgByrefsFinal", byrefsFinal.Method);
        var storedFinal = FoldAccessPathsThenLegacy(byrefsFinal.Method, includeStores: true, includeLoads: false, runSolver: false);
        Trace("dbgStoredFinal", storedFinal);
        // 偏移落在值类型字段内部的读写（this.price.hiddenValue）：按字段起点查不到，
        // 先找包住它的结构体字段再往里找。放在字段折叠都跑过之后，只收剩下的。
        var nestedFields = NestedValueFieldFolding.Apply(storedFinal, _fieldLookup);
        Trace("dbgNestedOnly", nestedFields.Method);
        // 整颗抄写后剩下的 `x.f = s.f`（q 寄存器搬了 16 字节、x 寄存器补的后 8 字节）是多余的。
        var fieldCopiesDropped = RedundantFieldCopyFolding.Apply(nestedFields.Method, _fieldLookup);
        // 晚到的嵌套字段（`en._current.value`、`pair.key`）也可能是被内联的 getter 读的私有字段：
        // 再折一次，KeyValuePair 的 value 才写成 `.Value`。
        var gettersLate = InlinedGetterFolding.Apply(fieldCopiesDropped.Method, _getters);
        Trace("nestedFields", gettersLate.Method);
        // Current / KeyValuePair.Value 这会儿才具名；再读一次字段，
        // `load.unknown(enumerator.Current, 16)` 才能对上 T 的实例字段。
        var loadedAfterGetters = FoldAccessPathsThenLegacy(gettersLate.Method, includeStores: false, includeLoads: true, runSolver: true);
        // 末趟把 `this+24` 收成 `<model>k__BackingField` 之后，
        // `load.compound(model, 256)` 才走得进 Settings.curves。早一趟宿主还是开放 T。
        var nestedLate = NestedValueFieldFolding.Apply(loadedAfterGetters, _fieldLookup);
        var countedFinal = CollectionCountFolding.Apply(nestedLate.Method, _fieldLookup);
        var framedFinal = FramePointerAddressFolding.Apply(countedFinal.Method);
        // 帧地址收成 `sp + N` 之后，`load(addr)` 才能对上那次 spill。
        var spilledAfterFrame = StackSlotForwarding.Apply(
            framedFinal.Method,
            _fieldLookup,
            boundHandedOutReads: true,
            ownReadFloors: ownFrameReads);
        var sincosFinal = SinCosFolding.Apply(spilledAfterFrame.Method);
        var modfFinal = ModfFolding.Apply(sincosFinal.Method);
        Trace("modfFinal", modfFinal.Method);
        // 最后这趟条件码才会把 `cmp wzr, wzr; cset` 收成 `0 != 0`。
        // 常数比较必须在这之后再求值，早退里的 `return false` 才不会停在永不成立的比较上。
        var strengthFinal = IntegerStrengthFolding.Apply(modfFinal.Method);
        Trace("strengthFinal", strengthFinal.Method);
        // magnitude 会新造 `transform.get_up().get_magnitude()`，要在它之后才能并回已有的 up。
        // Instance.level.slingshot.transform 被 get_position 打掉 x0 后会再走一遍；
        // 每折一次 getter 都会露出一层身份拷贝，所以和 IdentityCopy 轮着跑。
        var gettersCse = FoldRepeatedGetters(strengthFinal.Method);
        Trace("gettersCse", gettersCse);
        var typeHandles = TypeHandleFolding.Apply(gettersCse);
        Trace("typeHandles", typeHandles.Method);
        // typeof(T) 落地之后：静态字段基址变成 load.unknown(typeof(T), static_fields)，
        // 装箱变成 call.unknown(typeof(T), &slot)。早趟 UnknownLoad / ValueBox
        // 看见的还是 TypeInfo 页，对不上就得在这里再折。
        var loadsAfterTypeof = FoldAfterResolvedTypeHandles(typeHandles.Method);
        // typeof(T) 落地之后再认一次 isinst / 无效转型 / 数组 new。
        // 早趟 RuntimeHelper 看见的还是 load(TypeInfo)，会把 object_new 和 isinst 留成 leftover。
        var helpersAfterTypeof = RuntimeHelperCallFolding.Apply(
            loadsAfterTypeof,
            _fieldLookup as IStaticFieldLookup);
        // typeof(T) 落地之后再认一次栈上装箱 ToString；2022 的 klass 常是
        // GetTypeFromHandle / typeof 局部，早趟还对不上 metadata.type。
        Trace("helpersAfterTypeof", helpersAfterTypeof.Method);
        var boxedLate = BoxedInstanceCallFolding.Apply(helpersAfterTypeof.Method);
        Trace("boxedLate", boxedLate.Method);
        // `cbz w0` 之后的 0 分支里汇合局部拷的那颗值就是 0（后端删掉了多余的 mov）：先写回常量，返回拆分、枚举定型才认得出来。
        var edgeCopies = EdgeEqualityCopyFolding.Apply(boxedLate.Method, jumpTables);
        Trace("edgeCopies", edgeCopies.Method);
        // 共用 return 的 0/1 旗标按入边拆成各出口的 return 常量（循环里 `if (p) return false; … return true`）。
        var splitReturns = EdgeConstantReturnSplitting.Apply(edgeCopies.Method);
        var boolFlags = BooleanReturnFlagFolding.Apply(splitReturns.Method);
        // bool 旗标定型之后，菱形上的 `x=true; goto; return x` 才能收成各臂 `return true`。
        var returns = ReturnJoinFolding.Apply(boolFlags.Method);
        Trace("returns", returns.Method);
        // 汇合点上的两格寄存器值：各条来路上两格都是同一颗值时先收成那颗值，
        // 随后趁两格已定型先尝试按字段/构造打包（`insert.register_lane -> new T(...)`），剩下的再由 RegisterLaneReturnFieldFolding 拆成 tmp.f = v。
        var joinedLanes = JoinedRegisterLaneFolding.Apply(returns.Method, _fieldLookup, _abi);
        var constructedBeforeLanes = RegisterValueConstructionFolding.Apply(joinedLanes.Method, _fieldLookup);
        // 两寄存器值类型的 return：lane 链按字段偏移拆成 tmp.f = v。
        // 放在末尾，lane 里的值（bfi 的两半、形参）此时类型已经稳定；拆完留下的
        // 死 bfi 局部交给紧接的 DCE。
        var laneReturns = RegisterLaneReturnFieldFolding.Apply(constructedBeforeLanes.Method, _fieldLookup, _abi);
        Trace("laneReturns", laneReturns.Method);
        // lane 拆成 tmp.f = src.f 之后，整颗就是 src。必须在 DCE 之前认，
        // 否则 default + 字段写会先被当成还活着的局部。
        var reconstructed = ValueTypeReconstructFolding.Apply(laneReturns.Method, _fieldLookup);
        // HFA leftover 可能让分量局部多一次死使用，先 DCE 再代入，`ray.origin.z` 才代得回去。
        var cleanedFinal = DeadLocalElimination.Apply(reconstructed.Method).Method;
        Trace("dce3", cleanedFinal);
        var stateFieldsFinal = UnassignedStateMachineFieldFolding.Apply(
            cleanedFinal,
            _fieldLookup);
        Trace("stateFieldsFinal", stateFieldsFinal.Method);
        var countedAfterDce = CollectionCountFolding.Apply(stateFieldsFinal.Method, _fieldLookup);
        Trace("countedAfterDce", countedAfterDce.Method);
        var addedAfterDce = CollectionAddFolding.Apply(countedAfterDce.Method, _fieldLookup);
        Trace("addedAfterDce", addedAfterDce.Method);
        // 结构体地址上的 ldr 已经被收成整颗值。趁局部还在，按「调用落在偏移 0 的引用类型上」
        // 把错绑的字段改回那颗引用。字段拷贝一代入，就和 this.struct.realField 分不开了。
        var structHeads = FirstFieldProjectionFolding.ApplyMistypedStructHeads(
            addedAfterDce.Method,
            _fieldLookup as IValueTypePartLookup,
            _fieldLookup);
        Trace("structHeads", structHeads.Method);
        var fields = SingleUseFieldForwarding.Apply(structHeads.Method);
        Trace("fieldsForwarded", fields.Method);
        // Unity 内联：Approximately / Vector3.normalized / Dot / Ray.GetPoint。
        // 归一化必须在点积之前，分量局部换成 n.x 之后 Dot 才认得出。
        var approx = MathfApproximatelyFolding.Apply(fields.Method);
        var mathf = MathFToMathfFolding.Apply(approx.Method, _fieldLookup as IMethodDeclarationLookup);
        var normalized = Vector3NormalizedFolding.Apply(mathf.Method);
        var dots = Vector3DotFolding.Apply(normalized.Method, _abi);
        var getPoint = RayGetPointFolding.Apply(dots.Method);
        Trace("unityMath", getPoint.Method);
        // Dot 会留下 n.x*d.x 这类死局部，先 DCE 再认 Plane.Raycast，否则
        // normalized 的使用次数对不上。
        var cleanedUnity = DeadLocalElimination.Apply(getPoint.Method).Method;
        Trace("dceUnity", cleanedUnity);
        var sunk = OverwrittenInitSinking.Apply(cleanedUnity);
        Trace("sunk", sunk.Method);
        // 数组元素上的 `a[i] = v; a[i].z = v.z` 要在字段拷贝传播之前删掉，
        // 否则右值会被换成 `a[i].z`，变成自赋值。
        var redundantFieldsLate = RedundantFieldCopyFolding.Apply(sunk.Method, _fieldLookup);
        Trace("redundantFieldsLate", redundantFieldsLate.Method);
        var fieldCopies = FieldCopyPropagation.Apply(redundantFieldsLate.Method, _fieldLookup);
        Trace("fieldCopiesOnly", fieldCopies.Method);
        var redundantAfterCopies = RedundantFieldCopyFolding.Apply(fieldCopies.Method, _fieldLookup);
        Trace("fieldCopies", redundantAfterCopies.Method);
        // 一种值类型整颗拷进另一种同样大小的值类型（Vector4 → Waypoint）：叶子对得上就按目标的字段重建。
        var reinterpreted = ValueTypeReinterpretation.Apply(redundantAfterCopies.Method, _fieldLookup as IInstanceFieldLookup, _fieldLookup as IMethodDeclarationLookup);
        Trace("reinterpreted", reinterpreted);
        var addedAfterHeads = CollectionAddFolding.Apply(reinterpreted, _fieldLookup);
        var rgctxFinal = RgctxTypeFolding.Apply(
            addedAfterHeads.Method,
            _fieldLookup as IStaticFieldLookup);
        // 末趟 RGCTX 才把 InitRgctx 钻石后的槽收成 typeof(T)。
        // GetTypeFromHandle 必须在那之后再跑，否则还停在 (RuntimeTypeHandle)load(x8_2)。
        var typeHandlesLate = TypeHandleFolding.Apply(rgctxFinal.Method);
        var loadsAfterTypeofLate = FoldAfterResolvedTypeHandles(typeHandlesLate.Method);
        var helpersLate = RuntimeHelperCallFolding.Apply(
            loadsAfterTypeofLate,
            _fieldLookup as IStaticFieldLookup);
        // 字段拷贝传播可能把寄存器复用的 List<U> 再写回 List<T> 字段。
        var allocatedFinal = AllocationCtorFolding.Apply(
            helpersLate.Method,
            _dispatchResolver as INamedMethodResolver,
            _fieldLookup);
        var classReadyFinal = ClassInitGuardFolding.Apply(allocatedFinal.Method);
        var emptyFinal = ArrayEmptyFolding.Apply(
            classReadyFinal.Method,
            _fieldLookup as IStaticFieldLookup);
        // typeof(T) 在 TypeHandle 之后才稳定。委托构造这时才能收成 NewObject，
        // 必须马上再跑 lambda，否则 DisplayClass 那趟已经过了。
        var closuresFinal = DisplayClassLambdaFolding.Apply(emptyFinal.Method, _closures);
        var cachedFinal = LambdaCacheCellFolding.Apply(closuresFinal.Method);
        var sharedFinal = SharedGenericUseFolding.Apply(cachedFinal.Method);
        // 末趟共享泛型才把 Singleton<T>.Instance 的接收者写成 T。虚调用必须再认一次。
        var dispatchedFinal = VirtualDispatchFolding.Apply(sharedFinal.Method, _dispatchResolver, _abi);
        Trace("dispatchFinal", dispatchedFinal.Method);
        // 末趟虚调用折完仍可能带着隐藏 MethodInfo*；再剥一次才不会把 get_Name
        // 收成 type[methodinfo]。
        var namedFinal = MethodInfoCallFolding.Apply(
            dispatchedFinal.Method,
            _dispatchResolver as INamedMethodResolver,
            _abi,
            _fieldLookup as IStaticFieldLookup);
        var sharedReturns = SharedGenericReturnFolding.Apply(namedFinal.Method, _fieldLookup);
        // Invoker 折成命名接口调用之后，interfaceOffsets 搜索还连在原 call.indirect
        // 上。再收一次，否则 PopLast 会留下 klass+count 钻石和 Dispatcher。
        var leftoverSearch = VirtualDispatchFolding.Apply(
            sharedReturns.Method,
            _dispatchResolver,
            _abi);
        // 最后一趟虚分派之后，间接调用旁路上记着的 v 寄存器现场（FloatRegisters）不再有人取用：
        // 去掉，它们撑着的 clobber 局部交给后面的死局部清理。
        var floatsReleased = SemanticExpressionMap.Map(
            leftoverSearch.Method,
            expression => expression is SemanticExpression.RuntimeIntrinsic { FloatRegisters.IsDefaultOrEmpty: false } intrinsic
                ? intrinsic with { FloatRegisters = default }
                : expression);
        // 搜索钻石收掉之后，get_Item 才和「写 sp-N 的 store」在同一条
        // 直线上；再解一次帧槽，下标才是 count-1 / left / right。
        var namedAfterSearch = MethodInfoCallFolding.Apply(
            floatsReleased,
            _dispatchResolver as INamedMethodResolver,
            _abi,
            _fieldLookup as IStaticFieldLookup);
        // 晚趟虚派发与 invoker 定名后，先由 FullySharedValueFolding 折叠 FGS 方法体内的 alloca 槽，
        // 再由 FullySharedCallerFolding 补齐调用方侧固定帧槽的 FGS 值实参与 il2cppRetVal 返回缓冲。
        var afterLateSharedValues = namedAfterSearch.Method;
        if (FullySharedGenericAbi.IsFullySharedGenericMethod(afterLateSharedValues.Method))
        {
            var lateSharedValues = FullySharedValueFolding.Apply(
                afterLateSharedValues,
                _fieldLookup as IStaticFieldLookup,
                IncomingStackArgumentFolding.StackParameterSlots(afterLateSharedValues, _abi, _fieldLookup));
            if (lateSharedValues.Folded > 0)
            {
                afterLateSharedValues = DeadLocalElimination.Apply(lateSharedValues.Method).Method;
            }
        }

        afterLateSharedValues = FullySharedCallerFolding.Apply(afterLateSharedValues, _fieldLookup).Method;
        // 晚趟才露出来的 Dictionary ldp（偷来的寄存器 + compound_part）
        // 要再走一遍 foreach 协议，Current.Key/Value 才替得掉 leftover。
        var enumeratorsFinal = EnumeratorUseFolding.Apply(afterLateSharedValues, _fieldLookup);
        var landingPadsLate = CxxLandingPadFolding.Apply(enumeratorsFinal.Method);
        // 命名调用齐了之后，再把开放 T 的 sizeof / memcpy / valuetype 开栈
        // 收成普通 T 局部。位移来自画像，2020 没有 stack_slot_size 就跳过。
        var sharedSlots = SharedGenericSlotFolding.Apply(
            landingPadsLate.Method,
            _fieldLookup as IStaticFieldLookup);
        var sizeofTypes = SizeOfTypeFolding.Apply(
            sharedSlots.Method,
            _fieldLookup as IStaticFieldLookup);
        var sharedFieldsFinal = SharedGenericFieldFolding.Apply(sizeofTypes.Method, _fieldLookup);
        Trace("sharedFieldsFinal", sharedFieldsFinal.Method);
        var expressions = AvailableExpressionCse.Apply(sharedFieldsFinal.Method);
        var cleanedEnd = DeadLocalElimination.Apply(expressions.Method).Method;
        var addedEnd = CollectionAddFolding.Apply(cleanedEnd, _fieldLookup);
        var typeHandlesEnd = TypeHandleFolding.Apply(addedEnd.Method);
        var loadsAfterTypeofEnd = FoldAfterResolvedTypeHandles(typeHandlesEnd.Method);
        var helpersEnd = RuntimeHelperCallFolding.Apply(
            loadsAfterTypeofEnd,
            _fieldLookup as IStaticFieldLookup,
            _fieldLookup as IFieldInitializerData);
        var atomicsEnd = BoundHelperFolding.FoldAtomics(helpersEnd.Method, _fieldLookup);
        // 对象头比类型（`o->klass == T`）写成 `o.GetType() == typeof(T)`：类检查、密封强转的抛出识别都按 klass 读认形状，要在它们全部跑完之后。
        var exactTypesEnd = RuntimeHelperCallFolding.FoldExactTypeTests(atomicsEnd.Method, _fieldLookup as IInstanceFieldLookup);
        // helper 具名之后，get_instance_field_data_pointer 才稳定成
        // call.unknown(this, &klass->fields[i])。早趟看的还是拆开的 load。
        var sharedFieldsAfterHelpers = SharedGenericFieldFolding.Apply(
            exactTypesEnd,
            _fieldLookup);
        var copiesAfterSharedFields = ValueTypeCopyFolding.Apply(
            sharedFieldsAfterHelpers.Method,
            _fieldLookup);
        var allocatedEnd = AllocationCtorFolding.Apply(
            copiesAfterSharedFields.Method,
            _dispatchResolver as INamedMethodResolver,
            _fieldLookup);
        var classReadyEnd = ClassInitGuardFolding.Apply(allocatedEnd.Method);
        var emptyEnd = ArrayEmptyFolding.Apply(
            classReadyEnd.Method,
            _fieldLookup as IStaticFieldLookup);
        Trace("emptyEnd", emptyEnd.Method);
        var closuresEnd = DisplayClassLambdaFolding.Apply(emptyEnd.Method, _closures);
        Trace("closuresEnd", closuresEnd.Method);
        var cachedEnd = LambdaCacheCellFolding.Apply(closuresEnd.Method);
        // 内联进来的泛型便捷重载 `M(typeof(T)) as T`：声明类型上确有 `M<T>()` 时写回泛型调用。
        var genericTypeofs = GenericTypeofCallFolding.Apply(cachedEnd.Method, _dispatchResolver as INamedMethodResolver);
        // 一枚寄存器既当整颗小结构体又当它的 0 号字段：把"结构体赋给枚举字段"改成 `x.First`。
        var projected = FirstFieldProjectionFolding.Apply(genericTypeofs.Method, _fieldLookup as IValueTypePartLookup);
        Trace("projected", projected.Method);
        // LTO 死实参消除留下的接收者（`text.Check(text)`）：类型已经稳定，按继承链确定对不上就换回 this。
        var receivers = DeadReceiverFolding.Apply(projected.Method, _fieldLookup);
        // 指针递增的数组遍历：要等数组类型稳定下来才认得出「数组 + 常量」，所以放在末尾。
        Trace("receiversEnd", receivers.Method);
        var cursors = ArrayCursorFolding.Apply(receivers.Method, _fieldLookup);
        Trace("cursors", cursors.Method);
        // get_Chars 常在末趟 getter CSE 才露出来；整宽相与要等它之后再剥，
        // 随后身份拷贝才能把 `t = c` 代回比较。
        var masks = IntegerWidthMaskFolding.Apply(cursors.Method, _fieldLookup as IInstanceFieldLookup);
        Trace("masks", masks.Method);
        var identityCopies = IdentityCopyFolding.Apply(masks.Method);
        Trace("identityCopies", identityCopies.Method);
        // 条件此时才完全折成 `arr.Length <= i` / `x == null` 的样子（Length 读、身份拷贝都到位了），
        // 之前几趟看到的还是局部旗标；最后再认一遍隐式检查。
        var elidedEnd = ImplicitCheckFolding.Apply(identityCopies.Method);
        Trace("elidedEnd", elidedEnd.Method);
        // 末趟才稳定的 `default - N` / writeback(default, -N) 开帧：早趟
        // FrameVariableRecovery 还看不见丢失的 sp。字段赋值的类型这时也能从
        // lookup 补上。
        var framedEnd = _fieldLookup is null
            ? elidedEnd.Method
            : FrameVariableRecovery.Apply(elidedEnd.Method, _fieldLookup, jumpTables).Method;
        // 末趟开帧之后 foreach 的 fp+off / 复用 x8 到达定义才齐。
        Trace("framedEnd", framedEnd);
        var enumeratorsEnd = EnumeratorUseFolding.Apply(framedEnd, _fieldLookup);
        Trace("enumeratorsEnd", enumeratorsEnd.Method);
        // 帧读都收成局部之后，没人读的帧格上的写（开帧清零之类）删掉。
        var unreadFrame = FrameAddressSlotFolding.RemoveUnreadStores(enumeratorsEnd.Method, _fieldLookup);
        Trace("unreadFrame", unreadFrame.Method);
        var incomingEnd = RecoverIncomingStackArguments(unreadFrame.Method);
        var landingPadsEnd = CxxLandingPadFolding.Apply(incomingEnd);
        Trace("landingPadsEnd", landingPadsEnd.Method);
        var final = UnassignedStateMachineFieldFolding.Apply(landingPadsEnd.Method, _fieldLookup).Method;
        Trace("stateFieldsEnd", final);
        // sealed 强转展开出的「为空存空、否则存值」两臂合成一次赋值，订阅 `obj.f += h` 才不带钻石。
        // 合成之后写屏障恢复出的那次字段写与它紧挨着、值相同，删掉重复的那句。
        var nullGuarded = RedundantFieldCopyFolding.DropRepeatedStores(NullGuardedCopyFolding.Apply(final).Method).Method;
        Trace("nullGuarded", nullGuarded);
        var collapsed = StraightLineMerge.Apply(EmptyBranchCollapse.Apply(nullGuarded, jumpTables), jumpTables);
        Trace("collapsed", collapsed);
        // 具名调用这时才带上 metadata 形参。大于 16 字节的值类型按地址传入，
        // 早一趟帧恢复还把它当成 sp+N。只补这一类槽，不再重扫 sret。
        var passedByValue = _fieldLookup is null
            ? collapsed
            : FrameVariableRecovery.ApplyPassedByValue(collapsed, _fieldLookup).Method;
        // 具名 leftover 之后：共享泛型 Find 才带上 List<T> 主机；
        // default(T).ctor(args) 才收成 new T(args)。再跑一遍 load 才能把
        // Find 结果上的实例字段折掉。
        TraceStage("x01_passedByValue", passedByValue);
        var sharedNamed = SharedGenericUseFolding.Apply(passedByValue);
        var sharedFieldsNamed = SharedGenericFieldFolding.Apply(sharedNamed.Method, _fieldLookup);
        var stackCtorsNamed = StackValueTypeCtorFolding.Apply(sharedFieldsNamed.Method, _fieldLookup);
        var loadedNamed = FoldAfterResolvedTypeHandles(stackCtorsNamed.Method);
        loadedNamed = FirstFieldProjectionFolding.ApplyValueLifts(loadedNamed, _fieldLookup as IValueTypePartLookup).Method;
        // 具名 leftover / 泛型 T 闭合之后，两寄存器返回的 lane 链才能按字段拆。
        var laneReturnsNamed = RegisterLaneReturnFieldFolding.Apply(
            loadedNamed,
            _fieldLookup,
            _abi);
        // 晚到的 <c>tmp = new T(...); goto join</c> 必须在 reconstruct 把汇合
        // <c>return tmp</c> 收成 <c>return src</c> 之前沉成各臂 return，否则
        // Array 臂的 NewObject 会变成死代码，整段落到 Object 臂的返回值。
        var returnsNamed = ReturnJoinFolding.Apply(laneReturnsNamed.Method);
        var reconstructedNamed = ValueTypeReconstructFolding.Apply(
            returnsNamed.Method,
            _fieldLookup);
        var cleanedNamed = DeadLocalElimination.Apply(reconstructedNamed.Method).Method;
        // 末趟 reconstruct / load 可能又把 helper 链拼回来；字段表下标
        // 这时才稳定，再收一次 get_instance_field。
        TraceStage("x02_reconstructedNamed", reconstructedNamed.Method);
        var sharedFieldsLast = SharedGenericFieldFolding.Apply(cleanedNamed, _fieldLookup);
        var sizeofLast = SizeOfTypeFolding.Apply(
            sharedFieldsLast.Method,
            _fieldLookup as IStaticFieldLookup);
        var copiesLast = ValueTypeCopyFolding.Apply(sizeofLast.Method, _fieldLookup);
        // 具名 leftover 之后，NEON fcmgt+bif 才稳定成 Min/Max/Clamp。
        var ieeeNamed = Arm64IeeeFloatFolding.Apply(copiesLast.Method);
        var clampedNamed = FloatClampFolding.Apply(ieeeNamed.Method, exactMinMax: true);
        var mathfNamed = MathFToMathfFolding.Apply(clampedNamed.Method, _fieldLookup as IMethodDeclarationLookup);
        // Clamp / 强度折完之后，1/30 这种 rodata 分数才稳定出现在 float 用法上。
        var pooledNamed = ConstantPoolFolding.Apply(mathfNamed.Method, _constants, _abi, _fieldLookup);
        // Clamp/exp2 收完后，insert nest 才能按返回/赋值的 HFA 槽数拼回去。
        TraceStage("x03_pooledNamed", pooledNamed.Method);
        var packedNamed = HfaValuePacking.RewriteConstructed(
            pooledNamed.Method,
            _abi,
            _fieldLookup as IValueTypePartLookup);
        // splat / 打包之后，fcmeq+bit 的两侧才是同一个标量，Inf 冲洗才能消掉。
        var ieeeAfterPack = Arm64IeeeFloatFolding.Apply(packedNamed);
        // insert nest 收成 ctor / 标量之后，三分量平方和才看得见字段。
        var magnitudesNamed = Vector3MagnitudeFolding.Apply(ieeeAfterPack.Method, _fieldLookup as IMethodDeclarationLookup);
        // 具名 leftover / 数组元素字段写齐了之后，字段接收者上的
        // 写槽 + AddWithResize 才能收成 Add。早趟 ListLocals 还是空的。
        var addedNamed = CollectionAddFolding.Apply(magnitudesNamed.Method, _fieldLookup);
        // lambda / 具名 leftover 之后，没用掉的 GetInvocationList 才稳定是
        // Action 上的 0 元 Invoke。早趟接收者还经常没定型。
        var invokedLast = DelegateInvokeFolding.Apply(
            addedNamed.Method,
            _dispatchResolver,
            _delegateSignatures,
            _fieldLookup);
        // 共享泛型状态机的 <c>1__state</c> 常在末趟才从
        // <c>load.unknown(this)</c> 露出来，必须在 Array.Empty 之前再收一次。
        var stateLast = UnassignedStateMachineFieldFolding.Apply(
            invokedLast.Method,
            _fieldLookup);
        // 帧槽 / 字段投影可能在 emptyEnd 之后才把 rgctx 链绑成
        // EmptyInternalEnumerator.Value，末趟再收一次才是 Array.Empty。
        TraceStage("x04_invokedLast", invokedLast.Method);
        var emptied = ArrayEmptyFolding.Apply(
            // ldp 读出来的两格（compound_part）到这里才认得出是同一颗值，两寄存器的汇合再并一次。
            RegisterPairPhiMerging.Apply(RegisterValuePhiTyping.Apply(UnreadValueLocalStores.Apply(BooleanShiftTyping.Apply(SimdMaskTestFolding.Apply(LaneBeyondValueFolding.Apply(LaneInsertedValueFolding.Apply(stateLast.Method, _fieldLookup), _fieldLookup), _constants)))), _fieldLookup).Method,
            _fieldLookup as IStaticFieldLookup).Method;
        // 末趟字段名（含开放 T 上的 <model>k__BackingField）齐了之后，
        // 再走一遍嵌套值类型位移。早趟宿主还是 T 时 load.compound(model, 256)
        // 对不上 Settings.curves。同构 SIMD 尾巴收成起点字段之后，
        // 相邻 compound_part 还要再读一次。
        var nestedLast = NestedValueFieldFolding.Apply(emptied, _fieldLookup);
        var fielded = nestedLast.Folded == 0
            ? nestedLast.Method
            : FoldAccessPathsThenLegacy(nestedLast.Method, includeStores: false, includeLoads: true, runSolver: false);
        // 具名 leftover 之后 Peek / 形参类型才齐，整数 GPR 里的类指针再写回一次。
        var referencesLast = ReferenceLocalRetyping.Apply(fielded, _fieldLookup);
        fielded = referencesLast.Folded == 0
            ? referencesLast.Method
            : FoldAccessPathsThenLegacy(referencesLast.Method, includeStores: false, includeLoads: true, runSolver: true);
        var scalarSlotsLast = ScalarAddressSlotFolding.Apply(
            fielded,
            _fieldLookup as IValueTypePartLookup);
        fielded = scalarSlotsLast.Method;
        var beforeLastStore = fielded;
        fielded = FoldAccessPathsThenLegacy(fielded, includeStores: true, includeLoads: false, runSolver: false);
        if (!ReferenceEquals(fielded, beforeLastStore) || scalarSlotsLast.Folded > 0)
        {
            fielded = FoldAccessPathsThenLegacy(fielded, includeStores: false, includeLoads: true, runSolver: false);
        }
        // 结构体首字段改回 List 之后，元素写才变成 arr[i] = item。
        // 这时才能和 AddWithResize 收成一次 Add。
        fielded = CollectionAddFolding.Apply(fielded, _fieldLookup).Method;

        // 非 HFA 大结构体按字段抄写：地址 SSA 并到标量 / this 上之后，
        // 对应字段会留下 load.compound / 整颗值 / 引用当 float。
        // 同块里已有两个对应字段时把 leftover 补回源字段，再 DCE 掉没人读的访存。
        TraceStage("x05_emptied", emptied);
        var fieldwise = FieldwiseValueCopyFolding.Apply(fielded);
        // 数组元素 / 字段写折成 arr[i].x 之后，ToPointer(arr)+off 没人读。
        // 不能只在 fieldwise 真折过时才 DCE，否则地址残渣会留到发射。
        fielded = DeadLocalElimination.Apply(
            fieldwise.Folded > 0 ? fieldwise.Method : fielded).Method;

        TraceStage("x06_fielded", fielded);
        fielded = ScalarSlotWideSpillFolding.Apply(fielded);
        var leftover = HfaValuePacking.FoldLeftoverLanes(
            fielded,
            _abi,
            _fieldLookup as IValueTypePartLookup,
            out var retypedFrameSpills);
        // 重复填进构造器的 f128 拆成 lane 之后，Hamilton 积才能看见分量。
        TraceStage("x07_leftover", leftover);
        var productsAfterLanes = QuaternionMultiplyFolding.Apply(leftover);
        // leftover 才把帧上 16 字节 HFA 溅出定成 Color / Vector4。
        // 只在真的重定了溅出时重跑帧槽，避免拆开已经折好的 sret memcpy。
        if (_fieldLookup is null || retypedFrameSpills == 0)
        {
            return Finish(productsAfterLanes.Method, request, jumpTables, cancellationToken);
        }

        TraceStage("x08_productsAfterLanes", productsAfterLanes.Method);
        var recovered = FrameVariableRecovery.Apply(productsAfterLanes.Method, _fieldLookup, jumpTables);
        if (recovered.Folded == 0)
        {
            // 保留前一步已折好的四元数乘积，不能静默回退丢弃 productsAfterLanes。
            return Finish(productsAfterLanes.Method, request, jumpTables, cancellationToken);
        }

        var spilledCopies = ValueTypeCopyFolding.Apply(recovered.Method, _fieldLookup);
        return Finish(IdentityCopyFolding.Apply(spilledCopies.Method).Method, request, jumpTables, cancellationToken);
    }

    /// <summary>
    /// 同一段 sret 缓冲反复构造值类型之后，丢掉的转换要接回元素存储，
    /// <c>new T[,]</c> 不能停在 <c>System.Array</c> 上。
    /// </summary>
    private SemanticMethod Finish(
        SemanticMethod method,
        MethodAnalysisRequest request,
        JumpTableRegistry? jumpTables = null,
        CancellationToken cancellationToken = default)
    {
        cancellationToken.ThrowIfCancellationRequested();
        TraceStage("f01_finishEntry", method);
        if (EnginesEnabled)
        {
            // 下面按字段布局解寄存器切片：接收者这时才定了型的调用先按它的闭合实例代换，接结果的局部不能还是相同代码折叠记下的那份实例。
            method = GenericReceiverSignatureTyping.Apply(method, _fieldLookup as IMethodReturnTypeLookup);
            // 形参这时才是闭合的值类型：交进去的若是首字段是它的另一颗整值，实参是那个字段。
            method = FirstFieldProjectionFolding.ApplyValueArguments(method, _fieldLookup).Method;
            // 复用的值类型局部：使用点按到达的那次调用的返回类型查字段，
            // 不能按后来写进同一号的另一种结构体。
            method = ReachingCallReturnTyping.Apply(method, _fieldLookup);
            if (Engine("unify"))
            {
                method = LocalTypeUnification.Apply(method).Method;
            }

            TraceStage("f02_unified", method);

            if (Engine("access"))
            {
                // 寄存器里的小值类型被当标量读（整颗当首字、移位、高位字、截断）：按字节偏移 + 消费处的宽度先解成字段，
                // 访问路径折叠只按整字 lane 找，量不出这种半字。
                // 方法自己的 ref / out 形参：整宽零偏移的读写就是对形参本身的读写。
                method = ByRefParameterAccessFolding.Apply(method, _fieldLookup).Method;
                // 先选地址再读（c ? &a.f : &b.g）的一次读拆进两臂，访问路径折叠才认得出两个字段。
                var splitLoads = ConditionalAddressLoadFolding.Apply(method);
                // 前段那一趟时臂上的基址还没定型（`p = arr + 32 + i * 8` 的 arr 还是整数）：现在数组元素的地址认得出了。
                var phiLoads = AddressPhiLoadFolding.Apply(splitLoads.Method, (_fieldLookup as IStaticFieldLookup)?.StaticFieldsDisplacement, _fieldLookup);
                // 前段运行 PhiAddressLoadSplitting 时 writeback / 接收者类型可能尚未落地：基址已定型后再运行一次 φ 地址拆/选择器降级。
                var phiSplitLate = PhiAddressLoadSplitting.Apply(phiLoads.Method);
                // 两臂上的读这时才看得出落在哪：静态存储基址上的相邻两格（`c ? T.a : T.b`）要按读的这一套解。
                TraceStage("f03a_phiLoads", phiSplitLate.Method);
                method = splitLoads.Folded + phiLoads.Folded + phiSplitLate.Split > 0 ? UnknownLoadFolding.Apply(phiSplitLate.Method, _fieldLookup).Method : phiSplitLate.Method;
                TraceStage("f03b_unknownLoads", method);
                // 通用寄存器里整颗装着一颗小值类型的整数局部（φ 的另一路是 0，即 default）先按值类型定型，切片才落得到字段上。
                method = RegisterValueLocalTyping.Apply(method, _fieldLookup).Method;
                method = RegisterWordFieldFolding.Apply(method, _fieldLookup).Method;
                method = AccessPathFolding.Apply(method, _fieldLookup).Method;
                // 一条宽读读了几个相邻字段：令牌落在第一个字段上之后，超出它的 lane 落到后面的字段。
                method = AdjacentFieldLaneFolding.Apply(method, _fieldLookup).Method;
                // 这一趟才解出来的字段（寄存器里整颗当 int 传的 LayerMask → m_Mask）也可能是内联访问器读写的私有字段。
                method = InlinedGetterFolding.Apply(method, _getters).Method;
                method = InlinedSetterFolding.Apply(method, _getters).Method;
            }

            TraceStage("f03_access", method);
        }
        // 末趟字段/换位才会露出 `v.x - 0f`、`0f - x` 以及折完常量基址的只读查表。早一趟强度折叠看不见。
        method = IntegerBitsFolding.Apply(IntegerStrengthFolding.Apply(method).Method);
        if (_constants is not null)
        {
            var tablesFinal = ConstantLookupFolding.Apply(method, _constants, _fieldLookup as IUsageAddressLookup, jumpTables);
            if (tablesFinal.Folded > 0)
            {
                method = tablesFinal.Method;
            }
        }

        TraceStage("f04_strength", method);
        var addressed = ValueTypeAddressReceiverFolding.Apply(method, _fieldLookup).Method;
        TraceStage("f05_addressed", addressed);
        var stored = DiscardedConversionStoreFolding.Apply(addressed).Method;
        TraceStage("f06_stored", stored);
        var elements = ArraySetCallFolding.Apply(stored).Method;
        TraceStage("f08_elements", elements);
        var constructed = StringConstructorFolding.Apply(elements);
        // 放在强度折叠之后。帧上的下标若先收成局部，1 + i 会被收成常数，
        // 循环条件跟着消失。这里只把同一格的读写换成一颗局部，不再做常量折叠。
        TraceStage("f09_constructed", constructed);
        var temporaries = IntegerStackTemporaryFolding.Apply(DeadLocalElimination.Apply(constructed).Method);
        TraceStage("f10_temporaries", temporaries);
        if (!EnginesEnabled)
        {
            return temporaries;
        }

        // 引擎一的帧区域：地址不外泄的帧槽提升成局部。必须在最后——更早提升的话，强度折叠会把
        // 写多次的下标局部当常数（1 + i 收成 1），循环条件跟着消失。
        // 落地点识别都做完之后：对 catch 包装的零偏移读就是捕获的异常（e）。
        temporaries = CaughtExceptionLoadFolding.Apply(temporaries).Method;
        TraceStage("f11_caught", temporaries);

        // 引擎二 → 引擎一 的不动点：一层读解成字段后，字段类型就是下一层基址的硬事实（a.b.c、φ 合并的基址）。
        temporaries = SemanticPhaseRunner.RunFixpoint(
            temporaries,
            maxRounds: 4,
            current =>
            {
                var next = ReachingCallReturnTyping.Apply(current, _fieldLookup);
                var typed = Engine("solver") ? LocalTypeSolver.Apply(next, _fieldLookup) : new AccessPathFoldingResult(next, 0);
                var unified = Engine("unify") ? LocalTypeUnification.Apply(typed.Method) : typed;
                // 循环里的指针 / 字节偏移游标换成「基址 + 元素宽·下标」，访问路径才求得出经它们的地址。
                var substituted = Engine("access") && Engine("cursor") ? AccessPathFolding.SubstituteCursors(unified.Method, _fieldLookup) : unified;
                var accessLate = Engine("access") ? AccessPathFolding.Apply(substituted.Method, _fieldLookup) : substituted;
                if (accessLate.Folded == 0 && typed.Folded == 0 && unified.Folded == 0 && substituted.Folded == 0)
                {
                    return current;
                }

                return accessLate.Folded > 0 || substituted.Folded > 0
                    ? DeadLocalElimination.Apply(accessLate.Method).Method
                    : accessLate.Method;
            },
            cancellationToken: cancellationToken,
            stageName: "f12_solver");

        // 游标换元、强度削减与访问路径解出数组元素或条件偏移后（如 `colors[i] = load.compound(rodata)` 或
        // `load.unknown(rodataBase, cond ? 4 : 0)`），再给只读段常量一次折叠机会。
        if (_constants is not null
            && temporaries.Blocks.SelectMany(block => block.Statements).SelectMany(SemanticExpressionWalk.All)
                .Any(expr => expr is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.compound" or "load.unknown",
                    Arguments: [SemanticExpression.Constant or SemanticExpression.Binary { Operator: "+" }, ..]
                }))
        {
            var latePool = ConstantPoolFolding.Apply(temporaries, _constants, _abi, _fieldLookup);
            if (latePool.Folded > 0)
            {
                temporaries = DeadLocalElimination.Apply(latePool.Method).Method;
            }
        }

        temporaries = ByteOrderFolding.Apply(temporaries);
        // 循环右移写成两次移位的或之前先认「乘逆元、循环右移、和界比」的整除判断（n % d == 0）：Analyse 在整个语义阶段的最后，
        // 那时 ror 已经改写掉了（298 之后 game_4 ViewMain.CheckTaskDot 的 `BpState[i] % 10 == 0` 成了一串移位、整个条件拆散）。
        temporaries = DivisibilityTestFolding.Apply(temporaries).Method;
        temporaries = BitRotationFolding.Apply(temporaries);
        TraceStage("f12_solver", temporaries);
        var promoted = 0;
        var frame = Engine("frame") ? FrameSlotPromotion.Apply(temporaries, ref promoted, _fieldLookup) : temporaries;
        TraceStage("f13_frame", frame);
        var finished = promoted == 0 ? temporaries : DeadLocalElimination.Apply(frame).Method;
        // 嵌套 catch 的 ExceptionSupportStack<Exception*, N> __active_exceptions 计数槽 m_count 往往要到 FrameSlotPromotion
        // 才提升成局部（如 t50084），且 CaughtExceptionLoadFolding 也已把捕获异常落成 caught.exception()：此时做符号栈折叠。
        var activeExceptionsLate = CxxLandingPadFolding.FoldActiveExceptionStacks(finished);
        if (activeExceptionsLate.Folded > 0)
        {
            finished = DeadLocalElimination.Apply(activeExceptionsLate.Method).Method;
        }
        // 写进之后再没人读的帧上值类型局部的访存（sret 槽拷走之后又被写、尾巴清零）与死原始帧写：源码里没有，删掉。
        finished = DropDeadFrameStoresAndPromote(finished);
        // 接口 / 虚调用的目标是派发折叠后来才解出来的（降层之后那一趟还看不见 `g.GetEnumerator()`）：按接收者的闭合类型
        // 再代换一次签名，`foreach` 元素、`Current` 的结果才有实参（KeyValuePair<Vector3, int> 的 Value 在 12）。
        finished = GenericReceiverSignatureTyping.Apply(finished, _fieldLookup as IMethodReturnTypeLookup);
        finished = FirstFieldProjectionFolding.ApplyValueArguments(finished, _fieldLookup).Method;
        // 晚一拍的**宿主类型恢复**：残留访存的接收者在降层时没有托管类型，
        // 但语义 IR 完整后沿到达定义往回走能找到有类型的来源，就能用字段表收成成员访问
        // （与 lane 折叠同一个道理：判据不变，放到信息最全的时刻再跑）。
        var receiverTyped = LateReceiverTyping.Apply(
            finished,
            _fieldLookup,
            _fieldLookup is IStaticFieldLookup layout ? layout.ObjectHeaderSize ?? 0 : 0,
            staticFields: (_fieldLookup as IStaticFieldLookup)?.StaticFieldsDisplacement,
            staticLookup: _fieldLookup as IStaticFieldLookup);
        TraceStage("f14_receiver", receiverTyped.Method);
        // 地址加减收回引用类型时不一定新解析出字段，Typed 仍是 0。
        // 改过的方法必须留下，否则基址又变回 long。
        // 定型之前强度削减过的游标没有数组类型（`x14 = x14 + 32`），上面几趟按访问路径解不开它上面的整块读写，这里再解一次。
        var typedBases = !ReferenceEquals(finished, receiverTyped.Method);
        finished = receiverTyped.Method;
        if (typedBases)
        {
            finished = FoldTypedAccessPaths(finished, dceBeforeSolver: false);
        }

        TraceStage("f14a_typedAccess", finished);

        // 接收者到这里才有类型（foreach 里 `pair.Key` 的 T 要按枚举器的泛型实参代换）：`vtable[slot]` 的间接调用这时才认得出是哪个虚方法。
        if (typedBases)
        {
            finished = SemanticPhaseRunner.DceIfChanged(
                finished,
                VirtualDispatchFolding.Apply(finished, _dispatchResolver, _abi).Method);
        }

        if (receiverTyped.Typed > 0)
        {
            finished = DeadLocalElimination.Apply(finished).Method;
        }

        // CaughtExceptionLoadFolding / LocalTypeSolver 在更晚的阶段才把 catch 异常或局部定型成引用类型，
        // 之前未命中的 `o->klass == typeof(T)` 在这里再折一次。
        finished = RuntimeHelperCallFolding.FoldExactTypeTests(finished, _fieldLookup);

        // LocalTypeSolver / LateReceiverTyping / FoldExactTypeTests 晚一拍补全类型与精确类型测试后，
        // 再做一次流敏感类型收窄（occurrence typing），让被精确类型测试（含循环回边）支配的访存按派生类型解出字段。
        if (_fieldLookup is not null)
        {
            (long Table, long Depth)? hierarchy = _fieldLookup is IStaticFieldLookup
            {
                TypeHierarchyDisplacement: { } table,
                TypeHierarchyDepthDisplacement: { } depth
            }
                ? (table, depth)
                : null;
            var flowTyped = VirtualDispatchFolding.ApplyTypeFlow(finished, _fieldLookup, hierarchy);
            if (!ReferenceEquals(flowTyped, finished))
            {
                finished = FoldTypedAccessPaths(flowTyped, dceBeforeSolver: true);
                finished = SemanticPhaseRunner.DceIfChanged(
                    finished,
                    VirtualDispatchFolding.Apply(finished, _dispatchResolver, _abi).Method);
            }
        }

        // 上面晚一拍收成值类型元素 / 字段的整颗读，承接它的 q / d 局部还按寄存器定着 f128 / f64。
        finished = WholeValueReadRetyping.Apply(finished, _fieldLookup).Method;
        // 只按第 0 条 lane 当 float 用的 q / d 局部（寄存器在几条路上装过别的值，φ 的拷贝并成一颗 f128）收成 float。
        finished = LaneZeroLocalNarrowing.Apply(finished, _fieldLookup).Method;
        finished = CollectionAddFolding.Apply(finished, _fieldLookup).Method;

        // 接收者定型是**最后**给 `load.*` 结果补类型的一趟：`v0: Vector3 = load.compound(sp, 144)`
        // 里的 Vector3 到这里才出现。帧槽的候选表要"带类型的读"才建得出来，所以再收一次帧槽
        // （与 lane 折叠、接收者定型同一个道理：判据不变，放到信息最全的时刻再跑）。
        var lateFramedChanged = false;
        if (_fieldLookup is not null)
        {
            var lateFramed = FrameVariableRecovery.Apply(finished, _fieldLookup, jumpTables).Method;
            if (!ReferenceEquals(lateFramed, finished))
            {
                lateFramedChanged = true;
                finished = DeadLocalElimination.Apply(lateFramed).Method;
            }
        }

        TraceStage("f14b_lateFramed", finished);

        // 晚一拍的广播折叠：降层折过一次，但那一刻"事实"可能还没落地；
        // 语义 IR 完整之后再按到达定义证一次（详见 LaneBroadcastFolding 的说明）。
        // 折出来的标量可能让外层的链也变得可证 ⇒ 跑到不动点（上限 3 轮防意外）。
        var beforeBroadcast = finished;
        finished = SemanticPhaseRunner.RunFixpoint(
            finished,
            maxRounds: 3,
            current => LaneBroadcastFolding.Apply(current).Method,
            dceOnChange: true,
            cancellationToken: cancellationToken,
            stageName: "f14c_broadcast");
        var laneFoldedAny = !ReferenceEquals(finished, beforeBroadcast);

        // 广播折叠会把 `load.compound_part(聚合, k)` 折成标量、把 16 字节读收成 8 字节，
        // 于是又冒出一批**带类型的**读 ⇒ 再收一次帧槽（与上面那次同一个道理）。
        // 对象 / 数组上的成对读拆出来的标量读（`ldp s2, s3, [colors, #72]` 拆成 `load(colors, 72)`、`load(colors, 76)`：
        // iTween.ApplyColorToTargets 的 `colors[0, 2].b / .a`）以及 `lateFramed` 拆出成对写后新获得定型消费者的 `load.register_lane`
        // 同样要再按访问路径解一次，前面那次访问路径折叠时它们还是一次跨字段的成对读/未定型写。
        if ((laneFoldedAny || lateFramedChanged) && _fieldLookup is not null)
        {
            finished = SemanticPhaseRunner.DceIfChanged(finished, AccessPathFolding.Apply(finished, _fieldLookup).Method);
        }

        if (_fieldLookup is not null)
        {
            finished = SemanticPhaseRunner.DceIfChanged(finished, FrameVariableRecovery.Apply(finished, _fieldLookup, jumpTables).Method);
        }

        // 晚趟帧槽恢复刚刚把大结构体槽里的 HFA 字段（如 Color）落成带类型字段赋值（`t.backgroundColor = v0`）：
        // 若 v0 仍是只读段上的 `load.compound(page, off)`，此时再走一遍常量池折叠才能按目标字段类型解出 `new Color(…)`。
        if (lateFramedChanged && _constants is not null)
        {
            finished = SemanticPhaseRunner.DceIfChanged(
                finished,
                ConstantPoolFolding.Apply(finished, _constants, _abi, _fieldLookup).Method);
        }

        TraceStage("f14c_laneFramed", finished);

        // 读一颗**当时没有定义**的值（定义被前面的趟当死赋值消掉了）：整条读落成结果类型的
        // Default，不让发射器把 `default(T)` 当基址泄进产物（`load.unknown(default(float), 0)`
        // 那一族）。放在广播折叠之后——先把能折的折掉，剩下的才是真没有定义的。
        finished = SemanticPhaseRunner.DceIfChanged(finished, UndefinedReadFolding.Apply(finished).Method);

        // 最后一趟：帧暂存上的宽访存死写（sret 缓冲 / 按值实参槽之间的纯转发对拷）。
        // 放在这里是因为判据要的是**最终语句表**——早跑会被后面的折叠重新引入读者。
        // 删除后局部成死，交给同一趟的死局部消除收尾。
        finished = SemanticPhaseRunner.DceIfChanged(finished, FrameScratchDeadStore.Apply(finished).Method);

        // 无类型指针上的数组：klass 在运行期可以不唯一，但 Il2CppArray 的头是死的
        // （max_length@24 + vector@32）。同一基址同时走出这两样才整段收成 T[]。
        finished = SemanticPhaseRunner.DceIfChanged(finished, ArrayAbiWitnessFolding.Apply(finished, _fieldLookup).Method);

        // 帧上的值类型：位移是对象起点加字段偏移，只认本方法里出现过的值类型。
        finished = SemanticPhaseRunner.DceIfChanged(finished, FrameValueLayoutFolding.Apply(finished, _fieldLookup).Method);

        // 整颗写进存储之后又把第二个寄存器字原样写回偏移 8 的那一句（x0:x1 值类型分两次 str）。
        finished = SemanticPhaseRunner.DceIfChanged(finished, RedundantFieldCopyFolding.Apply(finished, _fieldLookup).Method);

        // 重叠宽拷贝里只盖填充（和紧接着被整颗重写的字段）或块内恒等回写的那一段。
        if (SemanticPhaseRunner.HasUnresolvedStores(finished))
        {
            var beforePadding = finished;
            finished = SemanticPhaseRunner.DceIfChanged(finished, PaddingStoreElimination.Apply(finished, _fieldLookup).Method);
            if (!ReferenceEquals(finished, beforePadding))
            {
                // 消掉重叠填充回写后，原本为该填充服务的栈溢出读/写变成死写，再清一次并把腾干净的标量帧槽提升成局部。
                finished = SemanticPhaseRunner.DceIfChanged(finished, FrameScratchDeadStore.Apply(finished).Method);
                if (Engine("frame"))
                {
                    var latePromoted = 0;
                    var promotedAfterPadding = FrameSlotPromotion.Apply(finished, ref latePromoted, _fieldLookup);
                    if (latePromoted > 0)
                    {
                        finished = DeadLocalElimination.Apply(promotedAfterPadding).Method;
                    }
                }
            }
        }

        // 下标还挂在地址上的数组元素（ptr.add(A, I << k)[c]）：步长等于元素大小就收成 A[I + c]。
        finished = ArraySubscriptNormalization.Apply(finished, _fieldLookup).Method;

        // 寄存器里按值放着的小结构体做 `>> 8k` 取字段：移位后正好只剩偏移 k 处那个字段。
        var shiftedFields = RegisterValueFieldShiftFolding.Apply(finished, _fieldLookup);
        if (shiftedFields.Folded > 0)
        {
            // 先算好放进局部的那一段（`t = (c >>u 8) & 0xFFFFFF`，读处才截 / 掩）在读处改成字段之后没人读了。
            // 新认出的字段可能是私有的（Vector2Int.m_Y），和前面一样写回它的属性。
            finished = InlinedGetterFolding.Apply(DeadLocalElimination.Apply(shiftedFields.Method).Method, _getters).Method;
        }

        // 完整共享泛型的 `memcpy(il2cppRetVal, &result, sizeof(T)); return`：到这里那次拷贝之后才紧跟着 return。
        finished = DisplayClassLambdaFolding.DropUnreadDisplayObjects(LaneBeyondValueFolding.Apply(BooleanMaskFolding.Apply(SharedGenericReturnFolding.Apply(finished, _fieldLookup).Method), _fieldLookup));
        finished = Arm64IeeeFloatFolding.FoldLeftoverMaskSelects(ReferenceLocalRetyping.StaleByRefLocals(finished));

        // 一元 HFA（只有一个 float / double 字段的值类型）整颗就是 s0 / d0：浮点值落在要这种值类型的位置上，写成按那个字段的构造。
        // 比较读回首个成员之后，`fcmp s0, s3; fcsel s0, s0, s3, mi` 这一路才和别的 lane 一样是一次 Min。
        finished = Arm64IeeeFloatFolding.Apply(ScalarViewOfWholeValueFolding.Apply(SingleLaneHfaFolding.Apply(finished, _fieldLookup).Method, _fieldLookup)).Method;

        // Box(klass, &t) 的 &t 到帧槽恢复之后才是值类型局部 t：前面几轮装箱折叠没看到，这里补收。
        finished = ValueBoxFolding.FoldRecoveredPayloads(finished, _fieldLookup).Method;

        // 汇合点上的两格寄存器值到这里再认一次：各条来路上两格的读法这时才收齐（拆箱那一路的第 0 格前面被收成了整颗值、
        // 第 1 格还是成对读的一路，中途那一遍对不上）。先按来路认整颗，认不出的才轮到下面按字段拼。
        finished = SemanticPhaseRunner.DceIfChanged(
            finished,
            JoinedRegisterLaneFolding.Apply(RegisterLanes.KeepRegisterWordReads(finished, _fieldLookup), _fieldLookup, _abi).Method);

        // 反方向：通用寄存器里按位拼出来的小结构体（Color32 的 bfi / orr）写进那种类型的位置，写成按字段的构造。
        var constructedFields = RegisterValueConstructionFolding.Apply(finished, _fieldLookup);
        if (constructedFields.Folded > 0)
        {
            // 按字段拼出来的构造实参是从源值上截出来的字节（`new Color32((byte)c.rgba, (byte)(c.rgba >> 8), …)`）：按移位取字段再收一次；
            // 若在 Box(klass, payload) 里新构出了目标结构体（如 RewardCurrency），同步补收一次装箱。
            // 拼位的中间局部（`int t = (g & 255) << 8 | …`）这会儿没人读了。
            var shiftedConstructed = RegisterValueFieldShiftFolding.Apply(constructedFields.Method, _fieldLookup).Method;
            var unboxedConstructed = ValueBoxFolding.FoldRecoveredPayloads(shiftedConstructed, _fieldLookup).Method;
            finished = DeadLocalElimination.Apply(unboxedConstructed).Method;
        }

        // 连填充一起写的零写（起点落在填充上、只盖住随后整颗赋值的字段的一部分，或几次合起来才盖满一个字段）：删掉或合成按字段的清零。
        finished = SemanticPhaseRunner.DceIfChanged(finished, PaddingStoreElimination.FoldPaddingZeroStores(finished, _fieldLookup).Method);

        // 拆箱之后才读出来的基元字段（`((double)value).m_value`，UnknownLoadFolding 晚于前面那次）：再收一次，就是那颗值本身。
        // 单字段包装结构体在标量替换/闭包展平后露出的 `dst:val S = src:val S.soleField` 与原始位/算术运算一并还原。
        finished = PrimitiveValueFieldFolding.ApplySingleFieldStructCopies(PrimitiveValueFieldFolding.Apply(finished), _fieldLookup);
        finished = PrimitiveValueFieldFolding.ApplySingleFieldWrapperOps(finished, _fieldLookup);
        // 晚一拍构造/帧前递（如 FrameCopyPropagation 把 8B 槽前递成 `(long)((ulong)(uint)s.Length << 32)` 再由
        // RegisterValueConstructionFolding 拆出 `cast(num)` 与 `cast((ulong)num >> 32)`）之后再做一次已知零位/移位折叠。
        finished = SemanticPhaseRunner.DceIfChanged(finished, IntegerBitsFolding.Apply(finished));
        TraceStage("f14d_beforeSlice", finished);
        // 到这里还留着的宽写：从目标的叶子字段出发，按字节切每条 lane 里的值（常量位、值类型值的叶子、从源结构体读出的一段），能并回整颗就并。
        // 切开之后，只为那条写算地址的局部（每轮前进的字节游标、`arr + cursor`）没人读了。
        var slicedLeftover = AccessPathFolding.SliceLeftoverStores(finished, _fieldLookup, _constants);
        finished = SemanticPhaseRunner.DceIfChanged(finished, slicedLeftover.Method);
        // 之前为宽写（如 16B `stur q` 写 12B `Vector3` + 邻近分量）暂缓折叠的常量池 `load.compound` 在宽写切开后已无宽用处，补跑一次常量池折叠。
        if (slicedLeftover.Folded > 0 || SemanticPhaseRunner.HasUnresolvedLoads(finished))
        {
            finished = SemanticPhaseRunner.DceIfChanged(
                finished,
                ConstantPoolFolding.Apply(finished, _constants, _abi, _fieldLookup).Method);
        }
        // 晚趟切片拆出逐字段拷贝后，若已覆盖同一源结构体全部字段，合并回整颗赋值 `dst = src`（避免只读结构体字段触发 CS0191）。
        finished = SemanticPhaseRunner.DceIfChanged(finished, UnknownStoreFolding.CoalesceCompleteValueCopies(finished, _fieldLookup, finished.Method.DeclaringType).Method);
        // 晚趟零写折叠（PaddingZeroStoreFolding / UnknownStoreFolding / SliceLeftoverStores）把宽清零拆成逐字段写零之后，
        // 若同块内零写已盖满整颗值类型容器（含嵌套结构体如 CancellationTokenRegistration），再并回整颗 default(T)。
        finished = SemanticPhaseRunner.DceIfChanged(finished, WholeValueZeroing.Apply(finished, _fieldLookup).Method);
        TraceStage("f14e_sliced", finished);

        // 到这里还留着的 lane 读：按它读的是那颗值的哪几个字节解（值类型按布局落到叶子、插入链、比自己宽的字段读）。
        var laneReads = AccessPathFolding.ResolveLeftoverLaneReads(finished, _fieldLookup, _constants);
        if (laneReads.Folded > 0)
        {
            // 新认出的字段可能是盖住整颗值的联合成员（4 字节的 lane 读落到 Color32.rgba 上）：读它再移位 / 截断取出的字节是别的字段，
            // 前面那次按移位取字段的折叠在它出现之前就跑过了，再收一次。
            var shiftedAgain = RegisterValueFieldShiftFolding.Apply(laneReads.Method, _fieldLookup).Method;
            // 晚趟按 lane 拆解出 `arm64.ushll` 打包布尔或 2-lane `fsqrt` 之后，再折一次掩码条件与 Vector3.magnitude。
            var maskedAgain = SimdMaskTestFolding.Apply(shiftedAgain, _constants);
            var magnitudesAgain = Vector3MagnitudeFolding.Apply(maskedAgain, _fieldLookup as IMethodDeclarationLookup).Method;
            // 读它的那颗向量局部这会儿可能没人读了；新认出的字段可能是私有的（Rect.m_Width），和前面一样写回它的属性。
            finished = InlinedGetterFolding.Apply(DeadLocalElimination.Apply(magnitudesAgain).Method, _getters).Method;
        }

        // 末尾剩余 lane 读落成具名字段（x/y/z/w）且宽写已重切成四条字段写之后，再收一次 Hamilton 积。
        finished = SemanticPhaseRunner.DceIfChanged(finished, QuaternionMultiplyFolding.Apply(finished).Method);

        // 每条残留访存单独问字段表。多个字段对上同一位移时由模型留一个。
        // 状态机的 MoveNext 不单独发出，折回宿主后还会再走这一趟：那时 await / yield 的结果已按宿主的元数据定型
        // （共享泛型的 GetResult 在这里只剩擦掉的 object），在这里凭方法里出现过的类型猜字段只会猜错。
        // 几个 `x is D` 分支并成一块的尾巴先按入边拆开：每条路上的类型是证出来的，不用猜。
        finished = TypeTestedTailSplitting.Apply(finished, _fieldLookup);
        TraceStage("f14f_beforeLeftovers", finished);
        var leftovers = IsStateMachineBody(finished)
            ? new LeftoverSiteChoiceResult(finished, 0)
            : LeftoverSiteChoice.Apply(
                finished,
                _fieldLookup,
                _dispatchResolver as INamedMethodResolver);
        if (leftovers.Folded > 0)
        {
            finished = leftovers.Method;
        }

        // LLVM 栈槽着色 + 尾合并产生的「死前覆写栈地址 φ」（如 B51: p=sp+192; B54: p=sp+208; B55: p=default; p..ctor(...)）：
        // 在死原始帧写清理之前将其提升为独立值类型局部，连带解除前序死栈溢出对 sp 帧基址的假存活。
        var deadStackPhis = StackValueTypeCtorFolding.PromoteDeadOverwriteStackPhis(finished, _fieldLookup);
        if (deadStackPhis.Folded > 0)
        {
            finished = DeadLocalElimination.Apply(deadStackPhis.Method).Method;
        }

        // 晚一拍虚调用（如 catch 里的 e.Message）至此已解开：再扫一次死原始帧写（例如 FinallyHelper 内联后残留的
        // 指向 __leave_target 的死捕获指针写），解除假逃逸后再把暴露出来的标量帧槽提升成局部。
        finished = DropDeadFrameStoresAndPromote(finished);

        // 收尾阶段（f03_access..f14_receiver）把剩余 load.unknown / load.compound_part 解成字段访问后，
        // 再跑一次隐式检查折叠，把先前因解引用尚未落地而滞留的空检查 / 越界检查及其守卫局部一并收掉。
        var lateImplicitChecks = ImplicitCheckFolding.Apply(finished);
        if (lateImplicitChecks.Folded > 0)
        {
            finished = StraightLineMerge.Apply(DeadLocalElimination.Apply(lateImplicitChecks.Method).Method, jumpTables);
        }

        // 前面那轮 TrivialBranchFolding 之后，后面的趟又掏空了一些检查块（存进 object[] 之前的协变检查只剩
        // `if (v == null) B else goto B`）：结构化之前再合并一次两臂汇到同一处的空分叉，否则结构化留下 `if (v != null) { }`
        // 夹在数组元素写之间。
        finished = ConditionCodeFolding.TypeReferenceSelects(EmptyBranchCollapse.FoldTrivialBranches(finished).Method, _fieldLookup as IInstanceFieldLookup);
        finished = ValueSlotWebSplitting.RetypeConstantScalarValueSlots(finished, _fieldLookup);
        // 中间各趟新造的局部（拆网、抄尾巴）还按寄存器宽定型：发射前把装指针的局部再统一定一次，声明与每次出现一致。
        finished = UnmanagedPointerTyping.Apply(finished, _fieldLookup);
        // 字段读这时才定成 float 的位型谓词再收一次；剩下的位型写成 BitConverter 调用（本游戏声明了才写）。
        finished = FloatBitPatternFolding.Apply(finished, _fieldLookup as IMethodDeclarationLookup, spellLeftovers: true).Method;
        // 跨分支合并滞留为 Conflict / 整数位型（如 0x3F800000 / 0x3F000000）但全部消费者均要求 float/double 的局部按位还原为浮点常量。
        finished = FloatBitPatternFolding.FoldFloatBitPatternLocals(finished, _fieldLookup).Method;
        // 判等的常量按另一侧最终的类型读（32 位带符号整数 / 枚举的位型常量是负数）：结构化按值域求判定树前要一致。
        finished = ComparisonConstantSignedness.Apply(finished);
        cancellationToken.ThrowIfCancellationRequested();
        GuardExpressionDepth("f15_finished", finished);
        TraceStage("f15_finished", finished);
        AccessPathFolding.ReportResidue(finished, _fieldLookup);
        return finished;
    }

    /// <summary>
    /// 入栈实参收成 <c>Parameter</c> 之后，<c>x = name</c> 那种抄写交给
    /// 身份拷贝消掉，避免发射里还留一格只写过一次的局部。
    /// </summary>
    private SemanticMethod RecoverIncomingStackArguments(SemanticMethod method)
    {
        var incoming = IncomingStackArgumentFolding.Apply(method, _abi, _fieldLookup);
        return incoming.Folded == 0
            ? method
            : IdentityCopyFolding.Apply(incoming.Method).Method;
    }

    /// <summary>
    /// 源码里的表达式嵌套不会超过几十层；il2cpp 内联的数学 / 链式调用也到不了几百。到了这个数
    /// 一定是某趟把定义链接成了环、每趟代入再翻一倍——继续往下走只会在递归改写里把整个进程的栈
    /// 用光，而栈溢出 catch 不住，会把整个镜像的导出一起带走。趟间量一次，超限就按"该方法失败"
    /// 抛出，其余方法照常。
    /// </summary>
    private const int MaxExpressionDepth = 1024;

    /// <summary>评估用开关：<c>IL2CPP_ENGINES=off</c> 时跳过通用引擎，用同一份二进制做 A/B 对比。</summary>
    /// <summary>二分用：IL2CPP_ENGINE_SKIP=slot,solver,unify,access,frame 逐个关掉引擎组件。</summary>
    private static readonly HashSet<string> SkippedEngines =
        (Environment.GetEnvironmentVariable("IL2CPP_ENGINE_SKIP") ?? string.Empty)
            .Split(',', StringSplitOptions.RemoveEmptyEntries | StringSplitOptions.TrimEntries)
            .ToHashSet(StringComparer.OrdinalIgnoreCase);

    /// <summary>
    /// 与 Run 里的 <c>Trace</c> 同格式的阶段 dump，给 <see cref="Finish"/> 这种
    /// 局部函数够不到的深处用（<c>IL2CPP_TRACE_SEMANTIC=all</c> 时打印整份语义 IR）。
    /// </summary>
    private static void TraceStage(string name, SemanticMethod method)
    {
        var filter = Environment.GetEnvironmentVariable("IL2CPP_TRACE_SEMANTIC");
        if (filter is not { Length: > 0 })
        {
            return;
        }

        var names = filter.Split(
            ',',
            StringSplitOptions.RemoveEmptyEntries | StringSplitOptions.TrimEntries);
        if (!names.Contains("all", StringComparer.Ordinal)
            && !names.Contains(name, StringComparer.Ordinal))
        {
            return;
        }

        Console.Error.WriteLine($"[semantic-dump {name}]\n{SemanticDump.Render(method)}");
    }

    private static bool Engine(string name) => EnginesEnabled && !SkippedEngines.Contains(name);

    private static readonly bool EnginesEnabled =
        !string.Equals(Environment.GetEnvironmentVariable("IL2CPP_ENGINES"), "off", StringComparison.OrdinalIgnoreCase);

    private static void GuardExpressionDepth(string stage, SemanticMethod method)
    {
        var depth = SemanticExpressionWalk.MaxDepth(method);
        if (depth > MaxExpressionDepth)
        {
            throw new InvalidOperationException(
                $"表达式嵌套深度失控：{stage} 之后最深 {depth} 层（上限 {MaxExpressionDepth}）");
        }
    }

    /// <summary>
    /// 规格驱动主引擎前移：先做局部类型求解（不带 catch 事实，避免干扰早趟落地点识别）与类型统一，
    /// 再用 <see cref="AccessPathFolding"/>（精确宽度模式）先解出所有按布局规格可证的读写；
    /// 只有仍剩未解访存原语时，才退回遗留的 <see cref="UnknownStoreFolding"/> / <see cref="UnknownLoadFolding"/> 兜底。
    /// </summary>
    private SemanticMethod FoldAccessPathsThenLegacy(
        SemanticMethod method,
        bool includeStores = true,
        bool includeLoads = true,
        bool runSolver = true)
    {
        if (_fieldLookup is null)
        {
            return method;
        }

        if (EnginesEnabled && SemanticPhaseRunner.HasUnresolvedMemoryOps(method, includeStores, includeLoads))
        {
            if (includeLoads)
            {
                method = SubtypeLoadNarrowing.Apply(method, _fieldLookup).Method;
            }

            if (runSolver && Engine("solver"))
            {
                method = LocalTypeSolver.Apply(method, _fieldLookup, useCatchFact: false).Method;
            }

            if (runSolver && Engine("unify"))
            {
                method = LocalTypeUnification.Apply(method).Method;
            }

            if (Engine("access"))
            {
                method = AccessPathFolding.Apply(
                    method,
                    _fieldLookup,
                    exactLoads: true,
                    includeStores: includeStores,
                    includeLoads: includeLoads).Method;
                if (includeLoads)
                {
                    method = AccessPathFolding.ResolveLeftoverLaneReads(method, _fieldLookup, _constants).Method;
                }
            }
        }

        if (includeStores && SemanticPhaseRunner.HasUnresolvedStores(method))
        {
            method = UnknownStoreFolding.Apply(method, _fieldLookup, memory: _constants).Method;
        }

        if (includeLoads && SemanticPhaseRunner.HasUnresolvedLoads(method))
        {
            method = UnknownLoadFolding.Apply(method, _fieldLookup).Method;
        }

        return method;
    }

    /// <summary>
    /// 状态机 / 闭包 / 写屏障展开进宿主后的二次收尾：仅当上一阶段确实改写了方法体才调用，
    /// 且仅当状态机实际内联时才重跑 <c>UnassignedEnclosingThisFolding</c> / <c>UnassignedStateMachineFieldFolding</c>。
    /// </summary>
    private SemanticMethod FoldHostAfterStateMachineOrClosures(
        SemanticMethod method,
        bool stateMachineInlined,
        IReadOnlyDictionary<int, long> ownFrameReads,
        JumpTableRegistry? jumpTables,
        Action<string, SemanticMethod?> trace)
    {
        var current = method;
        if (stateMachineInlined)
        {
            current = UnassignedEnclosingThisFolding.Apply(current, _fieldLookup).Method;
            trace("thisifiedHost", current);
            current = UnassignedStateMachineFieldFolding.Apply(current, _fieldLookup).Method;
            trace("stateFieldsHost", current);
        }

        current = StackByRefFolding.Apply(current, _fieldLookup).Method;
        trace("byrefsHost", current);
        current = FramePointerAddressFolding.Apply(current).Method;
        current = ByRefFieldAddressFolding.Apply(current, _fieldLookup).Method;
        trace("fieldByRefsHost", current);
        current = SinCosFolding.Apply(current, dropResolvedCalls: false).Method;
        current = ModfFolding.Apply(current).Method;
        var copiesInFinish = ValueTypeCopyFolding.Apply(current, _fieldLookup);
        current = copiesInFinish.Method;
        if (copiesInFinish.Folded > 0)
        {
            current = StackSlotForwarding.Apply(current, _fieldLookup, ownReadFloors: ownFrameReads).Method;
        }
        trace("copiesHost", current);
        current = FoldAccessPathsThenLegacy(current);
        trace("loadedHost", current);
        current = StackValueTypeCtorFolding.Apply(current, _fieldLookup).Method;
        if (stateMachineInlined)
        {
            current = UnassignedEnclosingThisFolding.Apply(current, _fieldLookup).Method;
            current = UnassignedStateMachineFieldFolding.Apply(current, _fieldLookup).Method;
        }

        current = Vector3MagnitudeFolding.Apply(current, _fieldLookup as IMethodDeclarationLookup).Method;
        current = IntegerStrengthFolding.Apply(current).Method;
        current = FloatClampFolding.Apply(current).Method;
        current = Arm64IeeeFloatFolding.Apply(current).Method;
        current = StackSlotForwarding.Apply(current, _fieldLookup, ownReadFloors: ownFrameReads).Method;
        trace("spilledHost", current);
        current = RgctxTypeFolding.Apply(current, _fieldLookup as IStaticFieldLookup).Method;
        current = AllocationCtorFolding.Apply(current, _dispatchResolver as INamedMethodResolver, _fieldLookup).Method;
        current = ClassInitGuardFolding.Apply(current).Method;
        current = StackValueTypeCtorFolding.Apply(current, _fieldLookup).Method;
        current = StackAllocatedReturnFolding.Apply(current).Method;
        current = VirtualDispatchFolding.Apply(current, _dispatchResolver, _abi).Method;
        trace("groupedHost", current);
        current = HfaReturnUseFolding.Apply(current, _abi, _fieldLookup).Method;
        current = RegisterLaneStoreFolding.Apply(current, _fieldLookup).Method;
        current = CallResultClobberFolding.Apply(current).Method;
        current = HfaValuePacking.RewriteConstructed(current, _abi, _fieldLookup as IValueTypePartLookup);
        trace("dbg_constructed", current);
        current = Vector3MagnitudeFolding.Apply(current, _fieldLookup as IMethodDeclarationLookup).Method;
        current = MethodInfoCallFolding.Apply(current, _dispatchResolver as INamedMethodResolver, _abi, _fieldLookup as IStaticFieldLookup).Method;
        current = CallResultClobberFolding.Apply(current).Method;
        current = HfaValuePacking.RewriteConstructed(current, _abi, _fieldLookup as IValueTypePartLookup);
        trace("constructedHost", current);
        current = BoxedInstanceCallFolding.Apply(current).Method;
        current = ValueBoxFolding.Apply(current, _fieldLookup as IStaticFieldLookup, jumpTables).Method;
        current = IdentityCopyFolding.Apply(current).Method;
        current = VoidCallResultFolding.Apply(current).Method;
        trace("voidedHost", current);
        current = RuntimeHelperCallFolding.Apply(current, _fieldLookup as IStaticFieldLookup).Method;
        current = SharedGenericFieldFolding.Apply(current, _fieldLookup).Method;
        current = ClassInitGuardFolding.Apply(current).Method;
        current = ArrayLocalRetyping.Apply(current, _fieldLookup).Method;
        var copiesInFinishHost = ValueTypeCopyFolding.Apply(current, _fieldLookup);
        current = copiesInFinishHost.Method;
        if (copiesInFinishHost.Folded > 0)
        {
            current = StackSlotForwarding.Apply(current, _fieldLookup, ownReadFloors: ownFrameReads).Method;
        }
        current = FoldAccessPathsThenLegacy(current);
        trace("loadedAfterArraysHost", current);
        current = WritebackFolding.Apply(current, _fieldLookup).Method;
        current = BaseConstructorFolding.Apply(current).Method;
        current = DisplayClassLambdaFolding.Apply(current, _closures).Method;
        return LambdaCacheCellFolding.Apply(current).Method;
    }

    /// <summary>
    /// TypeInfo 收成 <c>typeof(T)</c> 之后再折一次字段读写和装箱。
    /// klass 位移（static_fields / cast_class）跨 2020–6000 来自画像，不绑版本号。
    /// </summary>
    private SemanticMethod FoldAfterResolvedTypeHandles(SemanticMethod method)
    {
        // Empty`1 的 MethodInfo 走 rgctx / static_fields 必须在
        // 访问路径折叠把它收成静态字段之前折掉。
        method = ArrayEmptyFolding.Apply(method, _fieldLookup as IStaticFieldLookup).Method;
        method = FoldAccessPathsThenLegacy(method);
        var boxed = ValueBoxFolding.Apply(method, _fieldLookup as IStaticFieldLookup, jumpTables);
        // typeof(T) 落地之后，cctor 守卫才能从 load(typeof(T), cctor_finished)
        // 读出 klassHint。早趟看见的还是 TypeInfo 页，NewObject 对不上类型名。
        var ready = ClassInitGuardFolding.Apply(boxed.Method);
        return ArrayEmptyFolding.Apply(ready.Method, _fieldLookup as IStaticFieldLookup).Method;
    }

    private SemanticMethod DropDeadFrameStoresAndPromote(SemanticMethod method)
    {
        var afterDeadFrame = DeadFrameStoreElimination.Apply(method);
        if (ReferenceEquals(afterDeadFrame, method))
        {
            return method;
        }

        var current = DeadLocalElimination.Apply(afterDeadFrame).Method;
        if (!Engine("frame"))
        {
            return current;
        }

        var promoted = 0;
        var frame = FrameSlotPromotion.Apply(current, ref promoted, _fieldLookup);
        return promoted > 0 ? DeadLocalElimination.Apply(frame).Method : current;
    }

    private SemanticMethod FoldTypedAccessPaths(SemanticMethod method, bool dceBeforeSolver)
    {
        if (!Engine("access"))
        {
            return method;
        }

        var access = AccessPathFolding.Apply(method, _fieldLookup);
        if (access.Folded == 0)
        {
            return access.Method;
        }

        var current = dceBeforeSolver ? DeadLocalElimination.Apply(access.Method).Method : access.Method;
        if (Engine("solver"))
        {
            current = LocalTypeSolver.Apply(current, _fieldLookup).Method;
        }

        if (Engine("unify"))
        {
            current = LocalTypeUnification.Apply(current).Method;
        }

        return current;
    }

    private static SemanticMethod FoldRepeatedGetters(SemanticMethod method) =>
        SemanticPhaseRunner.RunFixpoint(
            method,
            maxRounds: 8,
            current =>
            {
                var getters = PureGetterCseFolding.Apply(current);
                var copies = IdentityCopyFolding.Apply(getters.Method);
                return getters.Folded == 0 && copies.Folded == 0 ? current : copies.Method;
            });

    private static bool IsStateMachineBody(SemanticMethod method) =>
        DisplayClassLambdaFolding.IsStateMachineName(method.Method.DeclaringType.Name)
        && (string.Equals(method.Method.Name, "MoveNext", StringComparison.Ordinal)
            || method.Method.Name.EndsWith(".MoveNext", StringComparison.Ordinal));
}

