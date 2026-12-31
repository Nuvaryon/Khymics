using System.Collections.Immutable;
using Khymics.Decompiler.Binary;
using Khymics.Decompiler.Disassembly;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Pipeline.Stages;
using Khymics.Decompiler.Semantics;
using Khymics.Decompiler.Semantics.JointSolver;

namespace Khymics.Decompiler.Pipeline;

/// <summary>
/// 声明式语义分析与规划编排入口：
/// <list type="number">
/// <item><b>SSA 规划接口</b>（<see cref="PlanUnmerge"/> / <see cref="PlanSpecialization"/>）：在机器 SSA 上规划静态合尾拆分与运行时类形状特化；</item>
/// <item><b>统一不动点语义引擎</b>（<see cref="UnifiedSemanticEngine"/>）：基于 <see cref="UnifiedJointSolver"/> 与 <see cref="UnifiedStateMachineReducer"/>
/// 统一完成规范化提升、四域联立不动点收敛、闭包/状态机归约、后置语义投影与结构不变量校验。</item>
/// </list>
/// </summary>
public sealed class DefaultSemanticAnalysisStage(
    ISemanticTypeModel typeModel,
    SemanticResolverSet? resolvers = null,
    HelperAddressBindingTable? helperBindings = null,
    IVirtualDispatchResolver? dispatchResolver = null,
    IInstanceFieldLookup? fieldLookup = null,
    IClosureMethodResolver? closures = null,
    IDelegateSignatureLookup? delegateSignatures = null,
    JumpTableRegistry? jumpTables = null,
    ICalleeOutliningFacts? callees = null) : ISemanticPlanningStage
{
    private static readonly bool SpecializeTraced = Environment.GetEnvironmentVariable("IL2CPP_TRACE_SPECIALIZE") == "1";

    private readonly SemanticLowerer _lowerer = new(
        typeModel ?? throw new ArgumentNullException(nameof(typeModel)),
        resolvers,
        helperBindings,
        jumpTables);
    private readonly IVirtualDispatchResolver? _dispatchResolver = dispatchResolver;
    private readonly IInstanceFieldLookup? _fieldLookup = fieldLookup;
    private readonly IInlinedGetterLookup? _getters = fieldLookup as IInlinedGetterLookup;
    private readonly IAbiLayoutClassifier? _abi = resolvers?.Abi ?? fieldLookup as IAbiLayoutClassifier;
    private readonly IConstantMemoryReader? _constants = resolvers?.Constants;
    private readonly IClosureMethodResolver? _closures = closures;
    private readonly IDelegateSignatureLookup? _delegateSignatures = delegateSignatures;
    private readonly ICalleeOutliningFacts? _callees = callees;

    private Analysis.Specialization.RuntimeClassImage? _classImage;
    private volatile bool _classImageBuilt;
    private readonly object _classImageLock = new();

    /// <summary>委托类型的元数据事实：流水线分析每个方法时设成上下文（<see cref="DelegateTypes"/>）。</summary>
    public IDelegateTypeLookup? DelegateFacts => _fieldLookup as IDelegateTypeLookup;

    /// <summary>某个地址上的小原生函数的直线体（<see cref="ImageNativeBodyResolver.BodyOf"/>）。</summary>
    public Func<ulong, ImmutableArray<DecodedInstruction>>? NativeBodies { get; init; }

    /// <summary>某个地址上的原生函数带控制流的体（<see cref="ImageNativeBodyResolver.FlowOf"/>）。</summary>
    public Func<ulong, NativeFlow?>? NativeFlows { get; init; }

    public SemanticMethod Lower(
        SsaMethod ssa,
        MethodAnalysisRequest request,
        CancellationToken cancellationToken)
    {
        ArgumentNullException.ThrowIfNull(ssa);
        using var tables = SemanticReachability.UseJumpTables(jumpTables);
        using var initOnly = SemanticValueStability.UseInitOnlyFields(_fieldLookup as IInitOnlyFieldLookup);
        using var origins = EnterOrigins(ssa, request.Origins);
        Analysis.Origins.OriginTrace.DumpFrame(Analysis.Origins.OriginScope.Current!, Analysis.Origins.OriginScope.CurrentTypes);

        var context = new SemanticPipelineContext(
            ssa,
            request,
            _fieldLookup,
            _getters,
            _abi,
            _constants,
            _dispatchResolver,
            _closures,
            _delegateSignatures,
            jumpTables,
            _callees,
            cancellationToken);

        var analysed = UnifiedSemanticEngine.Run(_lowerer.Lower(ssa), context);
        context.AttachJointDiagnostics(analysed);
        return Audited(analysed, request.StrictVerification);
    }

    public TailUnmergePlan? PlanUnmerge(
        SsaMethod ssa,
        int instructionBudget,
        int blockBudget,
        Analysis.Origins.MethodOriginState? state = null)
    {
        ArgumentNullException.ThrowIfNull(ssa);
        if (!ssa.Blocks.Values.Any(block => block.Predecessors.Length > 1 && block.Operations.Any(op => op.Opcode == MachineOpcode.Phi)))
        {
            return null;
        }

        using var origins = EnterOrigins(ssa, state);
        return Analysis.Origins.OriginScope.CurrentTypes is { } types
            ? Analysis.Origins.StaticJoinPlanner.Plan(Analysis.Origins.OriginScope.Current!, types, instructionBudget, blockBudget)
            : null;
    }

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
            return ImmutableDictionary<ulong, InstructionSubstitution>.Empty;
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
                    NativeFlows is { } flows
                        ? target => helperBindings is not null && helperBindings.GetBindings(target).Count > 0 ? null : flows(target)
                        : null),
                cellRegister,
                unsettled,
                keptInMemory)
            : ImmutableDictionary<ulong, InstructionSubstitution>.Empty;
    }

    internal Analysis.Origins.OriginTypes? OriginTypesFor(SsaMethod ssa, Analysis.Origins.OriginFacts facts) =>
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
                    { IsArray: true } or { IsValueType: false } => ssa.Abi.PointerSize,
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

    internal Analysis.Specialization.ReturnBufferPlan? ReturnBufferPlanOf(SsaMethod ssa)
    {
        if (ssa.EntryAddress is not { } entry)
        {
            return null;
        }

        var abiSpec = TargetAbiSpec.From(ssa.Abi);
        var abiDescriptor = TargetAbiDescriptor.For(ssa.Abi);
        var model = Describe(ssa);
        if (model.SharedGenericReturnValue is not { } buffer
            || model.SharedGenericReturnStackOffset is not null
            || !ssa.Values.TryGetValue(buffer, out var value)
            || abiDescriptor.CanonicalArgumentRegister(value.Variable) is not { } canonical)
        {
            return null;
        }

        int? registerIndex = null;
        for (var index = 0; index < abiSpec.IntArgumentRegisters.Count; index++)
        {
            if (string.Equals(canonical, abiSpec.IntArgumentRegisters[index], StringComparison.OrdinalIgnoreCase))
            {
                registerIndex = index;
                break;
            }
        }

        if (registerIndex is null
            && !string.IsNullOrEmpty(abiSpec.IndirectReturnRegister)
            && string.Equals(canonical, abiSpec.IndirectReturnRegister, StringComparison.OrdinalIgnoreCase))
        {
            registerIndex = abiSpec.IntArgumentRegisters.Count;
        }

        if (registerIndex is not { } regIndex)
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
            ? new Analysis.Specialization.ReturnBufferPlan(entry, regIndex, [new RegisterPiece(0, 0, abiSpec.PointerSize)])
            : null;
    }

    internal static SemanticMethod GateAndFoldUndefinedReads(SemanticMethod method) =>
        UnifiedSemanticEngine.GateAndFoldUndefinedReads(method);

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

    private IDisposable EnterOrigins(SsaMethod ssa, Analysis.Origins.MethodOriginState? state)
    {
        if (state is null)
        {
            return Analysis.Origins.OriginScope.Enter(ssa, facts => OriginTypesFor(ssa, facts));
        }

        var (facts, types) = state.For(ssa, facts => OriginTypesFor(ssa, facts));
        return Analysis.Origins.OriginScope.Enter(facts, types);
    }

    private SemanticMethodModel Describe(SsaMethod ssa) =>
        FullySharedGenericAbi.WithPrivateReturnBuffer(ssa, _lowerer.Describe(ssa));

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

    internal Analysis.Specialization.ClassShape? ShapeOf(Model.TypeKey type)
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

        // The shared ABI passes storage via a pointer even when T is a value.
        // Specializing its class as a reference would erase the element_size load.
        if (FullySharedGenericAbi.ContainsMarker(type.Name) || FullySharedGenericAbi.ContainsMarker(type.Namespace))
        {
            return null;
        }

        if (FactDbSemanticAdapters.IsBareTypeParameter(type))
        {
            if (lookup is FactDbSemanticAdapters adapterFacts)
            {
                return adapterFacts.IsPhysicalReferenceTypeParameter(type)
                    ? new Analysis.Specialization.ClassShape(
                        false, null, IsEnum: false, IsNullable: false, IsByRefLike: false, IsGenericDefinition: false)
                    : null;
            }

            if (lookup is IGenericConstraintLookup constraints
                && constraints.ResolveScopedParameter(type) is { } parameter)
            {
                return parameter.HasReferenceTypeConstraint && !lookup.HasValueTypeConstraint(type)
                    ? new Analysis.Specialization.ClassShape(
                        false, null, IsEnum: false, IsNullable: false, IsByRefLike: false, IsGenericDefinition: false)
                    : null;
            }

            return null;
        }

        if (lookup.IsValueType(type) is { } isValue)
        {
            var isGenericDefinition = type.Name.Contains('`', StringComparison.Ordinal) && type.Arguments.IsDefaultOrEmpty;
            if (!isValue)
            {
                return new Analysis.Specialization.ClassShape(
                    false, null, IsEnum: false, IsNullable: false, IsByRefLike: false, IsGenericDefinition: isGenericDefinition);
            }

            var isNullable = type.Namespace == "System" && type.Name == "Nullable`1";
            var isEnum = lookup is FactDbSemanticAdapters facts
                ? facts.IsEnumValue(new TypeConstraint.ManagedValue(type, Evidence.EvidenceSet.Empty))
                : (bool?)null;
            var isByRefLike = lookup is FactDbSemanticAdapters refStructFacts ? refStructFacts.IsByRefLike(type) : null;
            var hasInlineArray = lookup is FactDbSemanticAdapters inlineArrayFacts ? inlineArrayFacts.HasInlineArray(type) : null;
            var valueSize = lookup is FactDbSemanticAdapters specFacts
                ? specFacts.UnboxedInstanceSizeForSpecialization(type)
                : lookup.UnboxedInstanceSize(type);
            return new Analysis.Specialization.ClassShape(
                true,
                valueSize,
                IsEnum: isEnum,
                IsNullable: isNullable,
                IsByRefLike: isByRefLike,
                IsGenericDefinition: isGenericDefinition,
                HasInlineArray: hasInlineArray);
        }

        return null;
    }

    private static SemanticMethod Audited(SemanticMethod method, bool strict = false)
    {
        UnifiedSemanticEngine.SyncAndAudit(method, strict ? true : null);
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
}
