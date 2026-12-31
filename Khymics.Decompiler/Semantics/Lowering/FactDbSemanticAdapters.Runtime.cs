using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Metadata;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Profiles;
using NativeUsageKind = Khymics.Decompiler.Metadata.MetadataUsageKind;

namespace Khymics.Decompiler.Semantics;

/// <summary>运行时结构推断的事实：metadata usage 槽与 RGCTX 项按 il2cpp 运行时真正填进去的指针种类区分。</summary>
public sealed partial class FactDbSemanticAdapters : IRuntimeStructureFacts
{
    public Il2CppRuntimeLayout? RuntimeLayout => _runtimeLayout;

    public ulong? DefaultsAddress { get; set; }

    /// <summary>函数入口 → 是否原样返回 x0（会话装上，见 <see cref="Binary.FirstArgumentReturn"/>）。</summary>
    public Func<ulong, bool>? ReturnsFirstArgument { get; set; }

    /// <summary>镜像里某个地址上的 icall 名字说的是哪个方法（会话按镜像和 metadata 装上，见 <see cref="Semantics.InternalCallNames"/>）。</summary>
    public Func<ulong, DispatchMethodInfo?>? InternalCallNames { get; set; }

    public DispatchMethodInfo? InternalCallNamedAt(ulong address) => InternalCallNames?.Invoke(address);

    public bool CallReturnsFirstArgument(ulong callSite)
    {
        if (_abiDescriptor.Architecture != TargetArchitecture.Arm64)
        {
            return false;
        }

        // 拆尾拷贝出来的指令（Disassembly.TailUnmerging）：读镜像、算相对目标都按它的原地址。
        callSite = Disassembly.TailUnmerging.OriginalAddress(callSite);
        // AArch64 BL：100101 imm26，目标 = 该指令地址 + 符号扩展(imm26) × 4。
        if (ReturnsFirstArgument is null || _readCode?.Invoke(callSite) is not { } word || (word & 0xFC000000u) != 0x94000000u)
        {
            return false;
        }

        var displacement = (long)((int)((word & 0x03FFFFFFu) << 6) >> 6) * 4;
        var target = unchecked((ulong)((long)callSite + displacement));
        var holds = ReturnsFirstArgument(target);
        if (TraceFirstArgument)
        {
            Console.Error.WriteLine($"[first-arg] 0x{callSite:X} → 0x{target:X} {(holds ? "交回 x0" : "证不出")}");
        }

        return holds;
    }

    /// <summary>IL2CPP_TRACE_FIRSTARG=1：每次问「这次调用是否原样交回 x0」时打出调用点、目标与结论。</summary>
    private static readonly bool TraceFirstArgument = Environment.GetEnvironmentVariable("IL2CPP_TRACE_FIRSTARG") == "1";

    public bool TryRelocationTarget(ulong slot, out ulong target)
    {
        if (_gotTargets?.Invoke(slot) is { } found)
        {
            target = found;
            return true;
        }

        target = 0;
        return false;
    }

    public RuntimeObject? UsageSlot(ulong slot)
    {
        if (!_facts.MetadataUsages.TryGetValue(slot, out var usage) || !usage.CanRewrite)
        {
            return null;
        }

        if (usage.Value.Kind == NativeUsageKind.String)
        {
            var literal = _stringLiterals?.Invoke(usage.Value.Index);
            return literal is { CanRewrite: true }
                ? new RuntimeObject(
                    RuntimeObjectKind.String,
                    new MetadataUsageBinding(Semantics.MetadataUsageKind.StringLiteral, literal.Value, Constant: literal.Value))
                : null;
        }

        var kind = usage.Value.Kind switch
        {
            NativeUsageKind.TypeInfo => RuntimeObjectKind.Klass,
            NativeUsageKind.Type => RuntimeObjectKind.TypeHandle,
            NativeUsageKind.Method or NativeUsageKind.GenericMethod => RuntimeObjectKind.Method,
            NativeUsageKind.Field or NativeUsageKind.FieldData => RuntimeObjectKind.Field,
            _ => (RuntimeObjectKind?)null
        };
        return kind is { } known ? Complete(known, CreateUsageBinding(usage.Value)) : null;
    }

    public TypeKey? OwnClassView(TypeKey declaring)
    {
        if (declaring.IsConstructed || declaring.Arity == 0
            || !TryClassContext(declaring, out var physical, out var declared)
            || declared == physical)
        {
            return null;
        }

        // 共享泛型类的声明名在打印形里丢了 `` `N ``（如 `Channel<__Il2CppFullySharedGenericType>`）；
        // 保留 metadata 里的带元数定义名（`Channel`1`），避免后续任何剥去实参的查询误撞同名非泛型类（静态类 `Channel`）。
        var definition = declared.Definition;
        if (!definition.Name.Contains('`', StringComparison.Ordinal)
            && MatchUniqueType(physical) is { } matched
            && matched.Name.Contains('`', StringComparison.Ordinal)
            && CompilerGeneratedNames.SameTypeNameAllowingStrippedArity(definition.Name, matched.Name))
        {
            definition = definition with { Name = matched.Name };
        }

        return definition with { GenericArguments = declared.Arguments };
    }

    private bool TryClassContext(TypeKey owner, out TypeKey physical, out TypeKey declaration)
    {
        // Class lookups also occur for unrelated owners in the current method.
        // Only this exact declaration can consume the body's layout arguments.
        var local = SemanticMethodContext.Current is { } current && current.DeclaringType == owner;
        var classLayout = local ? _bodyInstance?.Class ?? [] : [];
        var probeKey = new MethodKey(owner, ".rgctx");
        if (HasSharedPlaceholderContradiction(probeKey, classLayout, []))
        {
            physical = declaration = default;
            return false;
        }

        var ok = JointSolver.GenericSlotFacts.TryBodyContext(probeKey,
            classLayout, [], ResolvePrintedContextArgument,
            out var instance, out var view);
        physical = instance.DeclaringType;
        declaration = view.DeclaringType;
        return ok;
    }

    private TypeDefinition? ClassRgctxOwner(TypeKey owner, out TypeKey? context)
    {
        context = null;
        if (!TryClassContext(owner, out var instance, out var declared)) return null;
        if (declared.IsConstructed) context = declared;
        return MatchUniqueType(instance) ?? MatchUniqueType(owner) ?? OwnerOfCurrentMethod(owner);
    }

    public RuntimeObject? ClassRgctxEntry(TypeKey owner, int index)
    {
        var type = ClassRgctxOwner(owner, out var context);
        if (type is not { Token: { } token })
        {
            if (TraceRgctx)
            {
                var named = TypesNamedLike(owner);
                TraceRgctxMiss(
                    $"{owner}\tns={owner.Namespace} name={owner.Name} matching={TypesMatching(owner, null).Length} named={named.Length}"
                    + $" [{string.Join(", ", named.Take(4).Select(candidate => $"{candidate.Namespace}|{candidate.Name}|outer={candidate.DeclaringTypeIndex}"))}]",
                    index,
                    "type");
            }

            return null;
        }

        var module = string.IsNullOrWhiteSpace(type.AssemblyName) ? owner.Assembly : type.AssemblyName;
        if (TraceRgctx)
        {
            Console.Error.WriteLine($"[runtime] rgctx owner\t{owner}\t→ {type.Namespace}|{type.Name} 0x{token:X8} [{index}]");
        }

        return RgctxEntry(module, token, index, context is { } constructed ? new MethodKey(constructed, ".rgctx") : null);
    }

    /// <summary>
    /// 只有方法表的转储里嵌套类型没有外层名，同名的显示类好几个（<c>&lt;&gt;c__DisplayClass12_0</c>），按名字认不出：正在分析的方法就在这个类型上时，方法 token 说明是哪一个定义。
    /// </summary>
    private TypeDefinition? OwnerOfCurrentMethod(TypeKey owner) =>
        SemanticMethodContext.Current is { Token: { } token } current
        && current.DeclaringType.Equals(owner)
        && MethodsByTokenAndImage().TryGetValue((owner.Assembly, token), out var method)
        && _facts.Types.TryGetValue(method.Value.DeclaringTypeIndex, out var declaring)
            ? declaring.Value
            : null;

    public RuntimeObject? MethodRgctxEntry(MethodKey owner, int index) =>
        owner.Token is { } token && TryMethodRgctxContext(owner, out var context)
            ? RgctxEntry(ResolveMethodModule(context ?? owner), token, index, context)
            : null;

    // Absence of a specialization is legal. A contradiction cannot be
    // interpreted as an open definition and must stop all slot consumers.
    private bool TryMethodRgctxContext(MethodKey owner, out MethodKey? context)
    {
        context = null;
        var local = SemanticMethodContext.Current is not { } current || current.Equals(owner);
        var layout = local ? _bodyInstance : null;
        var classLayout = layout?.Class ?? [];
        var methodLayout = layout?.Method ?? [];
        if (HasSharedPlaceholderContradiction(owner, classLayout, methodLayout)) return false;
        if (!JointSolver.GenericSlotFacts.TryBodyContext(owner, classLayout, methodLayout,
                ResolvePrintedContextArgument, out _, out var view)) return false;
        if (view.IsConstructed || view.DeclaringType.IsConstructed) context = view;
        return true;
    }

    private bool HasSharedPlaceholderContradiction(
        MethodKey owner,
        ImmutableArray<TypeKey> classLayout,
        ImmutableArray<TypeKey> methodLayout)
    {
        if ((classLayout.IsDefaultOrEmpty && methodLayout.IsDefaultOrEmpty)
            || !JointSolver.GenericSlotFacts.TryContext(owner, out var printed, ResolvePrintedContextArgument))
        {
            return false;
        }

        static bool SlotContradicts(TypeKey layoutKey, TypeKey printedKey)
        {
            if (!TypeKey.IsCoreLibAssembly(layoutKey.Assembly)
                || SharedGenericPlaceholders.EnumUnderlying(layoutKey) is not { } layoutUnderlying)
            {
                return false;
            }

            if (SharedGenericPlaceholders.EnumUnderlying(printedKey) is { } printedUnderlying
                && (string.IsNullOrEmpty(printedKey.Namespace) || printedKey.Namespace == "System"))
            {
                return layoutUnderlying != printedUnderlying;
            }

            return false;
        }

        var printedClass = printed.DeclaringType.GenericArguments;
        for (var i = 0; i < classLayout.Length && i < printedClass.Length; i++)
        {
            if (SlotContradicts(classLayout[i], printedClass[i]))
            {
                return true;
            }
        }

        var printedMethod = printed.GenericArguments;
        for (var i = 0; i < methodLayout.Length && i < printedMethod.Length; i++)
        {
            if (SlotContradicts(methodLayout[i], printedMethod[i]))
            {
                return true;
            }
        }

        return false;
    }

    private TypeKey ResolvePrintedContextArgument(TypeKey printed)
    {
        if (SharedGenericPlaceholders.EnumUnderlying(printed) is not null
            && ResolvePrintedArgument(printed, bodyOnly: true) is { } actual
            && !TypeKey.IsCoreLibAssembly(actual.Assembly))
            return actual;
        if (JointSolver.GenericSlotFacts.IsSharedPlaceholder(printed) || IsBareTypeParameter(printed))
        {
            return printed;
        }

        if (ResolvePrintedArgument(printed, bodyOnly: false) is { } resolved)
        {
            return resolved;
        }

        var canonical = Canonical(printed);
        if (!string.IsNullOrEmpty(canonical.Assembly))
        {
            return canonical;
        }

        if (TypesMatching(canonical, CompilerGeneratedNames.ScriptEnclosingType(canonical)) is [var matched]
            && TypeKeyFor(matched.Index) is { } key)
        {
            return canonical.IsConstructed ? key with { GenericArguments = canonical.Arguments } : key;
        }

        return canonical;
    }

    /// <summary>
    /// libil2cpp <c>GenericMetadata::InflateRGCTX</c>（2020–6000）：TYPE 填 <c>Il2CppType*</c>、CLASS 填 <c>Il2CppClass*</c>、
    /// METHOD 填 <c>MethodInfo*</c>、CONSTRAINED 填受约束方法 <c>MethodInfo*</c>、v108 FIELD_OFFSET 填字段偏移/字段绑定。
    /// </summary>
    /// <param name="context">
    /// 实例化后的类或方法。RGCTX 表按泛型定义记（项里是 T），运行时按实例的泛型上下文膨胀
    /// （<c>GenericMetadata::InflateIfNeeded</c>）；这里同样按位置代换类型形参。
    /// </param>
    private RuntimeObject? RgctxEntry(string? module, uint token, int index, MethodKey? context)
    {
        if (string.IsNullOrWhiteSpace(module)
            || index < 0
            || !_facts.TryGetRgctx(module, token, index, out var entry)
            || !entry.CanRewrite)
        {
            TraceRgctxMiss($"{module}:0x{token:X8}", index, "table");
            return null;
        }

        if (entry.Value.Kind is Il2CppRgctxDataType.Type or Il2CppRgctxDataType.Class
            && context is { } inflated
            && _facts.TypeModels.TryGetValue(entry.Value.DataIndex, out var model))
        {
            // 实例上下文已知：项里的类型形参按位置代换；代换不完整（实参不够）就不认。
            var coreLib = CoreLibAssemblyName();
            var substituted = SubstitutedType(entry.Value.DataIndex, model, inflated, model.Evidence, parametersInScope: true);
            var key = substituted switch
            {
                TypeConstraint.ManagedReference { Type: { } reference } => reference,
                TypeConstraint.ManagedValue { Type: var value } => value,
                TypeConstraint.Enum { Type: var enumeration } => enumeration,
                TypeConstraint.Integer { IsNativeInteger: true } native =>
                    new TypeKey(coreLib, "System", native.Signedness == Signedness.Unsigned ? "UIntPtr" : "IntPtr"),
                TypeConstraint.Integer { Width: 1 } => new TypeKey(coreLib, "System", "Boolean"),
                TypeConstraint.Integer { Width: 8, Signedness: Signedness.Signed } => new TypeKey(coreLib, "System", "SByte"),
                TypeConstraint.Integer { Width: 8, Signedness: Signedness.Unsigned } => new TypeKey(coreLib, "System", "Byte"),
                TypeConstraint.Integer { Width: 16, IsCharacter: true } => new TypeKey(coreLib, "System", "Char"),
                TypeConstraint.Integer { Width: 16, Signedness: Signedness.Signed } => new TypeKey(coreLib, "System", "Int16"),
                TypeConstraint.Integer { Width: 16, Signedness: Signedness.Unsigned } => new TypeKey(coreLib, "System", "UInt16"),
                TypeConstraint.Integer { Width: 32, Signedness: Signedness.Signed } => new TypeKey(coreLib, "System", "Int32"),
                TypeConstraint.Integer { Width: 32, Signedness: Signedness.Unsigned } => new TypeKey(coreLib, "System", "UInt32"),
                TypeConstraint.Integer { Width: 64, Signedness: Signedness.Signed } => new TypeKey(coreLib, "System", "Int64"),
                TypeConstraint.Integer { Width: 64, Signedness: Signedness.Unsigned } => new TypeKey(coreLib, "System", "UInt64"),
                TypeConstraint.Float { Width: 32 } => new TypeKey(coreLib, "System", "Single"),
                TypeConstraint.Float { Width: 64 } => new TypeKey(coreLib, "System", "Double"),
                _ => (TypeKey?)null
            };
            if (key is not { } closed)
            {
                TraceRgctxMiss($"{module}:0x{token:X8} {inflated}", index, "inflate");
                return null;
            }

            if (TraceRgctx)
            {
                Console.Error.WriteLine($"[runtime] rgctx inflate\t{inflated}\t[{index}]\t{closed} args=[{string.Join(", ", closed.Arguments.Select(argument => argument + "<" + string.Join(",", argument.Arguments) + ">"))}]");
            }

            return new RuntimeObject(
                entry.Value.Kind == Il2CppRgctxDataType.Type ? RuntimeObjectKind.TypeHandle : RuntimeObjectKind.Klass,
                new MetadataUsageBinding(Semantics.MetadataUsageKind.Type, closed.ToString(), Type: closed));
        }

        return entry.Value.Kind switch
        {
            Il2CppRgctxDataType.Type => Complete(
                RuntimeObjectKind.TypeHandle,
                CreateUsageBinding(new MetadataUsage(NativeUsageKind.Type, checked((uint)entry.Value.DataIndex), 0))),
            Il2CppRgctxDataType.Class => Complete(
                RuntimeObjectKind.Klass,
                CreateUsageBinding(new MetadataUsage(NativeUsageKind.TypeInfo, checked((uint)entry.Value.DataIndex), 0))),
            // 方法项是 MethodSpec：实参里的类型形参同样按实例上下文代换（闭包类里的 `WhenAllPromise<T, T1>.TryInvokeContinuationT1`）。
            Il2CppRgctxDataType.Method => Complete(
                RuntimeObjectKind.Method,
                WithMethodToken(context is { } scope
                    ? GenericMethodUsage(checked((uint)entry.Value.DataIndex), scope)
                    : CreateUsageBinding(new MetadataUsage(NativeUsageKind.GenericMethod, checked((uint)entry.Value.DataIndex), 0)))),
            // 约束调用项（支持 VAR/MVAR、引用类型、VALUETYPE、GENERICINST、基元）：按上下文膨胀并标明 ConstrainedCall = true。
            Il2CppRgctxDataType.Constrained when _facts.TypeModels.TryGetValue(entry.Value.ConstrainedType, out _)
                                                 && RgctxBinder.DecodedConstrainedMethod(entry.Value.DataIndex, _facts.MetadataVersion) is var (usage, called) => Complete(
                RuntimeObjectKind.Method,
                WithMethodToken((usage == NativeUsageKind.GenericMethod && context is { } constrainedScope
                    ? GenericMethodUsage(checked((uint)called), constrainedScope)
                    : CreateUsageBinding(new MetadataUsage(usage, checked((uint)called), 0))) with { ConstrainedCall = true })),
            // Unity 6000.6 (v108) FieldOffset RGCTX 项：ConstrainedType 存声明类型 TypeIndex，DataIndex 存类内字段序号或全局字段下标。
            Il2CppRgctxDataType.FieldOffset when FieldOffsetRgctxBinding(entry.Value, context) is { } fieldBinding =>
                new RuntimeObject(RuntimeObjectKind.Field, fieldBinding),
            _ => null
        };
    }

    private MetadataUsageBinding? FieldOffsetRgctxBinding(RgctxSlot slot, MethodKey? context)
    {
        if (!_facts.TypeModels.TryGetValue(slot.ConstrainedType, out var ownerModel))
        {
            return null;
        }

        var declaringIndex = ownerModel.Value.Kind == 0x15
            ? ownerModel.Value.GenericDefinitionIndex ?? ownerModel.Value.TypeDefinitionIndex
            : ownerModel.Value.TypeDefinitionIndex;
        if (declaringIndex is not { } typeDefIndex || !_facts.Types.TryGetValue(typeDefIndex, out var declaringType))
        {
            return null;
        }

        ProvenFact<FieldDefinition>? fieldFact = null;
        if (slot.DataIndex >= 0 && slot.DataIndex < declaringType.Value.Fields.Count)
        {
            var relativeIndex = declaringType.Value.Fields.Start + slot.DataIndex;
            if (_facts.Fields.TryGetValue(relativeIndex, out var relativeCandidate)
                && relativeCandidate.Value.DeclaringTypeIndex == typeDefIndex)
            {
                fieldFact = relativeCandidate;
            }
        }

        if (fieldFact is null
            && _facts.Fields.TryGetValue(slot.DataIndex, out var globalCandidate)
            && globalCandidate.Value.DeclaringTypeIndex == typeDefIndex)
        {
            fieldFact = globalCandidate;
        }

        if (fieldFact is null)
        {
            return null;
        }

        var ownerKey = TypeKeyFor(typeDefIndex) ?? DeclaringTypeKey(declaringType.Value);
        if (ownerModel.Value.Kind == 0x15)
        {
            var inflated = context is { } scope
                ? SubstitutedType(slot.ConstrainedType, ownerModel, scope, ownerModel.Evidence, parametersInScope: true)
                : (!MentionsTypeParameter(slot.ConstrainedType, 0)
                    ? ResolveType(slot.ConstrainedType, ownerModel.Evidence)
                    : null);
            var inflatedKey = inflated switch
            {
                TypeConstraint.ManagedReference { Type: { } r } => r,
                TypeConstraint.ManagedValue { Type: var v } => v,
                _ => (TypeKey?)null
            };
            if (inflatedKey is { } k)
            {
                ownerKey = k;
            }
        }

        var fieldKey = new FieldKey(ownerKey, fieldFact.Value.Name, fieldFact.Value.Token);
        long? fieldOffset = fieldFact.Value.Offset;
        if (ownerKey.IsConstructed)
        {
            if (IsValueType(declaringType.Value))
            {
                if (GenericValueLayout(ownerKey, allowOpenTypeParameterAsReference: true) is { } valueLayout)
                {
                    var matched = valueLayout.Fields.FirstOrDefault(candidate =>
                        fieldKey.Token is { } token
                            ? candidate.Field.Token == token
                            : string.Equals(candidate.Field.Name, fieldKey.Name, StringComparison.Ordinal));
                    if (matched is not null)
                    {
                        var header = ObjectHeaderBytes();
                        fieldOffset = checked((int)(ValueTypeOffsetsAreBoxed(declaringType.Value, header) ? matched.Offset + header : matched.Offset));
                    }
                }
            }
            else if (InstanceFieldOffset(ownerKey, fieldKey, context?.DeclaringType) is { } inflatedOffset)
            {
                fieldOffset = inflatedOffset;
            }
        }

        return new MetadataUsageBinding(
            Semantics.MetadataUsageKind.Field,
            fieldKey.ToString(),
            Type: ownerKey,
            Field: fieldKey,
            Constant: fieldOffset);
    }

    private static readonly bool TraceRgctx = Environment.GetEnvironmentVariable("IL2CPP_TRACE_RUNTIME") == "1";

    /// <summary>IL2CPP_TRACE_RUNTIME=1：RGCTX 项没查出来时打一行，断在哪一步（类型 / 表 / 按实例代换）。</summary>
    private static void TraceRgctxMiss(string owner, int index, string stage)
    {
        if (TraceRgctx)
        {
            Console.Error.WriteLine($"[runtime] rgctx miss {stage}\t{owner}\t[{index}]");
        }
    }

    public InstanceFieldBinding? StaticFieldAt(TypeKey owner, long offset, TypeKey context)
    {
        var binding = FindStaticField(owner, offset, context);
        if (binding is null || !owner.IsConstructed)
        {
            return binding;
        }

        var key = binding.Key with { DeclaringType = owner };
        if (TypeDefinitionFor(owner) is not { } index || !_facts.Types.TryGetValue(index, out var declaring))
        {
            return new InstanceFieldBinding(key, binding.Type);
        }

        for (var field = declaring.Value.Fields.Start; field < declaring.Value.Fields.End; field++)
        {
            if (_facts.Fields.TryGetValue(field, out var definition)
                && definition.Value.Token == binding.Key.Token
                && definition.Value.TypeIndex is { } typeIndex
                && _facts.TypeModels.TryGetValue(typeIndex, out var model)
                && SubstitutedType(typeIndex, model, new MethodKey(owner, ".cctor"), model.Evidence) is { } closed)
            {
                return new InstanceFieldBinding(key, closed);
            }
        }

        return new InstanceFieldBinding(key, binding.Type);
    }

    /// <summary>绑定只认解析落地的：类型要有键，方法要有键。</summary>
    private static RuntimeObject? Complete(RuntimeObjectKind kind, MetadataUsageBinding binding) =>
        kind switch
        {
            RuntimeObjectKind.Klass or RuntimeObjectKind.TypeHandle when binding.Type is not null => new RuntimeObject(kind, binding),
            RuntimeObjectKind.Method when binding.Method is not null => new RuntimeObject(kind, binding),
            RuntimeObjectKind.Field when binding.Field is not null => new RuntimeObject(kind, binding),
            _ => null
        };
}
