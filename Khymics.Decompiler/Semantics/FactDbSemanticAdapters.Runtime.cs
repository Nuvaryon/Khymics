using System.Collections.Immutable;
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
        if (!PrintedGenericTypeKeys.TryParse(declaring, out var printed)
            || printed.Arguments.Length == 0
            || !printed.Arguments.All(IsSharedPlaceholder))
        {
            return null;
        }

        // 共享泛型类的声明名在打印形里丢了 `` `N ``（如 `Channel<__Il2CppFullySharedGenericType>`）；
        // 保留 metadata 里的带元数定义名（`Channel`1`），避免后续任何剥去实参的查询误撞同名非泛型类（静态类 `Channel`）。
        var definition = printed.Definition;
        if (!definition.Name.Contains('`', StringComparison.Ordinal)
            && MatchUniqueType(definition with { GenericArguments = printed.Arguments }) is { } matched
            && matched.Name.Contains('`', StringComparison.Ordinal)
            && CompilerGeneratedNames.SameTypeNameAllowingStrippedArity(definition.Name, matched.Name))
        {
            definition = definition with { Name = matched.Name };
        }

        return definition with
        {
            GenericArguments = [.. printed.Arguments.Select((_, position) => new TypeKey(string.Empty, string.Empty, position == 0 ? "T" : $"T{position}"))]
        };
    }

    public RuntimeObject? ClassRgctxEntry(TypeKey owner, int index)
    {
        var context = owner.IsConstructed ? owner : (TypeKey?)null;
        var type = MatchUniqueType(owner);
        // 共享泛型方法所在类型的实参打印在名字里（`WorldSystem.AffectedRangesForAxis<object>`），按名字对不上定义：按定义找。
        // 实参全是 object 就是按引用类型完全共享的实现，反编译出的是那个泛型定义：项按定义自己的形参（T、T1…）膨胀，T 在源码里可写。
        // 有值类型实参（部分共享）的代码按那个类型特化过，写成 T 不对，不认。
        // 按名字直接对上了定义的（键上写的实参个数只对得上一个候选）同样要这份上下文：不然表项只按定义解，项里的 T 没人代换。
        if (PrintedGenericTypeKeys.TryParse(owner, out var printed)
            && printed.Arguments.All(IsSharedPlaceholder)
            && (type ?? OwnerOfCurrentMethod(owner) ?? MatchUniqueType(printed.Definition)) is { } definition)
        {
            type = definition;
            context = printed.Definition with
            {
                GenericArguments = [.. printed.Arguments.Select((_, position) => new TypeKey(string.Empty, string.Empty, position == 0 ? "T" : $"T{position}"))]
            };
        }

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

    public RuntimeObject? MethodRgctxEntry(MethodKey owner, int index)
    {
        if (owner.Token is not { } token)
        {
            return null;
        }

        var module = owner.DeclaringType.Assembly;
        if (string.IsNullOrWhiteSpace(module))
        {
            var matchedType = MatchUniqueType(owner.DeclaringType)
                ?? (PrintedGenericTypeKeys.TryParse(owner.DeclaringType, out var parsedOwner) ? MatchUniqueType(parsedOwner.Definition) : null);
            module = matchedType?.AssemblyName ?? string.Empty;
        }

        var context = ResolveMethodRgctxContext(owner);
        return RgctxEntry(module, token, index, context);
    }

    private MethodKey? ResolveMethodRgctxContext(MethodKey owner)
    {
        if (owner.IsConstructed || owner.DeclaringType.IsConstructed)
        {
            return owner;
        }

        // 正在分析具体值特化方法体时，_bodyInstance 已由 metadata 的 MethodSpec 精确解析出类/方法实参（含完整程序集与命名空间，
        // 如 UnityEngine.CoreModule.dll:UnityEngine.Color），直接用于 RGCTX 膨胀，杜绝短名与同名类型（如 System.Drawing.Color）歧义。
        if (_bodyInstance is var (bodyClass, bodyMethod)
            && (!bodyClass.IsDefaultOrEmpty || !bodyMethod.IsDefaultOrEmpty)
            && (SemanticMethodContext.Current is null || SemanticMethodContext.Current.Value.Equals(owner)))
        {
            var bodyDeclaring = !bodyClass.IsDefaultOrEmpty
                ? (PrintedGenericTypeKeys.TryParse(owner.DeclaringType, out var pt) ? pt.Definition : owner.DeclaringType) with
                {
                    GenericArguments = bodyClass
                }
                : owner.DeclaringType;
            return owner with
            {
                DeclaringType = bodyDeclaring,
                GenericArguments = !bodyMethod.IsDefaultOrEmpty ? bodyMethod : owner.GenericArguments
            };
        }

        // 具体值特化的方法实例（如 script.json 的 `GetPrefsDataFromValue<Color>`）：
        // 泛型实参印在方法名或声明类型名里而非 GenericArguments 上；
        // 按 libil2cpp GenericMetadata::InflateRGCTX 用这些具体实参膨胀 RGCTX 项（不能让 MVAR 0 退回未膨胀的 T）。
        var declaring = owner.DeclaringType;
        var hasConcreteDeclaring = false;
        if (PrintedGenericTypeKeys.TryParse(owner.DeclaringType, out var printedType)
            && !printedType.Arguments.All(IsSharedPlaceholder))
        {
            var resolvedTypeArgs = printedType.Arguments
                .Select(ResolvePrintedContextArgument)
                .ToImmutableArray();
            declaring = printedType.Definition with { GenericArguments = resolvedTypeArgs };
            hasConcreteDeclaring = true;
        }

        // 不把调用方程序集名硬贴到打印短名上（如 ACTk 里的 `GetPrefsDataFromValue<Color>` 的 `Color` 属于 UnityEngine.CoreModule.dll），
        // 交由 Canonical / MatchUniqueType 反查出精确的全名与程序集。
        var printedMethodArgs = Emit.CSharpTypeRenderer.ParsePrintedMethodArguments(owner.Name, string.Empty);
        var hasConcreteMethod = !printedMethodArgs.IsDefaultOrEmpty
            && !printedMethodArgs.All(IsSharedPlaceholder);
        if (!hasConcreteDeclaring && !hasConcreteMethod)
        {
            return null;
        }

        var resolvedMethodArgs = hasConcreteMethod
            ? printedMethodArgs.Select(ResolvePrintedContextArgument).ToImmutableArray()
            : owner.GenericArguments;
        return owner with
        {
            DeclaringType = declaring,
            GenericArguments = resolvedMethodArgs
        };
    }

    private TypeKey ResolvePrintedContextArgument(TypeKey printed)
    {
        if (IsSharedPlaceholder(printed) || IsBareTypeParameter(printed))
        {
            return printed;
        }

        if (ResolvePrintedArgument(printed, bodyOnly: false) is { } resolved)
        {
            return resolved;
        }

        var canonical = Canonical(printed);
        if (!string.IsNullOrEmpty(canonical.Assembly) || !string.IsNullOrEmpty(canonical.Namespace))
        {
            return canonical;
        }

        if (MatchUniqueType(printed) is { } matched && TypeKeyFor(matched.Index) is { } key)
        {
            return key;
        }

        return printed;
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
            var substituted = SubstitutedType(entry.Value.DataIndex, model, inflated, model.Evidence, parametersInScope: true);
            var key = substituted switch
            {
                TypeConstraint.ManagedReference { Type: { } reference } => reference,
                TypeConstraint.ManagedValue { Type: var value } => value,
                TypeConstraint.Enum { Type: var enumeration } => enumeration,
                TypeConstraint.Integer { Width: 1 } => new TypeKey("mscorlib.dll", "System", "Boolean"),
                TypeConstraint.Integer { Width: 8, Signedness: Signedness.Signed } => new TypeKey("mscorlib.dll", "System", "SByte"),
                TypeConstraint.Integer { Width: 8, Signedness: Signedness.Unsigned } => new TypeKey("mscorlib.dll", "System", "Byte"),
                TypeConstraint.Integer { Width: 16, IsCharacter: true } => new TypeKey("mscorlib.dll", "System", "Char"),
                TypeConstraint.Integer { Width: 16, Signedness: Signedness.Signed } => new TypeKey("mscorlib.dll", "System", "Int16"),
                TypeConstraint.Integer { Width: 16, Signedness: Signedness.Unsigned } => new TypeKey("mscorlib.dll", "System", "UInt16"),
                TypeConstraint.Integer { Width: 32, Signedness: Signedness.Signed } => new TypeKey("mscorlib.dll", "System", "Int32"),
                TypeConstraint.Integer { Width: 32, Signedness: Signedness.Unsigned } => new TypeKey("mscorlib.dll", "System", "UInt32"),
                TypeConstraint.Integer { Width: 64, Signedness: Signedness.Signed } => new TypeKey("mscorlib.dll", "System", "Int64"),
                TypeConstraint.Integer { Width: 64, Signedness: Signedness.Unsigned } => new TypeKey("mscorlib.dll", "System", "UInt64"),
                TypeConstraint.Float { Width: 32 } => new TypeKey("mscorlib.dll", "System", "Single"),
                TypeConstraint.Float { Width: 64 } => new TypeKey("mscorlib.dll", "System", "Double"),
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

        var fieldIndex = slot.DataIndex >= 0 && slot.DataIndex < declaringType.Value.Fields.Count
            ? declaringType.Value.Fields.Start + slot.DataIndex
            : slot.DataIndex;
        if (!_facts.Fields.TryGetValue(fieldIndex, out var fieldFact)
            || fieldFact.Value.DeclaringTypeIndex != typeDefIndex)
        {
            return null;
        }

        var ownerKey = TypeKeyFor(typeDefIndex) ?? DeclaringTypeKey(declaringType.Value);
        if (ownerModel.Value.Kind == 0x15
            && context is { } scope
            && SubstitutedType(slot.ConstrainedType, ownerModel, scope, ownerModel.Evidence, parametersInScope: true) is { } inflated)
        {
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
        return new MetadataUsageBinding(
            Semantics.MetadataUsageKind.Field,
            fieldKey.ToString(),
            Type: ownerKey,
            Field: fieldKey,
            Constant: fieldFact.Value.Offset);
    }

    /// <summary>按引用或完全共享/枚举占位打印出来的实参：object、FGS 占位（Any/Struct）及枚举占位。</summary>
    private static bool IsSharedPlaceholder(TypeKey argument) =>
        argument is { Namespace: "System", Name: "Object" }
        || argument.Name is FullySharedGenericAbi.AnyTypeName
            or FullySharedGenericAbi.StructTypeName
            or FullySharedGenericAbi.AnyTypedefName
            or "SByteEnum" or "ByteEnum" or "Int16Enum" or "UInt16Enum"
            or "Int32Enum" or "UInt32Enum" or "Int64Enum" or "UInt64Enum";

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
