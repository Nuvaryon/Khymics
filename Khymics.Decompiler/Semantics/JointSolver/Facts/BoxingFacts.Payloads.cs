using Khymics.Decompiler.Disassembly;
using Khymics.Decompiler.Structuring;
using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Metadata;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics.Fgs;

namespace Khymics.Decompiler.Semantics.JointSolver;

internal static partial class BoxingFacts
{
    private static partial class ValueBoxSolver
    {
    /// <summary>il2cpp_defaults 里的整数基元类对应的整数类型（ECMA-335 基元宽度）。</summary>
    private static TypeConstraint.Integer? ScalarInteger(string name, EvidenceSet evidence) => name switch
    {
        "SByte" => new TypeConstraint.Integer(8, Signedness.Signed, evidence),
        "Byte" => new TypeConstraint.Integer(8, Signedness.Unsigned, evidence),
        "Int16" => new TypeConstraint.Integer(16, Signedness.Signed, evidence),
        "UInt16" => new TypeConstraint.Integer(16, Signedness.Unsigned, evidence),
        "Char" => new TypeConstraint.Integer(16, Signedness.Unsigned, evidence, IsCharacter: true),
        "Int32" => new TypeConstraint.Integer(32, Signedness.Signed, evidence),
        "UInt32" => new TypeConstraint.Integer(32, Signedness.Unsigned, evidence),
        "Int64" => new TypeConstraint.Integer(64, Signedness.Signed, evidence),
        "UInt64" => new TypeConstraint.Integer(64, Signedness.Unsigned, evidence),
        _ => null
    };

    /// <summary>枚举（metadata 字段表里有 <c>value__</c>）或整数。</summary>
    private static bool IsEnumOrInteger(SemanticExpression payload, IInstanceFieldLookup? lookup) =>
        payload.Type switch
        {
            // 类型未定、又已判定不是地址的载荷：装的就是这颗值（与按 cast_class 装箱同样处理）。
            TypeConstraint.Unknown => true,
            TypeConstraint.Integer or TypeConstraint.Enum => true,
            TypeConstraint.ManagedValue { Type: var type } => lookup?.FindInstanceFieldByName(type, "value__") is not null,
            _ => false
        };

    private static bool IsOffset(SemanticExpression expression, long offset) =>
        expression is SemanticExpression.Constant { Value: { } value }
        && ToInt64(value) == offset;

    private static long? ToInt64(object value) => value switch
    {
        byte number => number,
        sbyte number => number,
        short number => number,
        ushort number => number,
        int number => number,
        uint number => number,
        long number => number,
        ulong number when number <= long.MaxValue => (long)number,
        _ => null
    };

    private static bool HasConstantDisplacement(SemanticExpression expression) =>
        expression is SemanticExpression.Binary { Operator: "+" or "add" or "-" or "sub" } binary
            && (SemanticConstants.TryInt64(binary.Left, out _)
                || SemanticConstants.TryInt64(binary.Right, out _))
        || expression is SemanticExpression.RuntimeIntrinsic
        {
            Name: "arm64.add" or "ptr.add" or "arm64.sub" or "ptr.subtract",
            Arguments.Length: >= 2
        } intrinsic
            && (SemanticConstants.TryInt64(intrinsic.Arguments[0], out _)
                || SemanticConstants.TryInt64(intrinsic.Arguments[1], out _));

    /// <summary>
    /// 汇合后的第二实参在每条前驱里都是栈地址，而且那个槽恰好写过一次标量。
    /// 各路径的位移可以不同（<c>true</c> 和 <c>false</c> 常常各占一字节）。
    /// 收成同一个载体局部，结构化之后就是各分支上的 <c>true</c>/<c>false</c>。
    /// </summary>
    private static SemanticExpression? TryJoinedAddressPayload(
        SemanticExpression rawPayload,
        SemanticExpression payload,
        SemanticExpression typeArgument,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        BoxedStores stores,
        SemanticExpression.RuntimeIntrinsic call,
        IStaticFieldLookup layout,
        string coreLib)
    {
        if ((rawPayload as SemanticExpression.Local ?? payload as SemanticExpression.Local) is not { } local
            || !stores.Every.TryGetValue(local.Id, out var definitions)
            || definitions.Length < 2)
        {
            return null;
        }

        var keys = new List<SlotKey>(definitions.Length);
        foreach (var definition in definitions)
        {
            var address = Unwrap(definition, assignments);
            if (!IsAddress(address) || !TrySlotKey(address, out var key))
            {
                return null;
            }

            if (stores.StoreCounts.GetValueOrDefault(key) != 1
                || !stores.ByLocal.TryGetValue(key, out var stored)
                || !IsScalarPayload(stored, assignments))
            {
                return null;
            }

            keys.Add(key);
        }

        var carrierType = BoxedScalarType(typeArgument, assignments, layout, call.Evidence, coreLib)
            ?? call.Type;
        SemanticExpression.Local? carrier = null;
        foreach (var key in keys)
        {
            if (stores.Carriers.TryGetValue(key, out var existing))
            {
                carrier = existing;
                break;
            }
        }

        carrier ??= new SemanticExpression.Local(
            stores.NextLocalId++,
            null,
            carrierType,
            call.Evidence);
        foreach (var key in keys)
        {
            stores.Carriers[key] = carrier;
        }

        return carrier;
    }

    /// <summary>
    /// 局部的每一处定义都是栈地址。单赋值表解不开汇合，不能再把它当成标量载荷。
    /// </summary>
    private static bool AddressDefinitions(
        SemanticExpression rawPayload,
        SemanticExpression payload,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IReadOnlyDictionary<int, ImmutableArray<SemanticExpression>> every,
        int pointerSize = 8)
    {
        if ((rawPayload as SemanticExpression.Local ?? payload as SemanticExpression.Local) is not { } local
            || !every.TryGetValue(local.Id, out var definitions)
            || definitions.Length == 0)
        {
            return false;
        }

        // 裸栈指针（`x1 = sp`，sp 的定义是「入口 sp - 帧大小」）也是帧地址：几条来路把各自的值存进 [sp] / [sp+24] 再汇合装箱时，
        // 载荷是这两个地址的 φ（Newtonsoft ConvertUtils.TryConvertInternal 的 Guid / TimeSpan / BigInteger）。只认加法会把它当成标量，
        // 装进去的就成了地址本身（`value = (object)num`，静默错码）。
        return definitions.All(definition => IsAddress(Unwrap(definition, assignments)) || Analyst.AddressForm.Of(definition, assignments, pointerSize).IsFrame);
    }

    /// <summary>
    /// <c>il2cpp_defaults.*_class</c> 或 <c>typeof(T)</c> 能对上标量时，载体用那个类型。
    /// 布尔的 0/1 才能写成 <c>false</c>/<c>true</c>，而不是把字节当成整数返回。
    /// 偏移只从画像的 <c>DefaultsClassAt</c> 取，不写死某一版 Unity 的数字。
    /// </summary>
    private static TypeConstraint? BoxedScalarType(
        SemanticExpression typeArgument,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IStaticFieldLookup layout,
        EvidenceSet evidence,
        string coreLib = "mscorlib.dll")
    {
        var current = Unwrap(typeArgument, assignments);
        if (current is SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown",
                Arguments.Length: >= 2
            } load
            && TryConstantOffset(load.Arguments[1], out var offset)
            && layout.DefaultsClassAt(offset) is { } defaults
            && IsScalarClassName(defaults.Name))
        {
            return new TypeConstraint.ManagedValue(defaults, evidence);
        }

        // 运行时结构推断收好的 defaults 类（metadata.type 值形）。
        if (RuntimeStructureFolding.IsDefaultsClassToken(current, layout, out var canonical)
            && IsScalarClassName(canonical.Name))
        {
            return new TypeConstraint.ManagedValue(canonical, evidence);
        }

        if (IsBooleanType(typeArgument, assignments))
        {
            return new TypeConstraint.ManagedValue(
                new TypeKey(coreLib, "System", "Boolean"),
                evidence);
        }

        return null;
    }

    private static string? BoxedScalarFullName(
        SemanticExpression typeArgument,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IStaticFieldLookup layout,
        string coreLib = "mscorlib.dll")
    {
        if (BoxedScalarType(typeArgument, assignments, layout, typeArgument.Evidence, coreLib)
            is TypeConstraint.ManagedValue { Type: { Namespace: "System" } defaults })
        {
            return "System." + defaults.Name;
        }

        if (LiteralClass(typeArgument, assignments) is { Namespace: "System" } literal
            && IsScalarClassName(literal.Name))
        {
            return "System." + literal.Name;
        }

        return null;
    }

    private static SemanticExpression? LeadingFieldOfWiderValue(
        SemanticExpression typeArgument,
        SemanticExpression rawPayload,
        SemanticExpression payload,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        SemanticMethod method,
        IInstanceFieldLookup? lookup,
        int pointerSize = 8)
    {
        if (lookup is null
            || Unwrap(typeArgument, assignments) is not SemanticExpression.RuntimeIntrinsic
            {
                Type: TypeConstraint.ManagedReference { Type: { Namespace: "System" } boxed }
            }
            || ScalarBytes(boxed.Name, pointerSize) is not { } size
            || payload.Type is not TypeConstraint.ManagedValue { Type: { } wider }
            || TypeKey.SameDefinition(wider, boxed)
            || lookup.FindInstanceField(wider, 0, method.Method.DeclaringType) is not { } leading
            || Analyst.ProposalVerifier.WidthOf(leading.Type) != size
            || (leading.Type is TypeConstraint.Float) != (boxed.Name is "Single" or "Double"))
        {
            return null;
        }

        return new SemanticExpression.Field(
            leading.Key,
            SemanticForwarding.Forwardable(rawPayload, payload, assignments),
            false,
            leading.Type,
            payload.Evidence);
    }

    /// <summary>
    /// 载荷是值类型的存储（局部 / 形参 / 字段），类型与装箱的 klass 是同一个值类型定义。
    /// 载荷来自共享泛型代码时，枚举是 il2cpp 按底层整数共享的占位（<c>Nullable&lt;Int32Enum&gt;.get_Value</c>，
    /// vm/Runtime.cpp 的 <c>*_shared_enum</c>）：klass 是底层整数同宽同号的枚举时，装进去的就是这个枚举
    /// （MapWindow 的 <c>string.Format("status {0}, ", pathStatus.Value)</c> 以前留成 call.unknown）。
    /// </summary>
    /// <summary>装箱的是不超过 32 位的整数基元时给出它的整数类型。</summary>
    private static TypeConstraint.Integer? BoxedIntegerType(
        SemanticExpression typeArgument,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        EvidenceSet evidence) =>
        Unwrap(typeArgument, assignments) is SemanticExpression.RuntimeIntrinsic { Type: TypeConstraint.ManagedReference { Type: { Namespace: "System" } boxed } }
            ? boxed.Name switch
            {
                "Int32" => new TypeConstraint.Integer(32, Signedness.Signed, evidence),
                "UInt32" => new TypeConstraint.Integer(32, Signedness.Unsigned, evidence),
                "Int16" => new TypeConstraint.Integer(16, Signedness.Signed, evidence),
                "UInt16" => new TypeConstraint.Integer(16, Signedness.Unsigned, evidence),
                "SByte" => new TypeConstraint.Integer(8, Signedness.Signed, evidence),
                "Byte" => new TypeConstraint.Integer(8, Signedness.Unsigned, evidence),
                _ => null
            }
            : null;

    private static SemanticExpression? LeadingFieldOwnerOfBoxedType(
        SemanticExpression typeArgument,
        SemanticExpression rawPayload,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        SemanticMethod method,
        IInstanceFieldLookup? lookup)
    {
        if (lookup is null
            || rawPayload is not SemanticExpression.Field { IsStatic: false, Receiver: { } owner, Key: var fieldKey }
            || owner is not (SemanticExpression.Parameter or SemanticExpression.Local or SemanticExpression.Field))
        {
            return null;
        }

        TypeKey? ownerKey = owner.Type switch
        {
            TypeConstraint.ManagedValue value => value.Type,
            TypeConstraint.ManagedReference reference => reference.Type,
            TypeConstraint.ManagedByRef { Type: { } byRef } => byRef,
            _ => null
        };
        if (ownerKey is not { } candidate)
        {
            return null;
        }

        if (Unwrap(typeArgument, assignments) is not SemanticExpression.RuntimeIntrinsic klass)
        {
            return null;
        }

        var matchesBoxed = BoxingFacts.TypeOf(klass) is { } boxed
            && SharedStorageFacts.Same(candidate, boxed, null);
        if (!matchesBoxed)
        {
            return null;
        }

        return lookup.FindInstanceField(candidate, 0, method.Method.DeclaringType) is { } first
            && string.Equals(first.Key.Name, fieldKey.Name, StringComparison.Ordinal)
                ? owner
                : null;
    }

    private static int? ScalarConstraintBytes(TypeConstraint constraint) => constraint switch
    {
        TypeConstraint.Integer { Width: var bits } when bits > 0 => Math.Max(1, bits / 8),
        TypeConstraint.Float { Width: var bits } when bits > 0 => bits / 8,
        _ => null
    };

    /// <summary>
    /// 1 参 <c>il2cpp_object_unbox(boxed)</c> 的实参已经脱箱成托管值类型 <c>v</c>（或 <c>box(v)</c>），
    /// 包含异常展开克隆 <c>finally</c> 块中多处结构相等赋值（例如 <c>SortedDictionary.Enumerator</c> 装箱后立即拆箱调 <c>Dispose</c>）：
    /// <c>Unbox(Box(v))</c> 直接还原为 <c>v</c>。
    /// </summary>
    private static SemanticExpression? TryUnboxAlreadyBoxedValue(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IReadOnlyDictionary<int, ImmutableArray<SemanticExpression>> every)
    {
        if (expression is not SemanticExpression.RuntimeIntrinsic
            {
                Operation: RuntimeOperation.Unbox,
                Arguments: [var arg]
            } call
            || !IsBoxLikeName(call.Name) || !BoxingFacts.PlainUnbox(call))
        {
            return null;
        }

        static SemanticExpression? ExtractBoxedValue(SemanticExpression candidate) => candidate switch
        {
            SemanticExpression.Unary { Operator: "box", Operand: var inner } when inner.Type is TypeConstraint.ManagedValue => inner,
            _ when candidate.Type is TypeConstraint.ManagedValue => candidate,
            _ => null
        };

        if (ExtractBoxedValue(arg) is { } direct)
        {
            return direct;
        }

        if (arg is SemanticExpression.Local local)
        {
            if (assignments.TryGetValue(local.Id, out var single) && ExtractBoxedValue(single) is { } fromSingle
                && !EvaluationEffects.AnyObservable(fromSingle))
            {
                return fromSingle;
            }

            if (every.TryGetValue(local.Id, out var defs) && defs.Length > 0)
            {
                SemanticExpression? agreed = null;
                foreach (var def in defs)
                {
                    if (ExtractBoxedValue(def) is not { } item || EvaluationEffects.AnyObservable(item))
                    {
                        return null;
                    }

                    if (agreed is null)
                    {
                        agreed = item;
                    }
                    else if (!SemanticDefinitions.StructurallyEqual(agreed, item))
                    {
                        return null;
                    }
                }

                return agreed;
            }
        }

        return null;
    }

    private static bool IsValueOfBoxedType(
        SemanticExpression typeArgument,
        SemanticExpression rawPayload,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IInstanceFieldLookup? lookup) =>
        // 构造出来的那颗值（寄存器里按位拼的小结构体，RegisterValueConstructionFolding 写成了 `new Vector2Int(x, y)` / `default(T)`）、
        // 拆箱得到的托管值转换，以及完全泛型共享（FGS）类型形参/枚举形参 `Box(typeof(TParam), payload)` 同样就是装进去的值。
        rawPayload is SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Field or SemanticExpression.NewObject
            or SemanticExpression.ArrayElement
            or SemanticExpression.Unary { Operator: "cast" }
            or SemanticExpression.RuntimeIntrinsic { Name: "Default", Arguments.Length: 0 }
        && (rawPayload.Type switch
        {
            TypeConstraint.ManagedValue { Type: var mv } => (TypeKey?)mv,
            TypeConstraint.Enum { Type: var ev } => ev,
            _ => null
        }) is { } value
        && Unwrap(typeArgument, assignments) is SemanticExpression.RuntimeIntrinsic klass
        && BoxingFacts.TypeOf(klass) is { } boxed
        && (SharedStorageFacts.Same(value, boxed, null)
            || MatchesBoxedSharedInstantiation(value, boxed)
            || (IsBareTypeParameter(value) && IsBareTypeParameter(boxed) && string.Equals(value.Name, boxed.Name, StringComparison.Ordinal))
            || IsSharedEnumOf(value, boxed, lookup));

    private static bool MatchesBoxedSharedInstantiation(TypeKey value, TypeKey boxed)
    {
        value = PrintedGenericTypeKeys.Normalize(value);
        boxed = PrintedGenericTypeKeys.Normalize(boxed);
        if (!TypeKey.SameDefinition(value, boxed))
        {
            return false;
        }

        if (!string.IsNullOrEmpty(value.Assembly) && !string.IsNullOrEmpty(boxed.Assembly)
            && !TypeKey.SameAssemblyOrCoreLib(value.Assembly, boxed.Assembly))
        {
            return false;
        }

        if (!value.IsConstructed && !boxed.IsConstructed)
        {
            return !IsBareTypeParameter(value) && !IsBareTypeParameter(boxed);
        }

        if (value.Arguments.Length != boxed.Arguments.Length)
        {
            return false;
        }

        for (var i = 0; i < value.Arguments.Length; i++)
        {
            var vArg = PrintedGenericTypeKeys.Normalize(value.Arguments[i]);
            var bArg = PrintedGenericTypeKeys.Normalize(boxed.Arguments[i]);
            if (SharedStorageFacts.Same(vArg, bArg, null)
                || SharedStorageFacts.Marker(bArg)
                || SharedGenericPlaceholders.IsPlaceholderArgument(bArg)
                || MatchesBoxedSharedInstantiation(vArg, bArg))
            {
                continue;
            }

            return false;
        }

        return true;
    }

    private static bool IsBareTypeParameter(TypeKey key) =>
        string.IsNullOrEmpty(key.Namespace)
        && !key.IsConstructed
        && key.Arity == 0
        && key.Name is { Length: > 0 }
        && !key.Name.EndsWith("[]", StringComparison.Ordinal);

    /// <summary>这一次 <c>Box(klass, 值)</c> 装的就是这颗值时给出它；不是时为 null。</summary>
    internal static SemanticExpression? RecoveredPayload(
        SemanticExpression expression,
        TypeKey? context,
        IInstanceFieldLookup? lookup,
        IReadOnlyDictionary<int, SemanticExpression>? assignments = null,
        IReadOnlySet<int>? addressLocals = null,
        IReadOnlyDictionary<int, ImmutableArray<SemanticExpression>>? everyAssignment = null,
        TargetAbiDescriptor? abi = null)
    {
        if (expression is not SemanticExpression.RuntimeIntrinsic { Arguments: [var klass, var payload, ..] } call
            || !IsBoxLikeName(call.Name)
            || !BoxingFacts.HasTwoOperands(call))
        {
            return null;
        }

        var map = assignments ?? new Dictionary<int, SemanticExpression>();
        if (LiteralClass(klass, map) is not { } target) return null;
        var hasMergedMultiAssignKlass = klass is SemanticExpression.Local kLoc
            && everyAssignment is not null
            && everyAssignment.TryGetValue(kLoc.Id, out var kDefs)
            && kDefs.Length > 1;
        // 同一帧槽或转发后的枚举值（Local / Parameter / Field / ArrayElement / 纯标量表达式）按底层整数基元类装箱：
        // Box 的目标类决定盒子里的实际类型，统一还原为显式强转 `((IntPrimitive)enumPayload)`。
        if ((call.Operation == RuntimeOperation.Box || (call.Operation is null && call.Arguments.Length == 2 && !hasMergedMultiAssignKlass))
            && !(payload is SemanticExpression.Local addrLoc && addressLocals?.Contains(addrLoc.Id) == true)
            && !IsAddress(Unwrap(payload, map))
            && TryCoerceEnumToBoxedUnderlyingInteger(klass, payload, map, lookup, context, call.Evidence) is { } coercedUnderlyingEnum)
        {
            return coercedUnderlyingEnum;
        }

        // 未定性的 `call.unknown` 仅允许精确 2 参且第 0 参为已知非数组基元类型（如 System.Int32/System.UInt64），
        // 绝不把 SZArrayNew 或多参辅助调用误认成装箱。
        if (call.Operation is null)
        {
            if (call.Arguments.Length != 2
                || hasMergedMultiAssignKlass
                || BoxedSystemPrimitiveName(klass, map) is null
                || (payload is SemanticExpression.Local rawLoc && addressLocals?.Contains(rawLoc.Id) == true))
            {
                return null;
            }
        }
        if (IsValueOfBoxedType(klass, payload, map, lookup))
        {
            return payload;
        }

        if (lookup is not null)
        {
            var projected = ProjectValue(target, payload, map, lookup, context, addressLocals, out var blocked);
            if (projected is not null || blocked) return projected;
        }

        // 基元装箱（`il2cpp_value_box(typeof(Int32), &slot)`）：经帧槽转发或描出数组读（BoundHelperFolding）还原后，
        // 载荷本身（或其单赋值定义，如 `arr[i]`）已具有与装箱类型精确匹配的基元类型。
        if (IsPrimitiveOfBoxedType(klass, payload, map, addressLocals, everyAssignment, abi))
        {
            return payload;
        }

        // ARM64 64 位寄存器承载的循环计数器 / 标量整数（i64:Unknown，如 `index + 1`）经帧槽转发进入 `box(typeof(Int32), val)`：
        // 只有明确证明它不是帧/对象地址时，才按装箱基元类型收窄回 `(int)val`，防止把未转发的原始 `&slot` 误当成整数装箱。
        if (TryCoerceWideScalarPrimitive(klass, payload, map, addressLocals, everyAssignment, abi, deferBooleanTruth: false) is { } narrowed)
        {
            return narrowed;
        }

        return null;
    }

    private static SemanticExpression? TryCoerceEnumToBoxedUnderlyingInteger(
        SemanticExpression typeArgument,
        SemanticExpression payload,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IInstanceFieldLookup? lookup,
        TypeKey? context,
        EvidenceSet evidence)
    {
        var primName = BoxedSystemPrimitiveName(typeArgument, assignments);
        if (primName is null || ScalarInteger(primName, evidence) is not { IsCharacter: false } targetInt)
        {
            return null;
        }

        TypeConstraint.Integer? underlying = payload.Type switch
        {
            TypeConstraint.Enum e when e.Underlying.Width > 0 => e.Underlying,
            TypeConstraint.Enum e when lookup?.FindInstanceField(e.Type, 0, context) is { Key.Name: "value__", Type: TypeConstraint.Integer u } => u,
            TypeConstraint.ManagedValue { Type: var owner }
                when lookup?.FindInstanceField(owner, 0, context) is { Key.Name: "value__", Type: TypeConstraint.Integer u2 } => u2,
            _ => null
        };
        if (underlying is not { Width: > 0 } enumInt
            || enumInt.Width != targetInt.Width
            || enumInt.Signedness != targetInt.Signedness)
        {
            return null;
        }

        return new SemanticExpression.Unary("cast", payload, targetInt, evidence);
    }

    private static string? BoxedSystemPrimitiveName(
        SemanticExpression typeArgument,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        if (Unwrap(typeArgument, assignments) is not SemanticExpression.RuntimeIntrinsic klass)
        {
            return null;
        }

        if (FactDbVirtualDispatchResolver.TryParseTypeUsageName(klass.Name, out _, out var fullName))
        {
            var colon = fullName.LastIndexOf(':');
            var qualified = colon >= 0 ? fullName[(colon + 1)..] : fullName;
            if (qualified.StartsWith("System.", StringComparison.Ordinal))
            {
                return qualified["System.".Length..];
            }
        }

        return klass.Type is TypeConstraint.ManagedReference { Type: { Namespace: "System", Name: var directName and not "Type" } }
            ? directName
            : null;
    }

    private static SemanticExpression? TryCoerceWideScalarPrimitive(
        SemanticExpression typeArgument,
        SemanticExpression rawPayload,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IReadOnlySet<int>? addressLocals,
        IReadOnlyDictionary<int, ImmutableArray<SemanticExpression>>? everyAssignment = null,
        TargetAbiDescriptor? abi = null,
        bool deferBooleanTruth = false)
    {
        var boxedName = BoxedSystemPrimitiveName(typeArgument, assignments);
        if (boxedName is null)
        {
            return null;
        }

        var evidence = rawPayload.Evidence;
        TypeConstraint? targetType = boxedName switch
        {
            "Boolean" => new TypeConstraint.Integer(1, Signedness.Unsigned, evidence),
            "SByte" => new TypeConstraint.Integer(8, Signedness.Signed, evidence),
            "Byte" => new TypeConstraint.Integer(8, Signedness.Unsigned, evidence),
            "Int16" => new TypeConstraint.Integer(16, Signedness.Signed, evidence),
            "UInt16" => new TypeConstraint.Integer(16, Signedness.Unsigned, evidence),
            "Char" => new TypeConstraint.Integer(16, Signedness.Unsigned, evidence, IsCharacter: true),
            "Int32" => new TypeConstraint.Integer(32, Signedness.Signed, evidence),
            "UInt32" => new TypeConstraint.Integer(32, Signedness.Unsigned, evidence),
            "Int64" => new TypeConstraint.Integer(64, Signedness.Signed, evidence),
            "UInt64" => new TypeConstraint.Integer(64, Signedness.Unsigned, evidence),
            _ => null
        };
        if (targetType is null)
        {
            return null;
        }

        var unwrapped = Unwrap(rawPayload, assignments);
        if (unwrapped.Type is not TypeConstraint.Integer
            || !IsProvablyNonAddressScalar(rawPayload, assignments, addressLocals, everyAssignment, abi))
        {
            return null;
        }

        if (boxedName == "Boolean")
        {
            if (deferBooleanTruth)
            {
                return rawPayload;
            }

            return rawPayload.Type is TypeConstraint.Integer { Width: > 1 }
                && rawPayload is not SemanticExpression.Parameter
                && !(rawPayload is SemanticExpression.Local boolLoc && !assignments.ContainsKey(boolLoc.Id))
                    ? AsBoxedScalar(IntegerStrengthFolding.AsBoolean(rawPayload, assignments), "System.Boolean")
                    : AsBoxedScalar(rawPayload, "System.Boolean");
        }

        if (rawPayload.Type is TypeConstraint.Integer srcInt
            && targetType is TypeConstraint.Integer dstInt
            && srcInt.Width == dstInt.Width
            && srcInt.IsCharacter == dstInt.IsCharacter)
        {
            return rawPayload;
        }

        return new SemanticExpression.Unary("cast", rawPayload, targetType, evidence);
    }

    private static bool IsDefiniteAddressKind(Analysis.Origins.AddressKind kind) =>
        kind is Analysis.Origins.AddressKind.Frame
            or Analysis.Origins.AddressKind.StackRegion
            or Analysis.Origins.AddressKind.Image;

    private static bool IsProvablyNonAddressScalar(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IReadOnlySet<int>? addressLocals,
        IReadOnlyDictionary<int, ImmutableArray<SemanticExpression>>? everyAssignment = null,
        TargetAbiDescriptor? abi = null)
    {
        abi ??= TargetAbiDescriptor.Aapcs64;
        if (Analysis.Origins.OriginScope.Current is { } facts
            && Analysis.Origins.OriginScope.FormOf(expression) is { } form
            && IsDefiniteAddressKind(facts.Classify(form).Kind))
        {
            return false;
        }

        var visited = new HashSet<int>();
        return Check(expression, depth: 0);

        bool Check(SemanticExpression node, int depth)
        {
            if (depth > 8)
            {
                return false;
            }

            switch (node)
            {
                case SemanticExpression.Constant constant:
                    return SemanticConstants.TryInt64(constant, out _);
                case SemanticExpression.Parameter parameter:
                    return parameter.Type is TypeConstraint.Integer or TypeConstraint.Enum
                        && !ByRefParameterAccessFolding.IsByRef(parameter);
                case SemanticExpression.Field field:
                    return field.Type is TypeConstraint.Integer or TypeConstraint.Enum;
                case SemanticExpression.ArrayElement element:
                    return element.Type is TypeConstraint.Integer or TypeConstraint.Enum
                        || element.Type is TypeConstraint.Unknown
                            && ManagedArrayType.TryElement(element.Array.Type, out var arrElemType)
                            && arrElemType is TypeConstraint.Integer or TypeConstraint.Enum;
                case SemanticExpression.Call call:
                    return call.Type is TypeConstraint.Integer or TypeConstraint.Enum;
                case SemanticExpression.RuntimeIntrinsic { Name: "array.length" }:
                    return true;
                case SemanticExpression.Local local:
                    if (abi.IsStackPointerRegister(local.PreferredName)
                        || (IsFramePointerName(local.PreferredName, abi) && addressLocals is null)
                        || local.Type is not (TypeConstraint.Integer or TypeConstraint.Enum)
                        || addressLocals?.Contains(local.Id) == true)
                    {
                        return false;
                    }

                    if (Analysis.Origins.OriginScope.Current is { } f
                        && Analysis.Origins.OriginScope.FormOf(local) is { } lf
                        && IsDefiniteAddressKind(f.Classify(lf).Kind))
                    {
                        return false;
                    }

                    if (!visited.Add(local.Id))
                    {
                        return true;
                    }

                    if (assignments.TryGetValue(local.Id, out var defined))
                    {
                        return Check(defined, depth + 1);
                    }

                    // 多次赋值的循环标量（如 `i = 0; i = i + 1`）：仅当所有赋值均证为非地址标量时才放行；
                    // 无任何赋值的 64 位 live-in 局部（如裸指针 `p`）绝不可视作非地址标量！
                    if (everyAssignment is not null
                        && everyAssignment.TryGetValue(local.Id, out var defs)
                        && defs.Length > 0)
                    {
                        return defs.All(def => Check(def, depth + 1));
                    }

                    return local.Type is TypeConstraint.Integer { Width: > 0 and < 64 } or TypeConstraint.Enum;
                case SemanticExpression.Unary
                {
                    Operator: "cast" or "truncate" or "zero_extend" or "sign_extend" or "-" or "~" or "!",
                    Operand: var operand
                }:
                    return Check(operand, depth + 1);
                case SemanticExpression.Binary
                {
                    Operator: "+" or "-" or "*" or "/" or "%" or "&" or "|" or "^" or "<<" or ">>" or ">>u" or ">>>",
                    Left: var left,
                    Right: var right
                }:
                    return Check(left, depth + 1) && Check(right, depth + 1);
                case SemanticExpression.RuntimeIntrinsic
                {
                    Name: "ssa.select" or "cselect",
                    Arguments: [_, var whenTrue, var whenFalse]
                }:
                    return Check(whenTrue, depth + 1) && Check(whenFalse, depth + 1);
                default:
                    return false;
            }
        }
    }

    private static bool IsFramePointerName(string? name, TargetAbiDescriptor abi) =>
        !string.IsNullOrWhiteSpace(name)
        && (string.Equals(name, abi.FramePointerRegister, StringComparison.OrdinalIgnoreCase)
            || abi.Architecture == TargetArchitecture.Arm64 && string.Equals(name, "x29", StringComparison.OrdinalIgnoreCase));

    /// <summary>收集整方法中任何可能持有栈帧/对象/内部指针的局部集合（用于区分标量整数与未转发的 i64 地址）。</summary>
    internal static HashSet<int> CollectAddressLocals(SemanticMethod method, TargetAbiDescriptor? abi = null)
    {
        abi ??= TargetAbiDescriptor.For(method.Abi);
        var addressLocals = new HashSet<int>();
        var assignedIds = new HashSet<int>();
        var assignEdges = new List<(int Target, SemanticExpression Value)>();
        foreach (var block in method.Blocks)
        {
            foreach (var statement in block.Statements)
            {
                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target })
                {
                    assignedIds.Add(target.Id);
                }
            }
        }

        foreach (var block in method.Blocks)
        {
            foreach (var statement in block.Statements)
            {
                if (statement is not SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value })
                {
                    continue;
                }

                assignEdges.Add((target.Id, value));
                if (abi.IsStackPointerRegister(target.PreferredName)
                    || target.Type is TypeConstraint.ManagedReference or TypeConstraint.ManagedByRef or TypeConstraint.NativePointer
                        or TypeConstraint.ManagedValue { Type.Name: "IntPtr" or "UIntPtr" or FullySharedGenericAbi.StructTypeName }
                    || Analysis.Origins.OriginScope.Current is { } facts
                        && Analysis.Origins.OriginScope.FormOf(value) is { } form
                        && IsDefiniteAddressKind(facts.Classify(form).Kind)
                    || LooksDirectlyAddressLike(value, assignedIds, abi))
                {
                    addressLocals.Add(target.Id);
                }
            }
        }

        var changed = true;
        for (var round = 0; changed && round < 8; round++)
        {
            changed = false;
            foreach (var (target, value) in assignEdges)
            {
                if (addressLocals.Contains(target))
                {
                    continue;
                }

                if (SemanticExpressionWalk.All(value).Any(node => node is SemanticExpression.Local local && addressLocals.Contains(local.Id)))
                {
                    addressLocals.Add(target);
                    changed = true;
                }
            }
        }

        return addressLocals;

        // AArch64 `-fomit-frame-pointer` 下 clang 常将 x29 作为普通 callee-saved 标量寄存器（如循环计数 `x29 = 0; x29 = x29 + 1`）；
        // 只有未被赋值的 live-in x29 才固有地代表帧指针，有赋值的 x29 局部按其 RHS 是否含地址决定。
        static bool LooksDirectlyAddressLike(SemanticExpression expr, HashSet<int> assignedIds, TargetAbiDescriptor abi) =>
            SemanticExpressionWalk.All(expr).Any(node => node switch
            {
                SemanticExpression.Local { PreferredName: var name } when abi.IsStackPointerRegister(name) => true,
                SemanticExpression.Local { PreferredName: var name, Id: var fpId }
                    when IsFramePointerName(name, abi) && !assignedIds.Contains(fpId) => true,
                SemanticExpression.Parameter p when ByRefParameterAccessFolding.IsByRef(p) => true,
                SemanticExpression.RuntimeIntrinsic
                {
                    Name: "ptr.add" or "ptr.subtract" or "frame.slot" or "unknown"
                        or WritebackFolding.AddressWriteback or WritebackFolding.StoreWriteback
                } => true,
                SemanticExpression.RuntimeIntrinsic { Operation: RuntimeOperation.Unbox } => true,
                _ => node.Type is TypeConstraint.ManagedReference or TypeConstraint.ManagedByRef or TypeConstraint.NativePointer
                    or TypeConstraint.ManagedValue { Type.Name: "IntPtr" or "UIntPtr" or FullySharedGenericAbi.StructTypeName }
            });
    }

    private static bool IsPrimitiveOfBoxedType(
        SemanticExpression typeArgument,
        SemanticExpression rawPayload,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IReadOnlySet<int>? addressLocals = null,
        IReadOnlyDictionary<int, ImmutableArray<SemanticExpression>>? everyAssignment = null,
        TargetAbiDescriptor? abi = null)
    {
        var boxedName = BoxedSystemPrimitiveName(typeArgument, assignments);
        if (boxedName is null)
        {
            return false;
        }

        var unwrapped = Unwrap(rawPayload, assignments);
        if ((boxedName is "Int64" or "UInt64" || IsAddress(unwrapped))
            && !IsProvablyNonAddressScalar(rawPayload, assignments, addressLocals, everyAssignment, abi))
        {
            return false;
        }

        static bool MatchesBoxedScalarType(string scalarName, TypeConstraint candidateType) =>
            scalarName switch
            {
                "Boolean" => candidateType is TypeConstraint.Integer { Width: 1 },
                "SByte" => candidateType is TypeConstraint.Integer { Width: 8, Signedness: Signedness.Signed },
                "Byte" => candidateType is TypeConstraint.Integer { Width: 8, Signedness: Signedness.Unsigned or Signedness.Unknown },
                "Int16" => candidateType is TypeConstraint.Integer { Width: 16, Signedness: Signedness.Signed },
                "UInt16" or "Char" => candidateType is TypeConstraint.Integer { Width: 16, Signedness: Signedness.Unsigned or Signedness.Unknown },
                "Int32" => candidateType is TypeConstraint.Integer { Width: 32, Signedness: Signedness.Signed or Signedness.Unknown },
                "UInt32" => candidateType is TypeConstraint.Integer { Width: 32, Signedness: Signedness.Unsigned },
                "Int64" => candidateType is TypeConstraint.Integer { Width: 64, Signedness: Signedness.Signed },
                "UInt64" => candidateType is TypeConstraint.Integer { Width: 64, Signedness: Signedness.Unsigned },
                "Single" => candidateType is TypeConstraint.Float { Width: 32 },
                "Double" => candidateType is TypeConstraint.Float { Width: 64 },
                _ => false
            };

        var payloadType = unwrapped.Type;
        if (payloadType is TypeConstraint.Unknown
            && unwrapped is SemanticExpression.ArrayElement element
            && ManagedArrayType.TryElement(element.Array.Type, out var elemType))
        {
            payloadType = elemType;
        }

        if (MatchesBoxedScalarType(boxedName, payloadType))
        {
            return true;
        }

        if (unwrapped is SemanticExpression.RuntimeIntrinsic
            {
                Name: "ssa.select" or "cselect",
                Arguments: [_, var whenTrue, var whenFalse]
            })
        {
            var trueUnwrapped = Unwrap(whenTrue, assignments);
            var falseUnwrapped = Unwrap(whenFalse, assignments);
            if (MatchesBoxedScalarType(boxedName, trueUnwrapped.Type)
                && MatchesBoxedScalarType(boxedName, falseUnwrapped.Type))
            {
                return true;
            }
        }

        return false;
    }

    /// <summary>
    /// <c>Box(klass, &amp;t)</c> 的 &amp;t 要到帧槽恢复之后才变成值类型局部 t 本身，那时前面几轮装箱折叠早跑完了：
    /// 帧槽恢复之后再看一遍，载荷是那颗装箱类型的值（局部 / 形参 / 字段）就是它（传给 object 形参即隐式装箱）。
    /// sanandreas WorldSystem 与 game_2 HeseriKit 的 <c>string.Format("{0}", 枚举 / 结构体)</c>。
    /// </summary>
    public static (SemanticMethod Method, int Folded) FoldRecoveredPayloads(SemanticMethod method, IInstanceFieldLookup? lookup)
    {
        ArgumentNullException.ThrowIfNull(method);
        var coreLib = SemanticLayoutHelper.CoreLibAssembly(method, lookup);
        var abi = TargetAbiDescriptor.For(method.Abi);
        var assignments = SingleAssignments(method);
        var everyAssignment = EveryAssignment(method);
        // 不同分支各自装载同一个类型常量时，汇合处仍能确定装箱类。
        Dictionary<int, SemanticExpression>? boxAssignments = null;
        HashSet<int>? excluded = null;
        foreach (var (id, writes) in everyAssignment)
        {
            if (writes.Length > 1
                && writes[0] is SemanticExpression.RuntimeIntrinsic token
                && BoxingFacts.IsToken(token)
                && token.Name.StartsWith("metadata.type:", StringComparison.Ordinal)
                && writes.All(value => SemanticDefinitions.StructurallyEqual(token, value)))
            {
                if (excluded is null)
                {
                    excluded = SemanticDefinitions.ByRefArguments(method);
                    excluded.UnionWith(SemanticDefinitions.PartiallyWritten(method));
                }

                if (!excluded.Contains(id))
                {
                    boxAssignments ??= new(assignments);
                    boxAssignments[id] = token;
                }
            }
        }

        var addressLocals = CollectAddressLocals(method, abi);
        var folded = 0;
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var statements = block.Statements.ToBuilder();
            var changed = false;
            for (var index = 0; index < statements.Count; index++)
            {
                var next = SemanticExpressionRewrite.Statement(statements[index], expression =>
                {
                    var types = boxAssignments is not null && expression is SemanticExpression.RuntimeIntrinsic { Operation: RuntimeOperation.Box }
                        ? boxAssignments
                        : assignments;
                    if (RecoveredPayload(expression, method.Method.DeclaringType, lookup, types, addressLocals, everyAssignment, abi) is not { } payload)
                    {
                        return expression;
                    }

                    folded++;
                    return payload.Type is TypeConstraint.Integer or TypeConstraint.Float or TypeConstraint.Unknown
                        || (payload.Type is TypeConstraint.ManagedValue valueType
                            && NeedsAggregateBox(lookup, valueType, method.Method.DeclaringType))
                        ? new SemanticExpression.Unary(
                            "box",
                            payload,
                            new TypeConstraint.ManagedReference(BoxedObjectFor(coreLib), expression.Evidence),
                            expression.Evidence)
                        : payload;
                });
                if (!ReferenceEquals(next, statements[index]))
                {
                    statements[index] = next;
                    changed = true;
                }
            }

            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(block.Id, statements.ToImmutable(), block.ExceptionSuccessors);
            }
        }

        var current = folded == 0
            ? method
            : SemanticReachability.KeepReachable(method, rewritten);

        // 装箱脱壳后（含克隆 finally 块内结构相等的多处赋值），紧随的 1 参 `Unbox(Box(v))` 直接还原为 `v`。
        var unboxAssignments = SingleAssignments(current);
        var unboxEvery = EveryAssignment(current);
        var unboxRewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in current.Blocks)
        {
            var statements = block.Statements.ToBuilder();
            var changed = false;
            for (var index = 0; index < statements.Count; index++)
            {
                var next = SemanticExpressionRewrite.Statement(statements[index], expression =>
                {
                    if (TryUnboxAlreadyBoxedValue(expression, unboxAssignments, unboxEvery) is not { } unboxed)
                    {
                        return expression;
                    }

                    folded++;
                    return unboxed;
                });
                if (!ReferenceEquals(next, statements[index]))
                {
                    statements[index] = next;
                    changed = true;
                }
            }

            if (changed)
            {
                unboxRewritten[block.Id] = new SemanticBlock(block.Id, statements.ToImmutable(), block.ExceptionSuccessors);
            }
        }

        if (unboxRewritten.Count > 0)
        {
            current = SemanticReachability.KeepReachable(current, unboxRewritten);
        }

        current = FoldBoxedEnumNewObjects(current, lookup, ref folded);

        return folded == 0
            ? (method, 0)
            : (current, folded);
    }

    /// <summary>
    /// 装箱枚举构造折叠：当 <c>il2cpp_object_new(EnumType)</c>（或带未消费 ABI 占位寄存器的装箱）残留在语义图中表现为
    /// <c>NewObject(EnumType, args, Type = ManagedReference(EnumType))</c> 时，枚举在 ECMA-335 中绝无实例构造器，
    /// 若其参数仅由未绑定 live-in / <c>Default()</c> 占位组成或包含唯一一颗整型常量载荷，直接代数收敛为 <c>Constant(value, Enum(EnumType, underlying))</c>，
    /// 并同步消除因此失活的纯占位单赋值局部。
    /// </summary>
    internal static SemanticMethod FoldBoxedEnumNewObjects(
        SemanticMethod method,
        IInstanceFieldLookup? lookup,
        ref int folded)
    {
        var singleDefs = SingleAssignments(method);
        var context = method.Method.DeclaringType;
        var consumedLocals = new HashSet<int>();
        var enumFolded = 0;

        static bool IsAbiPlaceholder(SemanticExpression expr) =>
            expr is SemanticExpression.Unknown { Reason: var reason }
                && reason.StartsWith("未绑定的 SSA live-in ", StringComparison.Ordinal)
            || expr is SemanticExpression.RuntimeIntrinsic { Name: "Default", Arguments.IsEmpty: true };

        static bool IsNonEnumFrameworkOrGeneratedType(TypeKey type) =>
            type.Name.Contains('<', StringComparison.Ordinal)
            || type.Name.Contains("DisplayClass", StringComparison.Ordinal)
            || type is { Namespace: "System", Name: "Object" or "String" or "Exception" or "Action" or "Func" or "Delegate" or "MulticastDelegate" or "Array" or "Type" }
            || type.Name.StartsWith("Action`", StringComparison.Ordinal)
            || type.Name.StartsWith("Func`", StringComparison.Ordinal)
            || type.Name.Contains("Predicate", StringComparison.Ordinal);

        SemanticExpression? TryFoldEnumNewObject(SemanticExpression expr)
        {
            if (expr is not SemanticExpression.NewObject
                {
                    ObjectType: var enumType,
                    Arguments: var args,
                    Type: TypeConstraint.ManagedReference { Type: { } refType },
                    Members.IsDefaultOrEmpty: true,
                    ParameterTypes.IsDefaultOrEmpty: true
                } created
                || args.IsDefaultOrEmpty
                || !TypeKey.SameDefinition(refType, enumType))
            {
                return null;
            }

            TypeConstraint.Integer? underlying = null;
            if (lookup is not null)
            {
                var valueField = lookup.FindInstanceFieldByName(enumType, "value__", context)
                    ?? (lookup.FindInstanceField(enumType, 0, context) is { Key.Name: "value__" } f0 ? f0 : null);
                underlying = valueField?.Type switch
                {
                    TypeConstraint.Integer intType => intType,
                    TypeConstraint.Enum { Underlying: var enumUnderlying } => enumUnderlying,
                    _ => null
                };
                if (underlying is null)
                {
                    return null;
                }
            }
            else if (IsNonEnumFrameworkOrGeneratedType(enumType))
            {
                return null;
            }

            long? singlePayload = null;
            var placeholderCount = 0;
            var localArgs = new List<int>(args.Length);
            foreach (var rawArg in args)
            {
                var cur = rawArg;
                for (var depth = 0; depth < 6 && cur is SemanticExpression.Local loc; depth++)
                {
                    localArgs.Add(loc.Id);
                    if (!singleDefs.TryGetValue(loc.Id, out var def))
                    {
                        break;
                    }

                    cur = def;
                }

                if (IsAbiPlaceholder(cur))
                {
                    placeholderCount++;
                    continue;
                }

                if (cur is SemanticExpression.Constant { Type: TypeConstraint.Integer or TypeConstraint.Enum, Value: { } rawVal }
                    && ToInt64(rawVal) is { } intVal)
                {
                    if (singlePayload is not null)
                    {
                        return null;
                    }

                    singlePayload = intVal;
                    continue;
                }

                return null;
            }

            if (lookup is null && placeholderCount == 0)
            {
                return null;
            }

            var effectiveUnderlying = (underlying ?? new TypeConstraint.Integer(32, Signedness.Signed, created.Evidence)) with
            {
                Evidence = created.Evidence
            };
            var enumConstraint = new TypeConstraint.Enum(enumType, effectiveUnderlying, created.Evidence);
            foreach (var id in localArgs)
            {
                consumedLocals.Add(id);
            }

            enumFolded++;
            return new SemanticExpression.Constant(singlePayload ?? 0L, enumConstraint, created.Evidence);
        }

        var rewrittenBlocks = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var statements = block.Statements.ToBuilder();
            var blockChanged = false;
            for (var i = 0; i < statements.Count; i++)
            {
                var nextStmt = SemanticExpressionRewrite.Statement(statements[i], expr => TryFoldEnumNewObject(expr) ?? expr);
                if (!ReferenceEquals(nextStmt, statements[i]))
                {
                    statements[i] = nextStmt;
                    blockChanged = true;
                }
            }

            if (blockChanged)
            {
                rewrittenBlocks[block.Id] = new SemanticBlock(block.Id, statements.ToImmutable(), block.ExceptionSuccessors);
            }
        }

        if (enumFolded == 0)
        {
            return method;
        }

        folded += enumFolded;
        var updated = SemanticReachability.KeepReachable(method, rewrittenBlocks);
        if (consumedLocals.Count == 0)
        {
            return updated;
        }

        // Prune dead ABI-placeholder single-assignment locals (`x1 = live-in`, `x2 = Default()`) orphaned by the folded NewObject.
        var stillRead = new HashSet<int>();
        foreach (var block in updated.Blocks)
        {
            foreach (var stmt in block.Statements)
            {
                var targetLocal = (stmt as SemanticStatement.Assign)?.Target as SemanticExpression.Local;
                foreach (var loc in SemanticExpressionWalk.All(stmt).OfType<SemanticExpression.Local>())
                {
                    if (!ReferenceEquals(loc, targetLocal))
                    {
                        stillRead.Add(loc.Id);
                    }
                }
            }
        }

        var prunedBlocks = new Dictionary<int, SemanticBlock>();
        foreach (var block in updated.Blocks)
        {
            var kept = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            var dropped = false;
            foreach (var stmt in block.Statements)
            {
                if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local loc, Value: var rhs }
                    && consumedLocals.Contains(loc.Id)
                    && !stillRead.Contains(loc.Id)
                    && !(updated.Locals.Symbols.TryGetValue(loc.Id, out var sym) && sym.IsCaptured)
                    && IsAbiPlaceholder(rhs))
                {
                    dropped = true;
                    continue;
                }

                kept.Add(stmt);
            }

            if (dropped)
            {
                prunedBlocks[block.Id] = new SemanticBlock(block.Id, kept.ToImmutable(), block.ExceptionSuccessors);
            }
        }

        return prunedBlocks.Count == 0 ? updated : SemanticReachability.KeepReachable(updated, prunedBlocks);
    }

    /// <summary>
    /// 只有一个实例字段的值类型（<c>struct ArrayWrapper&lt;T&gt; { T[] array; }</c> 或 <c>struct NetworkInstanceId { uint m_Value; }</c>）：
    /// 帧槽恢复常把这颗值收成它唯一的字段（槽里那 4/8 字节就是字段），Box 的载荷于是是字段的值，装进去的是以它为字段的那颗值。
    /// 载荷得是值本身（局部 / 形参 / 字段读），且对标量字段必须证实非地址，防止把槽地址误当成整数。
    /// </summary>
    private static SemanticExpression? ProjectValue(
        TypeKey boxed,
        SemanticExpression rawPayload,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IInstanceFieldLookup lookup,
        TypeKey? context,
        IReadOnlySet<int>? addressLocals,
        out bool blocked)
    {
        blocked = false;
        if (BoxingFacts.LeadingValue(rawPayload, boxed, lookup, context) is { } inner) return inner;
        if (rawPayload is not (SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Field)
            || lookup.IsValueType(boxed, context) != true
            || FactDbSemanticAdapters.IsPrimitiveValueType(boxed)
            || lookup.ValueTypeInstanceFields(boxed, context) is not [{ Offset: 0 } field]
            || string.Equals(field.Key.Name, "value__", StringComparison.Ordinal))
        {
            return null;
        }

        SemanticExpression? fieldArgument = null;
        if (BoxingFacts.AcceptsField(field.Type, rawPayload.Type, lookup, context))
        {
            fieldArgument = rawPayload;
        }
        else if (field.Type is TypeConstraint.Integer fieldInt
            && rawPayload.Type is TypeConstraint.Integer payloadInt
            && !(payloadInt.Width >= 64 && rawPayload is SemanticExpression.Local local && addressLocals?.Contains(local.Id) == true)
            && !IsAddress(Unwrap(rawPayload, assignments))
            && (payloadInt.Width == fieldInt.Width || (fieldInt.Width <= 32 && payloadInt.Width <= 32)))
        {
            fieldArgument = payloadInt.Width == fieldInt.Width && payloadInt.Signedness == fieldInt.Signedness
                ? rawPayload
                : new SemanticExpression.Unary("cast", rawPayload, fieldInt, rawPayload.Evidence);
        }
        else if (field.Type is TypeConstraint.Float fieldFloat
            && rawPayload.Type is TypeConstraint.Float payloadFloat
            && payloadFloat.Width == fieldFloat.Width)
        {
            fieldArgument = rawPayload;
        }
        else if (field.Type is TypeConstraint.Enum fieldEnum
            && rawPayload.Type is TypeConstraint.Integer enumPayloadInt
            && !(enumPayloadInt.Width >= 64 && rawPayload is SemanticExpression.Local enumLocal && addressLocals?.Contains(enumLocal.Id) == true)
            && !IsAddress(Unwrap(rawPayload, assignments))
            && enumPayloadInt.Width <= fieldEnum.Underlying.Width)
        {
            fieldArgument = new SemanticExpression.Unary("cast", rawPayload, fieldEnum, rawPayload.Evidence);
        }

        // A known field value is not a boxed object, even when no C# construction is legal.
        if (fieldArgument is null) return null;
        var result = BoxingFacts.ConstructField(boxed, field, fieldArgument, lookup, context);
        blocked = result is null;
        return result;
    }

    /// <summary>
    /// 被装箱的类是一颗不超过 8 字节的结构体（不是基元、不是枚举）：一个零常量盖住了它的全部字节，装进去的是它的零值。
    /// 更大的结构体不认——前递给出的只是槽里头一个寄存器字，后面的字节是不是零看不出来。
    /// </summary>
    private static SemanticExpression? SmallStructZero(
        SemanticExpression typeArgument,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IInstanceFieldLookup? lookup,
        EvidenceSet evidence) =>
        lookup is not null
        && Unwrap(typeArgument, assignments) is SemanticExpression.RuntimeIntrinsic
        {
            Type: TypeConstraint.ManagedReference { Type: { } boxed }
        }
        && lookup.IsValueType(boxed) == true
        && !(boxed.Namespace == "System" && (IsScalarClassName(boxed.Name) || boxed.Name is "IntPtr" or "UIntPtr"))
        && lookup.FindInstanceFieldByName(boxed, "value__") is null
        && lookup.UnboxedInstanceSize(boxed) is > 0 and <= 8
            ? new SemanticExpression.RuntimeIntrinsic("Default", [], new TypeConstraint.ManagedValue(boxed, evidence), evidence)
            : null;

    private static bool IsSharedEnumOf(TypeKey placeholder, TypeKey boxed, IInstanceFieldLookup? lookup) =>
        SharedEnumUnderlying(placeholder) is { } underlying
        && lookup?.FindInstanceFieldByName(boxed, "value__")?.Type is TypeConstraint.Integer integer
        && integer.Width == underlying.Width
        && integer.Signedness == underlying.Signedness;

    private static (int Width, Signedness Signedness)? SharedEnumUnderlying(TypeKey key) =>
        string.IsNullOrEmpty(key.Namespace) || key.Namespace == "System"
            ? key.Name switch
            {
                "SByteEnum" => (8, Signedness.Signed),
                "ByteEnum" => (8, Signedness.Unsigned),
                "Int16Enum" => (16, Signedness.Signed),
                "UInt16Enum" => (16, Signedness.Unsigned),
                "Int32Enum" => (32, Signedness.Signed),
                "UInt32Enum" => (32, Signedness.Unsigned),
                "Int64Enum" => (64, Signedness.Signed),
                "UInt64Enum" => (64, Signedness.Unsigned),
                _ => null
            }
            : null;

    private static int? ScalarBytes(string name, int pointerSize = 8) => name switch
    {
        "Boolean" or "Byte" or "SByte" => 1,
        "Char" or "Int16" or "UInt16" => 2,
        "Int32" or "UInt32" or "Single" => 4,
        "IntPtr" or "UIntPtr" => pointerSize,
        "Int64" or "UInt64" or "Double" => 8,
        _ => null
    };

    private static bool IsScalarClassName(string name) =>
        name is "Boolean" or "Char" or "Byte" or "SByte"
            or "Int16" or "UInt16" or "Int32" or "UInt32"
            or "Int64" or "UInt64" or "Single" or "Double";

    /// <summary>
    /// AArch64 的地址是 64 位：≤32 位整数、浮点都不可能是地址；只由它们和常数做加减乘得到的值也不是
    /// （<c>1 + level</c> 是数）。常数与常数相加可能是绝对地址，至少要有一侧是窄值。
    /// </summary>
    private static bool IsNarrowValue(SemanticExpression expression) =>
        expression.Type is TypeConstraint.Integer { Width: > 0 and < 64 } or TypeConstraint.Float
        || expression is SemanticExpression.Binary { Operator: "+" or "-" or "*" or "add" or "sub" or "mul" } arithmetic
            && (IsNarrowValue(arithmetic.Left) || IsNarrowValue(arithmetic.Right))
            && (IsNarrowValue(arithmetic.Left) || arithmetic.Left is SemanticExpression.Constant)
            && (IsNarrowValue(arithmetic.Right) || arithmetic.Right is SemanticExpression.Constant);

    private static bool IsAddress(SemanticExpression expression) =>
        expression is SemanticExpression.Binary { Operator: "+" or "add" }
            or SemanticExpression.RuntimeIntrinsic
            {
                Name: "arm64.add" or "ptr.add" or "arm64.store_writeback"
            };

    private static SemanticExpression Unwrap(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        var current = expression;
        for (var depth = 0; depth < 6; depth++)
        {
            if (current is SemanticExpression.Local local
                && assignments.TryGetValue(local.Id, out var definition))
            {
                current = definition;
                continue;
            }

            return current;
        }

        return current;
    }

    internal static Dictionary<int, SemanticExpression> SingleAssignments(SemanticMethod method)
    {
        var counts = new Dictionary<int, int>();
        var values = new Dictionary<int, SemanticExpression>();
        var identicalPure = new Dictionary<int, bool>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is not SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local local
                } assign)
            {
                continue;
            }

            if (!counts.TryGetValue(local.Id, out var prevCount))
            {
                counts[local.Id] = 1;
                values[local.Id] = assign.Value;
                identicalPure[local.Id] = IsIdempotentPureConstantOrTypeToken(assign.Value);
            }
            else
            {
                counts[local.Id] = prevCount + 1;
                if (identicalPure[local.Id] && !SameIdempotentPureDefinition(values[local.Id], assign.Value))
                {
                    identicalPure[local.Id] = false;
                }
            }
        }

        // 与 SemanticDefinitions 同样的两条：交给 ref / out 形参的局部（`object value = null; TryGetValue(key, out value)`
        // 之后 value 是被调方写的，不是那次清零）、按部分写过的值类型局部，那一次赋值都不是它的值。
        var excluded = SemanticDefinitions.ByRefArguments(method);
        excluded.UnionWith(SemanticDefinitions.PartiallyWritten(method));
        return values
            .Where(entry => (counts[entry.Key] == 1 || identicalPure.GetValueOrDefault(entry.Key)) && !excluded.Contains(entry.Key))
            .ToDictionary(entry => entry.Key, entry => entry.Value);
    }

    private static bool IsIdempotentPureConstantOrTypeToken(SemanticExpression expr) =>
        expr switch
        {
            SemanticExpression.Constant => true,
            SemanticExpression.RuntimeIntrinsic intrinsic =>
                (intrinsic.Kind == SemanticIntrinsicKind.MetadataType
                    || intrinsic.Name.StartsWith("typeof:", StringComparison.Ordinal)
                    || intrinsic.Name.StartsWith("metadata.type:", StringComparison.Ordinal))
                && BoxingFacts.HasPureSlotOperands(intrinsic, expectedBytes: 8, allowRegisterPage: true),
            _ => false
        };

    private static bool SameIdempotentPureDefinition(SemanticExpression left, SemanticExpression right) =>
        (left, right) switch
        {
            (SemanticExpression.Constant a, SemanticExpression.Constant b) => Equals(a.Value, b.Value) && a.Type == b.Type,
            (SemanticExpression.RuntimeIntrinsic a, SemanticExpression.RuntimeIntrinsic b) =>
                IsIdempotentPureConstantOrTypeToken(a)
                && IsIdempotentPureConstantOrTypeToken(b)
                && string.Equals(a.Name, b.Name, StringComparison.Ordinal)
                && a.UsageType == b.UsageType
                && a.Arguments.Length == b.Arguments.Length
                && a.Arguments.Zip(b.Arguments).All(pair => SameIdempotentPureDefinition(pair.First, pair.Second)),
            _ => false
        };

    private readonly record struct SlotKey(int Local, long Displacement);

    private sealed record BoxedStores(
        Dictionary<SlotKey, SemanticExpression> ByLocal,
        Dictionary<SlotKey, int> StoreCounts,
        Dictionary<SlotKey, SemanticExpression.Local> Carriers,
        IReadOnlyDictionary<int, ImmutableArray<SemanticExpression>> Every,
        Dictionary<long, SemanticExpression> ByFrameOffset,
        HashSet<long> ConsumedOffsets,
        Dictionary<int, SemanticExpression> MismatchedSpill,
        HashSet<int> MismatchedConsumed)
    {
        public int NextLocalId { get; set; }

        public Dictionary<long, int> OffsetCounts { get; } = [];

        public Dictionary<SlotKey, int> StoreWidths { get; } = [];

        public Dictionary<long, int> OffsetWidths { get; } = [];

        public Dictionary<long, SemanticExpression.Local> OffsetCarriers { get; } = [];

        /// <summary>地址交给了托管调用（out / ref 实参）的槽：调用写进去的值不经过 store，载体代替不了这一格。</summary>
        public HashSet<SlotKey> EscapedSlots { get; } = [];

        public HashSet<long> EscapedOffsets { get; } = [];

        public Dictionary<int, SemanticExpression?> CarrierClasses { get; } = [];

        /// <summary>
        /// 每一处被载体顶替的 Box 自己的 klass 实参，按顶替它的那颗载体局部的实例记（每处一个新实例；按臂拆开的几次 Box 共用同一个证据对象，不能按证据记）：
        /// 几处 Box 的 klass 不同（汇合处的一次装箱按臂拆开、各带自己的类）时，沿一次写走到的是哪一处，就按哪一处的类定载荷。
        /// </summary>
        public Dictionary<SemanticExpression.Local, SemanticExpression> SiteClasses { get; } = new(ReferenceEqualityComparer.Instance);

        /// <summary>其结果已由 <see cref="TryLoadOfUnbox"/> 折成显式 <c>(T)obj</c> 拆箱强转的局部：原 Unbox 校验已被强转保留，可安全删去。</summary>
        public HashSet<int> FoldedUnboxLocals { get; } = [];
    };

    /// <summary>
    /// 同一格写过不止一次时载体代替这一格：各次写进去的值可以是不同类型（汇合点的 klass 是 φ，
    /// double / long 各走一路），同一格也可能先后被不同 klass 装箱。装出来的只能说是 object；
    /// 按调用的未知类型留给类型推断，会被某一路的值定成 double，long 那路就装成了 double。
    /// </summary>
    private static TypeConstraint CarrierType(SemanticExpression.RuntimeIntrinsic call, string coreLib = "mscorlib.dll") =>
        new TypeConstraint.ManagedReference(BoxedObjectFor(coreLib), call.Evidence);

    /// <summary>
    /// 装箱 helper 的第二实参经常是栈槽地址；配对 <c>store.unknown(value, slot)</c>
    /// 才能找回被装箱的值。丢失 sp 时按相对入口帧的位移再备一份。
    /// </summary>
    private static Dictionary<int, ImmutableArray<SemanticExpression>> EveryAssignment(
        SemanticMethod method)
    {
        var assigns = new Dictionary<int, List<SemanticExpression>>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is not SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local local
                } assign)
            {
                continue;
            }

            if (!assigns.TryGetValue(local.Id, out var values))
            {
                values = [];
                assigns[local.Id] = values;
            }

            values.Add(assign.Value);
        }

        return assigns.ToDictionary(
            entry => entry.Key,
            entry => entry.Value.ToImmutableArray());
    }

    private static int MaxLocalId(SemanticMethod method)
    {
        var max = 0;
        foreach (var expression in method.Blocks
            .SelectMany(block => block.Statements)
            .SelectMany(SemanticExpressionWalk.All))
        {
            if (expression is SemanticExpression.Local local)
            {
                max = Math.Max(max, local.Id);
            }
        }

        return max;
    }

    private static SemanticMethod MaterializeCarriers(
        SemanticMethod method,
        BoxedStores stores,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        ref int folded)
    {
        if (stores.Carriers.Count == 0 && stores.OffsetCarriers.Count == 0)
        {
            return method;
        }

        // 载体只顶替「装箱读这一格」的那些读。这一格的地址还在别处当值用着（没被收成装箱的读：交给值类型方法当 this 的 `(a - b).ToString()` 临时量——
        // 编译器把互不相干的几个临时量排在同一格上）时，写要原样留着：只换成给载体赋值的话那些读就没有定义了
        // （juice-fresh-match3 Counter_.Update：`starsTargetCount.ToString()` 读成「未定义局部值」，以前被补的 `= 0` 盖着）。
        // 留下来确实没人读的写由后面的帧死写清理收走。
        var (addressedKeys, addressedOffsets) = AddressValueUses(method, assignments);

        var byId = method.Blocks.ToDictionary(block => block.Id);
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var changed = false;
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            for (var index = 0; index < block.Statements.Length; index++)
            {
                var statement = block.Statements[index];
                var keyed = false;
                var framed = false;
                SlotKey key = default;
                long offset = 0;
                SemanticExpression.Local? carrier = null;
                if (statement is SemanticStatement.StoreIntrinsic store
                    && ((keyed = TrySlotKey(StoreAddress(store), out key)
                            && stores.Carriers.TryGetValue(key, out carrier))
                        || (framed = TryStoreFrameOffset(store, assignments, out offset)
                            && stores.OffsetCarriers.TryGetValue(offset, out carrier)))
                    && carrier is not null)
                {
                    if (keyed && addressedKeys.Contains(key) || framed && addressedOffsets.Contains(offset))
                    {
                        statements.Add(statement);
                    }

                    // 写进 object 载体就是装箱：显式标出来。当成复制的话，后面的定型会按某一路的值把载体定成 double，
                    // 复制合并也会把载体和值类型局部并成一个（`out long` 的实参成了 object）。
                    // 装进去的类型是这一路上的 klass：`Box(Boolean, &1)` 装的是 true，不是整数 1。
                    var value = store.Arguments[0];
                    // 几处 Box 的 klass 写法不同（按臂拆开的装箱各带自己的类）时表里记的是 null：这一路走到的那次 Box 自己的 klass 仍说得清。
                    if (carrier.Type is TypeConstraint.ManagedReference
                        && stores.CarrierClasses.TryGetValue(carrier.Id, out var klass))
                    {
                        value = AsBoxedScalar(value, PathBoxedClass(byId, block, index, carrier.Id, klass, assignments, stores.SiteClasses));
                    }

                    statements.Add(new SemanticStatement.Assign(
                        carrier,
                        carrier.Type is TypeConstraint.ManagedReference
                            ? new SemanticExpression.Unary("box", value, carrier.Type, value.Evidence)
                            : value,
                        store.Evidence));
                    changed = true;
                    folded++;
                    continue;
                }

                statements.Add(statement);
            }

            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(
                    block.Id,
                    statements.ToImmutable(),
                    block.ExceptionSuccessors);
            }
        }

        return rewritten.Count == 0
            ? method
            : SemanticReachability.KeepReachable(method, rewritten);
    }

    /// <summary>
    /// 载体在每处 Box 上用的 klass 实参。几处 Box 的 klass 写法不同（各自的 φ）时记 null，不按路径定型。
    /// </summary>
    private static void NoteCarrierClass(BoxedStores stores, SemanticExpression.Local carrier, SemanticExpression klass)
    {
        if (!stores.CarrierClasses.TryGetValue(carrier.Id, out var known))
        {
            stores.CarrierClasses[carrier.Id] = klass;
        }
        else if (known is not null && !SemanticDefinitions.StructurallyEqual(known, klass))
        {
            stores.CarrierClasses[carrier.Id] = null;
        }
    }

    /// <summary>
    /// 第 <paramref name="index"/> 句 store 写进载体的值是按哪个类装箱的：从这句顺着无条件跳转走到第一处读载体的句子
    /// （原来的 Box），沿路——连同同一块里 store 之前——最后一次给 klass 局部的定义就是这一路的 klass。
    /// 路上碰到条件分支 / 返回、或 klass 解不成类型元数据时为 null。clang 把各路的 Box 合并到汇合点，
    /// klass 是各路自己装好的 φ（double / int / bool 各走一路），按整体的 φ 是定不了型的。
    /// </summary>
    /// <remarks>
    /// <paramref name="klass"/> 为 null（各处 Box 的 klass 写法不同）时只认这一路走到的那句 Box 自己的 klass 实参：dev146 起汇合处的一次装箱按臂拆成几次，
    /// 各带一个类的元数据常量（Json.NET JPath.TryParseValue 的 double / bool / long 三路），整张表记成 null 之后 `true` 那一路装成了 <c>(object)1</c>（静默错码）。
    /// </remarks>
    private static string? PathBoxedClass(
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        SemanticBlock block,
        int index,
        int carrier,
        SemanticExpression? klass,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IReadOnlyDictionary<SemanticExpression.Local, SemanticExpression>? siteClasses = null)
    {
        var defined = new Dictionary<int, SemanticExpression>();
        for (var at = 0; at < index; at++)
        {
            if (block.Statements[at] is SemanticStatement.Assign { Target: SemanticExpression.Local local } assign)
            {
                defined[local.Id] = assign.Value;
            }
        }

        var current = block;
        var position = index + 1;
        for (var steps = 0; steps < 32; steps++)
        {
            int? next = null;
            for (; position < current.Statements.Length; position++)
            {
                var statement = current.Statements[position];
                if (SemanticExpressionWalk.All(statement).Any(node => node is SemanticExpression.Local { Id: var id } && id == carrier))
                {
                    if (siteClasses is not null
                        && SemanticExpressionWalk.All(statement).OfType<SemanticExpression.Local>().FirstOrDefault(node => node.Id == carrier) is { } site
                        && siteClasses.TryGetValue(site, out var own))
                    {
                        return BoxedClassName(own, defined, assignments);
                    }

                    return klass is null ? null : BoxedClassName(klass, defined, assignments);
                }

                switch (statement)
                {
                    case SemanticStatement.Assign { Target: SemanticExpression.Local local } assign:
                        defined[local.Id] = assign.Value;
                        break;
                    case SemanticStatement.Branch branch:
                        next = branch.TargetBlock;
                        break;
                    case SemanticStatement.ConditionalBranch or SemanticStatement.Return or SemanticStatement.Throw:
                        return null;
                }

                if (next is not null)
                {
                    break;
                }
            }

            if (next is not { } target || !blocks.TryGetValue(target, out var following))
            {
                return null;
            }

            current = following;
            position = 0;
        }

        return null;
    }

    /// <summary>klass 实参顺着路径上的定义解成的类型全名（<c>System.Boolean</c>）；TypeInfo 槽再解一档引用也是同一个类。</summary>
    private static string? BoxedClassName(
        SemanticExpression klass,
        IReadOnlyDictionary<int, SemanticExpression> defined,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        var current = klass;
        for (var depth = 0; depth < 8; depth++)
        {
            switch (current)
            {
                case SemanticExpression.Local local
                    when defined.TryGetValue(local.Id, out var definition)
                        || assignments.TryGetValue(local.Id, out definition):
                    current = definition;
                    continue;
                case SemanticExpression.RuntimeIntrinsic named
                    when FactDbVirtualDispatchResolver.TryParseTypeUsageName(named.Name, out _, out var fullName):
                    return ManagedArrayType.RankOf(fullName) == 0 ? fullName : null;
                case SemanticExpression.RuntimeIntrinsic { Name: "load.unknown", Arguments: [var typeInfo] }:
                    current = typeInfo;
                    continue;
                default:
                    return null;
            }
        }

        return null;
    }

    /// <summary>
    /// 按装箱类把写进槽的原始值写成 C# 里那个类型的值：<c>bool</c> 的 0 / 1 是 false / true，
    /// 整数类按它的宽度与符号（槽里是寄存器宽度、未定型的值时补一次转换）。其余类型原样。
    /// </summary>
    private static SemanticExpression AsBoxedScalar(SemanticExpression value, string? fullName)
    {
        if (fullName is null || !fullName.StartsWith("System.", StringComparison.Ordinal))
        {
            return value;
        }

        var name = fullName["System.".Length..];
        if (name == "Boolean")
        {
            return SemanticConstants.TryInt64(value, out var flag) && flag is 0 or 1
                ? new SemanticExpression.Constant(
                    flag != 0,
                    new TypeConstraint.Integer(1, Signedness.Unsigned, value.Evidence),
                    value.Evidence)
                : value;
        }

        if (ScalarInteger(name, value.Evidence) is not { } integer)
        {
            return value;
        }

        if (value is SemanticExpression.Constant constant && SemanticConstants.TryInt64(constant, out _))
        {
            return constant with { Type = integer };
        }

        var matches = value.Type switch
        {
            TypeConstraint.Integer current => current.Width == integer.Width
                && current.IsCharacter == integer.IsCharacter
                && (current.Signedness == integer.Signedness || current.Signedness == Signedness.Unknown),
            TypeConstraint.ManagedValue { Type: { Namespace: "System" } managed } => managed.Name == name,
            TypeConstraint.Enum => true,
            _ => false
        };
        return matches
            ? value
            : new SemanticExpression.Unary(
                integer.Signedness == Signedness.Unsigned ? "uint_convert" : "int_convert",
                value,
                integer,
                value.Evidence);
    }

    private static SemanticExpression EnforceSingleBoxScalarType(
        SemanticExpression value,
        string fullName,
        int storeWidth)
    {
        if (!fullName.StartsWith("System.", StringComparison.Ordinal))
        {
            return value;
        }

        var name = fullName["System.".Length..];
        if (name == "Boolean")
        {
            return AsBoxedScalar(value, fullName);
        }

        if (ScalarInteger(name, value.Evidence) is not { } integer)
        {
            return value;
        }

        if (value is SemanticExpression.Constant constant && SemanticConstants.TryInt64(constant, out _))
        {
            return constant with { Type = integer };
        }

        var needsConvert = value.Type switch
        {
            TypeConstraint.Integer { Width: 1 } => false,
            TypeConstraint.Integer current => current.Width != integer.Width || current.IsCharacter != integer.IsCharacter,
            TypeConstraint.Unknown => storeWidth > 0 && storeWidth < 8 && storeWidth * 8 == integer.Width,
            _ => false
        };
        return needsConvert
            ? new SemanticExpression.Unary(
                integer.Signedness == Signedness.Unsigned ? "uint_convert" : "int_convert",
                value,
                integer,
                value.Evidence)
            : value;
    }

    private static BoxedStores CollectStores(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IReadOnlyDictionary<int, ImmutableArray<SemanticExpression>> every)
    {
        var byLocal = new Dictionary<SlotKey, SemanticExpression>();
        var counts = new Dictionary<SlotKey, int>();
        var widths = new Dictionary<SlotKey, int>();
        var byOffset = new Dictionary<long, SemanticExpression>();
        var offsetCounts = new Dictionary<long, int>();
        var offsetWidths = new Dictionary<long, int>();
        var mismatched = new Dictionary<int, SemanticExpression>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            // 栈槽被提升成局部后，「给它赋标量」就是写这一格——只对单赋值局部成立。
            // 多次赋值的局部（循环计数器、汇合）在装箱点的值是它自己，不是某一次赋值的右值。
            if (statement is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local assigned,
                    Value: var written
                }
                && assignments.ContainsKey(assigned.Id)
                && IsScalarPayload(written, assignments))
            {
                byLocal[new SlotKey(assigned.Id, 0)] = written;
                continue;
            }

            if (statement is not SemanticStatement.StoreIntrinsic
                {
                    Name: "store.unknown" or "store.compound",
                    Arguments.Length: >= 2
                } store)
            {
                continue;
            }

            var value = store.Arguments[0];
            if (TrySlotKey(StoreAddress(store), out var key))
            {
                byLocal[key] = value;
                counts[key] = counts.GetValueOrDefault(key) + 1;
                if (store.AccessWidth > 0)
                {
                    widths[key] = store.AccessWidth;
                }
            }

            if (TryStoreFrameOffset(store, assignments, out var offset))
            {
                byOffset[offset] = value;
                offsetCounts[offset] = offsetCounts.GetValueOrDefault(offset) + 1;
                if (store.AccessWidth > 0)
                {
                    offsetWidths[offset] = store.AccessWidth;
                }
            }

            if (TryMismatchedSpill(store, assignments, out var owner, out var spilled))
            {
                mismatched[owner] = spilled;
            }
        }

        var stores = new BoxedStores(byLocal, counts, [], every, byOffset, [], mismatched, [])
        {
            NextLocalId = MaxLocalId(method) + 1
        };
        foreach (var (offset, count) in offsetCounts)
        {
            stores.OffsetCounts[offset] = count;
        }

        foreach (var (key, width) in widths)
        {
            stores.StoreWidths[key] = width;
        }

        foreach (var (offset, width) in offsetWidths)
        {
            stores.OffsetWidths[offset] = width;
        }

        foreach (var expression in method.Blocks.SelectMany(block => block.Statements).SelectMany(SemanticExpressionWalk.All))
        {
            var arguments = expression switch
            {
                SemanticExpression.Call call => call.Arguments,
                SemanticExpression.NewObject created => created.Arguments,
                _ => []
            };
            foreach (var argument in arguments)
            {
                if (TrySlotKey(argument, out var escaped) || TrySlotKey(Unwrap(argument, assignments), out escaped))
                {
                    stores.EscapedSlots.Add(escaped);
                }

                if (FramePointerAddressFolding.TryOffsetFromLostFrame(argument, assignments, out var escapedOffset))
                {
                    stores.EscapedOffsets.Add(escapedOffset);
                }
            }
        }

        return stores;
    }

    private static SemanticExpression.Local? SpillLocal(
        SemanticExpression raw,
        SemanticExpression unwrapped)
    {
        if (raw is SemanticExpression.Local rawLocal
            && rawLocal.Type is TypeConstraint.ManagedValue)
        {
            return rawLocal;
        }

        return unwrapped is SemanticExpression.Local local
            && local.Type is TypeConstraint.ManagedValue
            ? local
            : null;
    }

    /// <summary>
    /// 标量写进引用或结构体字段：源码里没有这种赋值。il2cpp 把要装箱的
    /// 值溅在栈上，地址又被收成了旁边那颗值类型，字段类型就对不上。
    /// </summary>
    private static bool TryMismatchedSpill(
        SemanticStatement.StoreIntrinsic store,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        out int owner,
        out SemanticExpression spilled)
    {
        owner = 0;
        spilled = null!;
        if (store.Arguments.Length < 2
            || !IsScalarPayload(store.Arguments[0], assignments)
            || store.Arguments[1] is not SemanticExpression.Field
            {
                Receiver: SemanticExpression.Local local,
                Type: TypeConstraint.ManagedReference or TypeConstraint.ManagedValue
            })
        {
            return false;
        }

        if (store.Arguments.Length >= 3
            && SemanticConstants.TryInt64(store.Arguments[^1], out var displacement)
            && displacement != 0)
        {
            return false;
        }

        owner = local.Id;
        spilled = store.Arguments[0];
        return true;
    }

    private static bool TryStoreFrameOffset(
        SemanticStatement.StoreIntrinsic store,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        out long offset)
    {
        offset = 0;
        SemanticExpression destination;
        var displacement = 0L;
        if (SemanticConstants.TryInt64(store.Arguments[^1], out var constant)
            && store.Arguments.Length >= 3)
        {
            destination = store.Arguments[^2];
            displacement = constant;
        }
        else
        {
            destination = store.Arguments[^1];
        }

        if (!FramePointerAddressFolding.TryOffsetFromLostFrame(destination, assignments, out offset))
        {
            return false;
        }

        offset += displacement;
        return true;
    }

    private static SemanticExpression StoreAddress(SemanticStatement.StoreIntrinsic store)
    {
        if (SemanticConstants.TryInt64(store.Arguments[^1], out var displacement)
            && store.Arguments.Length >= 3)
        {
            return new SemanticExpression.Binary(
                "+",
                store.Arguments[^2],
                store.Arguments[^1],
                store.Arguments[^2].Type,
                store.Evidence);
        }

        return store.Arguments[^1];
    }

    private static bool TrySlotKey(SemanticExpression address, out SlotKey key)
    {
        key = default;
        var current = address;
        var displacement = 0L;
        if (current is SemanticExpression.Binary { Operator: "+" or "add" or "-" or "sub" } binary
            && SemanticConstants.TryInt64(binary.Right, out var right))
        {
            current = binary.Left;
            displacement = binary.Operator is "-" or "sub" ? -right : right;
        }
        else if (current is SemanticExpression.Binary { Operator: "+" or "add" } binaryLeft
            && SemanticConstants.TryInt64(binaryLeft.Left, out var left))
        {
            current = binaryLeft.Right;
            displacement = left;
        }

        if (current is not SemanticExpression.Local local)
        {
            return false;
        }

        key = new SlotKey(local.Id, displacement);
        return true;
    }

    private static int? SlotLocal(SemanticExpression destination) =>
        destination switch
        {
            SemanticExpression.Local local => local.Id,
            SemanticExpression.Binary { Operator: "+" or "add" } binary =>
                (binary.Left as SemanticExpression.Local)?.Id
                ?? (binary.Right as SemanticExpression.Local)?.Id,
            SemanticExpression.RuntimeIntrinsic
            {
                Name: "arm64.add" or "ptr.add" or "arm64.store_writeback",
                Arguments.Length: >= 1
            } add when add.Arguments[0] is SemanticExpression.Local first =>
                first.Id,
            SemanticExpression.RuntimeIntrinsic
            {
                Name: "arm64.add" or "ptr.add",
                Arguments.Length: >= 2
            } add when add.Arguments[1] is SemanticExpression.Local second =>
                second.Id,
            _ => null
        };

    /// <summary>
    /// 装箱一旦改成直接用原值，打到栈槽上的那次 <c>store.unknown</c> 就只剩 ABI 噪声。
    /// 槽上若还有别的读，说明它还承载程序数据，不能删。
    /// </summary>
    private static SemanticMethod StripConsumedStores(
        SemanticMethod method,
        IReadOnlySet<int> consumed,
        BoxedStores stores,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        ref int folded)
    {
        if (consumed.Count == 0
            && stores.ConsumedOffsets.Count == 0
            && stores.MismatchedConsumed.Count == 0)
        {
            return method;
        }

        var (addressed, addressedOffsets) = AddressValueUses(method, assignments);
        var live = LiveSlotLocals(method, consumed, assignments, addressed, addressedOffsets);
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var kept = block.Statements
                .Where(statement => !IsConsumedBoxingStore(statement, consumed, live, stores, assignments, addressed, addressedOffsets))
                .ToImmutableArray();
            if (kept.Length == block.Statements.Length)
            {
                continue;
            }

            folded += block.Statements.Length - kept.Length;
            rewritten[block.Id] = new SemanticBlock(block.Id, kept, block.ExceptionSuccessors);
        }

        return rewritten.Count == 0
            ? method
            : SemanticReachability.KeepReachable(method, rewritten);
    }

    /// <summary>
    /// 地址还在别处用着的格（帧基址局部 + 位移）：出现在某句写自己的地址操作数之外的地方——交给值类型方法当 this、当 ref / out 实参、
    /// 存进别处、参与运算。那样的格上的值还有人经地址读，写不能当装箱的 ABI 噪声删。
    /// <para>
    /// 「装箱载荷已经用掉」是按帧基址局部记的（不分位移），活着的读又只数显式的 <c>load</c>：同一个帧基址上别的格——
    /// <c>(a - b).ToString()</c> 那颗 int 临时量，地址交给 <c>Int32.ToString</c> 当 this——的写以前跟着一起删了，读出来没有定义
    /// （以前被补的 <c>= 0</c> 盖着：juice-fresh-match3 Counter_.Update 的 <c>starsTargetCount.ToString()</c> 成了 <c>0.ToString()</c>）。
    /// </para>
    /// </summary>
    /// <remarks>
    /// 只数真正把地址当值用的地方（在装箱已经换掉之后的方法上算，装箱自己的载荷不在里面）：
    /// 写这一格的那句的地址操作数、经这一格读（load 的地址操作数，由 <see cref="LiveSlotLocals"/> 管）、给局部的赋值目标不算；
    /// 赋给一颗再没人读的局部的（装箱换掉之后留下的 `address = sp + 8`）也不算。
    /// </remarks>
    private static (HashSet<SlotKey> Keys, HashSet<long> Offsets) AddressValueUses(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        var keys = new HashSet<SlotKey>();
        var offsets = new HashSet<long>();
        var read = new HashSet<int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            foreach (var root in Roots(statement))
            {
                read.UnionWith(SemanticExpressionWalk.All(root).OfType<SemanticExpression.Local>().Select(local => local.Id));
            }
        }

        void Visit(SemanticExpression node)
        {
            switch (node)
            {
                case SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound", Arguments.Length: >= 1 } load:
                    if (!TrySlotKey(load.Arguments[0], out _))
                    {
                        Visit(load.Arguments[0]);
                    }

                    foreach (var rest in load.Arguments.Skip(1))
                    {
                        Visit(rest);
                    }

                    return;
                case SemanticExpression.Local or SemanticExpression.Binary when TrySlotKey(node, out var key):
                    keys.Add(key);
                    if (FramePointerAddressFolding.TryOffsetFromLostFrame(node, assignments, out var offset))
                    {
                        offsets.Add(offset);
                    }

                    return;
            }

            foreach (var child in Children(node))
            {
                Visit(child);
            }
        }

        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            switch (statement)
            {
                case SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var target } } when !read.Contains(target):
                    continue;
                case SemanticStatement.StoreIntrinsic store:
                    // 写进去的值（store.compound 是前两颗）里提到格地址的算；地址操作数不算。
                    foreach (var value in store.Arguments.Take(store.KnownAddressStart ?? 1))
                    {
                        Visit(value);
                    }

                    continue;
            }

            foreach (var root in Roots(statement))
            {
                Visit(root);
            }
        }

        return (keys, offsets);
    }

    private static bool IsConsumedBoxingStore(
        SemanticStatement statement,
        IReadOnlySet<int> consumed,
        IReadOnlySet<int> live,
        BoxedStores? stores = null,
        IReadOnlyDictionary<int, SemanticExpression>? assignments = null,
        IReadOnlySet<SlotKey>? addressed = null,
        IReadOnlySet<long>? addressedOffsets = null)
    {
        if (statement is not SemanticStatement.StoreIntrinsic
            {
                Name: "store.unknown" or "store.compound",
                Arguments.Length: >= 2
            } store)
        {
            return false;
        }

        if (SlotLocal(store.Arguments[1]) is { } slot
            && consumed.Contains(slot)
            && !live.Contains(slot)
            && !(addressed is not null && TrySlotKey(StoreAddress(store), out var written) && addressed.Contains(written))
            && !(addressedOffsets is not null
                && assignments is not null
                && FramePointerAddressFolding.TryOffsetFromLostFrame(StoreAddress(store), assignments, out var writtenOffset)
                && addressedOffsets.Contains(writtenOffset)))
        {
            return true;
        }

        if (stores is not null
            && assignments is not null
            && TryMismatchedSpill(store, assignments, out var owner, out _)
            && stores.MismatchedConsumed.Contains(owner))
        {
            return true;
        }

        return stores is not null
            && assignments is not null
            && TryStoreFrameOffset(store, assignments, out var offset)
            && stores.ConsumedOffsets.Contains(offset);
    }

    private static HashSet<int> LiveSlotLocals(
        SemanticMethod method,
        IReadOnlySet<int> consumed,
        IReadOnlyDictionary<int, SemanticExpression>? assignments = null,
        IReadOnlySet<SlotKey>? addressed = null,
        IReadOnlySet<long>? addressedOffsets = null)
    {
        var live = new HashSet<int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (IsConsumedBoxingStore(statement, consumed, live, assignments: assignments, addressed: addressed, addressedOffsets: addressedOffsets))
            {
                continue;
            }

            foreach (var local in LoadedSlots(statement))
            {
                if (consumed.Contains(local))
                {
                    live.Add(local);
                }
            }
        }

        return live;
    }

    private static IEnumerable<int> LoadedSlots(SemanticStatement statement)
    {
        foreach (var expression in Roots(statement))
        {
            foreach (var slot in LoadedSlots(expression))
            {
                yield return slot;
            }
        }
    }

    private static IEnumerable<int> LoadedSlots(SemanticExpression? expression)
    {
        if (expression is null)
        {
            yield break;
        }

        if (expression is SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown" or "load.compound" or "load.compound_part"
            } load
            && load.Arguments.Length >= 1
            && SlotLocal(load.Arguments[0]) is { } slot)
        {
            yield return slot;
        }

        foreach (var child in Children(expression))
        {
            foreach (var nested in LoadedSlots(child))
            {
                yield return nested;
            }
        }
    }

    /// <summary>
    /// 内联 <c>UnBox(obj, expected)</c> 的类型守卫。libil2cpp 2020–6000 都是
    /// <c>if (obj-&gt;klass-&gt;element_class != expected-&gt;element_class) raise</c>
    /// （<c>il2cpp-codegen.h</c>）。位移必须来自画像。拆箱收成 <c>(T)obj</c>
    /// 之后，这次比较在源码里没有对应物。
    /// </summary>
    private static SemanticMethod FoldElementClassGuard(
        SemanticMethod method,
        long? elementClass,
        ref int folded)
    {
        if (elementClass is not { } offset)
        {
            return method;
        }

        var baseAssignments = ElementClassAssignments(method);
        var assignedParameters = method.Blocks
            .SelectMany(block => block.Statements)
            .Select(statement => statement is SemanticStatement.Assign { Target: SemanticExpression.Parameter p } ? p.Index : -1)
            .Where(index => index >= 0)
            .ToHashSet();
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            if (block.Statements.Length == 0
                || block.Statements[^1] is not SemanticStatement.ConditionalBranch branch)
            {
                continue;
            }

            var assignments = BlockElementClassAssignments(baseAssignments, block);
            if (!IsElementClassCompare(branch.Condition, assignments, assignedParameters, offset, out var mismatchWhenTrue)
                || !TryThrowVersusFallthrough(
                    method,
                    branch.TrueBlock,
                    branch.FalseBlock,
                    mismatchWhenTrue,
                    out var success))
            {
                continue;
            }

            var statements = block.Statements.ToBuilder();
            statements[^1] = new SemanticStatement.Branch(success, branch.Evidence);
            rewritten[block.Id] = new SemanticBlock(
                block.Id,
                statements.ToImmutable(),
                block.ExceptionSuccessors);
            folded++;
        }

        return rewritten.Count == 0
            ? method
            : SemanticReachability.KeepReachable(method, rewritten);
    }

    private static Dictionary<int, SemanticExpression> ElementClassAssignments(SemanticMethod method)
    {
        var result = SingleAssignments(method);
        var excluded = SemanticDefinitions.ByRefArguments(method);
        excluded.UnionWith(SemanticDefinitions.PartiallyWritten(method));
        var agreed = new Dictionary<int, SemanticExpression?>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is not SemanticStatement.Assign { Target: SemanticExpression.Local local, Value: var value })
            {
                continue;
            }

            if (result.ContainsKey(local.Id) || excluded.Contains(local.Id))
            {
                continue;
            }

            if (!agreed.TryGetValue(local.Id, out var previous))
            {
                agreed[local.Id] = IsPureGuardValue(value, local.Id) ? value : null;
            }
            else if (previous is not null && (!IsPureGuardValue(value, local.Id) || !SemanticDefinitions.StructurallyEqual(previous, value)))
            {
                agreed[local.Id] = null;
            }
        }

        foreach (var (id, value) in agreed)
        {
            if (value is not null)
            {
                result[id] = value;
            }
        }

        return result;
    }

    private static bool IsPureGuardValue(SemanticExpression expression, int selfLocalId) =>
        SemanticExpressionWalk.All(expression).All(node => node switch
        {
            SemanticExpression.Local local => local.Id != selfLocalId,
            SemanticExpression.Call or SemanticExpression.NewObject or SemanticExpression.NewArray
                or SemanticExpression.Await or SemanticExpression.Lambda or SemanticExpression.Unknown => false,
            SemanticExpression.RuntimeIntrinsic intrinsic =>
                intrinsic.Name.StartsWith("load.", StringComparison.Ordinal)
                || intrinsic.Name.StartsWith("metadata.", StringComparison.Ordinal)
                || intrinsic.Name.StartsWith("typeof:", StringComparison.Ordinal)
                || intrinsic.Operation == RuntimeOperation.Unbox,
            _ => true
        });

    private static IReadOnlyDictionary<int, SemanticExpression> BlockElementClassAssignments(
        Dictionary<int, SemanticExpression> baseAssignments,
        SemanticBlock block)
    {
        if (block.Statements.Length <= 1)
        {
            return baseAssignments;
        }

        Dictionary<int, SemanticExpression>? intra = null;
        HashSet<int>? clobbered = null;
        for (var i = 0; i < block.Statements.Length - 1; i++)
        {
            if (block.Statements[i] is not SemanticStatement.Assign { Target: SemanticExpression.Local local, Value: var raw })
            {
                continue;
            }

            var substituted = intra is { Count: > 0 }
                ? SemanticExpressionRewrite.Expression(raw, node =>
                    node is SemanticExpression.Local l && intra.TryGetValue(l.Id, out var prev) ? prev : node)
                : raw;
            if (IsPureGuardValue(substituted, local.Id))
            {
                intra ??= [];
                intra[local.Id] = substituted;
                clobbered?.Remove(local.Id);
            }
            else
            {
                intra?.Remove(local.Id);
                clobbered ??= [];
                clobbered.Add(local.Id);
            }
        }

        if (intra is null && clobbered is null)
        {
            return baseAssignments;
        }

        var merged = new Dictionary<int, SemanticExpression>(baseAssignments);
        if (clobbered is not null)
        {
            foreach (var id in clobbered)
            {
                merged.Remove(id);
            }
        }

        if (intra is not null)
        {
            foreach (var (id, val) in intra)
            {
                merged[id] = val;
            }
        }

        return merged;
    }

    private static bool TryThrowVersusFallthrough(
        SemanticMethod method,
        int trueBlock,
        int falseBlock,
        bool? mismatchWhenTrue,
        out int success)
    {
        success = 0;
        var trueThrows = IsThrowBlock(method, trueBlock);
        var falseThrows = IsThrowBlock(method, falseBlock);
        if (trueThrows != falseThrows)
        {
            success = trueThrows ? falseBlock : trueBlock;
            return true;
        }

        // 异常展开的 finally 块里，拆箱守卫的两条出口都是抛出块：
        // 失配臂是 `throw new InvalidCastException()`（或 raise helper），成功臂是重抛原捕获异常 `throw ex`。
        // 借助比较运算符极性精确消去失配的 InvalidCastException 臂，保留重抛臂。
        if (trueThrows && falseThrows && mismatchWhenTrue is { } mismatchTrue)
        {
            var mismatchBlock = mismatchTrue ? trueBlock : falseBlock;
            var successBlock = mismatchTrue ? falseBlock : trueBlock;
            if (IsInvalidCastThrowBlock(method, mismatchBlock)
                && !IsInvalidCastThrowBlock(method, successBlock))
            {
                success = successBlock;
                return true;
            }
        }

        return false;
    }

    private static SemanticBlock? FollowTrivialGoto(SemanticMethod method, int blockId)
    {
        var currentId = blockId;
        var seen = new HashSet<int>();
        for (var depth = 0; depth < 4; depth++)
        {
            if (!seen.Add(currentId))
            {
                return null;
            }

            var block = method.Blocks.FirstOrDefault(item => item.Id == currentId);
            if (block is null)
            {
                return null;
            }

            if (block.Statements.Length == 1 && block.Statements[0] is SemanticStatement.Branch next)
            {
                currentId = next.TargetBlock;
                continue;
            }

            return block;
        }

        return null;
    }

    private static bool IsInvalidCastThrowBlock(SemanticMethod method, int blockId)
    {
        var block = FollowTrivialGoto(method, blockId);
        if (block is null)
        {
            return false;
        }

        foreach (var statement in block.Statements)
        {
            if (statement is SemanticStatement.Throw
                {
                    Value: SemanticExpression.NewObject { ObjectType.Name: "InvalidCastException" }
                })
            {
                return true;
            }

            if (statement is SemanticStatement.Expression
                {
                    Value: SemanticExpression.RuntimeIntrinsic
                    {
                        Name: var name
                    }
                }
                && (name.Contains("raise", StringComparison.OrdinalIgnoreCase)
                    || name.Contains("InvalidCast", StringComparison.Ordinal)))
            {
                return true;
            }
        }

        return false;
    }

    private static bool IsThrowBlock(SemanticMethod method, int blockId)
    {
        var block = FollowTrivialGoto(method, blockId);
        if (block is null)
        {
            return false;
        }

        foreach (var statement in block.Statements)
        {
            if (statement is SemanticStatement.Throw)
            {
                return true;
            }

            if (statement is SemanticStatement.Expression
                {
                    Value: SemanticExpression.RuntimeIntrinsic
                    {
                        Name: var name
                    }
                }
                && (name.Contains("raise", StringComparison.OrdinalIgnoreCase)
                    || name.Contains("InvalidCast", StringComparison.Ordinal)))
            {
                return true;
            }
        }

        return false;
    }

    private static bool IsElementClassCompare(
        SemanticExpression condition,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IReadOnlySet<int> assignedParameters,
        long offset,
        out bool? mismatchWhenTrue)
    {
        mismatchWhenTrue = null;
        var negated = false;
        var current = Unwrap(condition, assignments);
        while (current is SemanticExpression.Unary { Operator: "!" } unary)
        {
            negated = !negated;
            current = Unwrap(unary.Operand, assignments);
        }

        if (current is not SemanticExpression.Binary
            {
                Operator: "!=" or "==" or "cmp" or "cmpne" or "cmpeq"
            } binary)
        {
            return false;
        }

        if (!TryElementClassBasis(binary.Left, assignments, offset, out var left)
            || !TryElementClassBasis(binary.Right, assignments, offset, out var right))
        {
            return false;
        }

        var leftType = IsTypeMetadataLoad(left, assignments) || IsResolvedValueType(left, assignments);
        var rightType = IsTypeMetadataLoad(right, assignments) || IsResolvedValueType(right, assignments);
        // obj->klass 已被前置 `obj is T` 折成同一类型令牌 K 时，退化为恒假自比较 `K->element_class != K->element_class`；
        // 或是同一对象（含 `(T)obj` 与 `obj`）的对称自比较 `obj->klass->element_class != obj->klass->element_class`。
        if (!(leftType != rightType
              || (leftType && rightType && SemanticDefinitions.StructurallyEqual(left, right))
              || (!leftType && !rightType && SameUnchangedElementBasis(left, right, assignments, assignedParameters))))
        {
            return false;
        }

        mismatchWhenTrue = binary.Operator switch
        {
            "!=" or "cmpne" => !negated,
            "==" or "cmpeq" => negated,
            _ => null
        };
        return true;
    }
    }
}
