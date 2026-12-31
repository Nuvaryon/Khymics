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
    internal static (SemanticMethod Method, int Folded) Apply(
        SemanticMethod method,
        IStaticFieldLookup? layout,
        JumpTableRegistry? jumpTables = null)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (layout is null)
        {
            return (method, 0);
        }

        var pointerSize = SemanticLayoutHelper.ResolvePointerSize(method, layout as IInstanceFieldLookup);
        var coreLib = SemanticLayoutHelper.CoreLibAssembly(method, layout as IInstanceFieldLookup);
        var abi = TargetAbiDescriptor.For(method.Abi);
        var castClass = layout.CastClassDisplacement;

        // would_box_to_non_null(klass, buffer) 和 value_box 的实参顺序一样，
        // 但结果是 bool（tbz w0, #0），不是装出来的对象。先收成空检查，
        // 否则下面会把槽地址当成装箱载荷。
        var folded = 0;
        method = AttachInlineUnboxClass(method, layout.ClassElementClassDisplacement, layout as IInstanceFieldLookup, ref folded);
        var beforeEarlyGuard = folded;
        method = FoldElementClassGuard(method, layout.ClassElementClassDisplacement, ref folded);
        if (folded > beforeEarlyGuard)
        {
            method = DeadLocalElimination.DropUnusedPureLoads(method);
            method = DropUnreadObjectUnbox(method, [], ref folded);
            method = DeadLocalElimination.DropUnusedPureLoads(method);
        }

        method = BoxingFacts.FoldWouldBoxProbes(method, coreLib, ref folded);
        method = ForwardSharedSlotPayloads(method, ref folded);
        method = FoldUnboxNullable(method, SingleAssignments(method), layout, coreLib, ref folded);
        var assignments = SingleAssignments(method);
        var stores = CollectStores(method, assignments, EveryAssignment(method));
        var consumed = new HashSet<int>();
        var valueTypes = EstablishedScalarTypes(method, assignments, layout, jumpTables);
        var addressed = PayloadAddressConsumers(method, assignments);
        var addressLocals = CollectAddressLocals(method, abi);
        var headerReadLocals = CollectHeaderReadLocals(method);
        var projections = SharedUnboxProjections(method, assignments, layout, pointerSize, stores);
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var facts = valueTypes.TryGetValue(block.Id, out var known)
                ? known
                : EmptyFacts;
            var statements = block.Statements.ToBuilder();
            var changed = false;
            for (var index = 0; index < statements.Count; index++)
            {
                if (projections is not null && projections.TryGetValue(statements[index], out var projection))
                {
                    statements[index] = projection;
                    changed = true;
                    folded++;
                    continue;
                }

                // 拆箱结果当地址交给指针形参：它是载荷的地址，不是那颗对象（见 PayloadAddressConsumers）。类说不出的原样留着——
                // 留成看得见的残留，不收成 `obj`。
                if (statements[index] is SemanticStatement.Assign { Target: SemanticExpression.Local carrier, Value: var payload } carried
                    && addressed.Contains(carrier.Id))
                {
                    if (PayloadAddress(payload, assignments, layout as IInstanceFieldLookup, method.Method.DeclaringType, coreLib) is { } address)
                    {
                        statements[index] = carried with { Value = address };
                        changed = true;
                        folded++;
                    }

                    continue;
                }

                // 块以这次调用已证不返回收尾：它是 RaiseInvalidCastException(obj, klass) 一类的抛出 helper。实参形状和
                // UnBox(obj, klass) 一样，但 UnBox 会返回——调用本身不当拆箱收掉（收成 `obj` 之后 Castclass 的失败边就认不出了），
                // 只折它的实参。
                var next = index + 1 < statements.Count
                    && statements[index + 1] is SemanticStatement.Throw thrown
                    && SyntheticNoreturn.IsTerminator(thrown)
                    && statements[index] is SemanticStatement.Expression { Value: SemanticExpression.RuntimeIntrinsic raise } raised
                        ? raised with
                        {
                            Value = raise with
                            {
                                Arguments = Rewrite(raise.Arguments, method, assignments, stores, consumed, castClass, layout, facts, addressLocals, coreLib, pointerSize, abi, ref folded)
                            }
                        }
                        : Rewrite(
                            statements[index],
                            method,
                            assignments,
                            stores,
                            consumed,
                            castClass,
                            layout,
                            facts,
                            addressLocals,
                            headerReadLocals,
                            coreLib,
                            pointerSize,
                            abi,
                            ref folded);
                if (ReferenceEquals(next, statements[index]))
                {
                    continue;
                }

                statements[index] = next;
                changed = true;
            }

            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(
                    block.Id,
                    statements.ToImmutable(),
                    block.ExceptionSuccessors);
            }
        }

        var boxed = folded == 0
            ? method
            : SemanticReachability.KeepReachable(method, rewritten);
        boxed = DropUnreadObjectUnbox(boxed, stores.FoldedUnboxLocals, ref folded);
        boxed = MaterializeCarriers(boxed, stores, assignments, ref folded);
        var stripped = StripConsumedStores(boxed, consumed, stores, assignments, ref folded);
        var beforeLateGuard = folded;
        var guarded = FoldElementClassGuard(
            stripped,
            layout.ClassElementClassDisplacement,
            ref folded);
        var cleaned = DeadLocalElimination.DropUnusedPureLoads(guarded);
        if (folded > beforeLateGuard)
        {
            cleaned = DropUnreadObjectUnbox(cleaned, stores.FoldedUnboxLocals, ref folded);
            cleaned = DeadLocalElimination.DropUnusedPureLoads(cleaned);
        }

        return folded == 0 && ReferenceEquals(cleaned, method)
            ? (method, 0)
            : (cleaned, folded);
    }

    private static readonly bool TraceBox = Environment.GetEnvironmentVariable("IL2CPP_TRACE_BOX") == "1";

    private static TypeKey BoxedObjectFor(string coreLib) => new(coreLib, "System", "Object");

    // 装箱后必须保住整个聚合值。否则内联到引用实参时，多个寄存器的值可能被投影到第一个字或第一条浮点 lane。
    private static bool NeedsAggregateBox(object layout, TypeConstraint.ManagedValue value, TypeKey context)
    {
        var shape = (layout as IAbiLayoutClassifier)?.TryClassifyValueTypeReturn(value);
        if (shape is null && layout is IInstanceFieldLookup fields
            && fields.UnboxedInstanceSize(value.Type, context) is { } bytes)
        {
            shape = ValueTypeAbiLayout.FromUnboxedSize(bytes);
        }

        return ValueTypeAbiLayout.IsTwoRegisterAggregate(shape)
            || ValueTypeAbiLayout.IsIndirectStructureReturn(shape)
            || shape is { IsHomogeneousFloatingAggregate: true, HomogeneousElementCount: > 1 };
    }

    private static TypeKey UnsafeHelpersFor(string coreLib) => new(coreLib, "System.Runtime.CompilerServices", "Unsafe");

    private static readonly IReadOnlyDictionary<string, TypeKey> EmptyFacts =
        new Dictionary<string, TypeKey>();

    private static SemanticStatement Rewrite(
        SemanticStatement statement,
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        BoxedStores stores,
        HashSet<int> consumed,
        long? castClass,
        IStaticFieldLookup layout,
        IReadOnlyDictionary<string, TypeKey> facts,
        IReadOnlySet<int> addressLocals,
        IReadOnlySet<int> headerReadLocals,
        string coreLib,
        int pointerSize,
        TargetAbiDescriptor abi,
        ref int folded) =>
        statement switch
        {
            SemanticStatement.Assign assign => assign with
            {
                Value = MarkedBox(
                    assign,
                    Rewrite(
                        assign.Value,
                        method,
                        assignments,
                        stores,
                        consumed,
                        castClass,
                        layout,
                        facts,
                        addressLocals,
                        coreLib,
                        pointerSize,
                        abi,
                        ref folded,
                        keepBoxedHeader: assign.Target is SemanticExpression.Local targetLocal && headerReadLocals.Contains(targetLocal.Id),
                        expectedScalar: assign.Target.Type is TypeConstraint.Integer or TypeConstraint.Float ? assign.Target.Type : null),
                    method,
                    assignments,
                    coreLib)
            },
            SemanticStatement.Expression { Value: SemanticExpression.RuntimeIntrinsic { Operation: null } voidCall } expression
                when voidCall.Arguments.Length > 2 || TryRuntimeUnbox(voidCall, assignments, castClass) is null => expression with
            {
                // 顶层空返回语句（结果从未被赋给局部）：il2cpp_value_box 是纯产出值的调用，
                // 带多实参或输出缓冲的顶层 call.unknown（如 runtime_constrained_call、RaiseInvalidCastException）
                // 只改写实参，绝不把调用本身折成装箱；但 2 参且能通过 TryRuntimeUnbox 的拆箱检查仍照常收。
                Value = voidCall with
                {
                    Arguments = Rewrite(voidCall.Arguments, method, assignments, stores, consumed, castClass, layout, facts, addressLocals, coreLib, pointerSize, abi, ref folded)
                }
            },
            SemanticStatement.Expression expression => expression with
            {
                Value = Rewrite(
                    expression.Value, method, assignments, stores, consumed, castClass, layout, facts, addressLocals, coreLib, pointerSize, abi, ref folded)
            },
            SemanticStatement.Return { Value: { } value } returned => returned with
            {
                Value = Rewrite(
                    value, method, assignments, stores, consumed, castClass, layout, facts, addressLocals, coreLib, pointerSize, abi, ref folded,
                    expectedScalar: method.ReturnType is TypeConstraint.Integer or TypeConstraint.Float ? method.ReturnType : null)
            },
            SemanticStatement.ConditionalBranch branch => branch with
            {
                Condition = Rewrite(branch.Condition, method, assignments, stores, consumed, castClass, layout, facts, addressLocals, coreLib, pointerSize, abi, ref folded)
            },
            SemanticStatement.Throw thrown => thrown with
            {
                Value = Rewrite(thrown.Value, method, assignments, stores, consumed, castClass, layout, facts, addressLocals, coreLib, pointerSize, abi, ref folded)
            },
            SemanticStatement.StoreIntrinsic store => store with
            {
                Arguments = Rewrite(store.Arguments, method, assignments, stores, consumed, castClass, layout, facts, addressLocals, coreLib, pointerSize, abi, ref folded)
            },
            _ => statement
        };

    /// <summary>
    /// 几路汇合的局部（<c>c ? a.GameName : (object)GetInstanceID()</c> 经 φ 传给 <c>object</c> 形参）收到一次装箱的标量：标明是装箱，局部的定型才知道它只能是 object，
    /// 不然局部按另一路定成 string，写成 <c>string s = GetInstanceID()</c>。
    /// </summary>
    private static SemanticExpression MarkedBox(
        SemanticStatement.Assign assign,
        SemanticExpression value,
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        string coreLib) =>
        assign is { Target: SemanticExpression.Local carrier, Value: SemanticExpression.RuntimeIntrinsic { Operation: RuntimeOperation.Box } }
        && value is not SemanticExpression.RuntimeIntrinsic { Operation: RuntimeOperation.Box }
        && value is not SemanticExpression.Unary { Operator: "box" }
        && value.Type is not (TypeConstraint.ManagedReference or TypeConstraint.Unknown)
        && (!assignments.ContainsKey(carrier.Id)
            || CopiedIntoMerged(carrier.Id, method, assignments)
            || StoredIntoMemory(carrier.Id, method))
            ? new SemanticExpression.Unary("box", value, new TypeConstraint.ManagedReference(BoxedObjectFor(coreLib), value.Evidence), value.Evidence)
            : value;

    private static bool CopiedIntoMerged(int local, SemanticMethod method, IReadOnlyDictionary<int, SemanticExpression> assignments) =>
        method.Blocks.SelectMany(block => block.Statements).Any(statement =>
            statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: SemanticExpression.Local { Id: var source } }
            && source == local
            && !assignments.ContainsKey(target.Id));

    private static bool StoredIntoMemory(int local, SemanticMethod method) =>
        method.Blocks.SelectMany(block => block.Statements).Any(statement =>
            statement is SemanticStatement.StoreIntrinsic { Arguments.Length: >= 2 } store
            && store.Arguments[0] is SemanticExpression.Local { Id: var source }
            && source == local);

    private static SemanticExpression Rewrite(
        SemanticExpression expression,
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        BoxedStores stores,
        HashSet<int> consumed,
        long? castClass,
        IStaticFieldLookup layout,
        IReadOnlyDictionary<string, TypeKey> facts,
        IReadOnlySet<int> addressLocals,
        string coreLib,
        int pointerSize,
        TargetAbiDescriptor abi,
        ref int folded,
        bool keepBoxedHeader = false,
        TypeConstraint? expectedScalar = null)
    {
        if (TryBox(expression, method, assignments, stores, consumed, castClass, layout, addressLocals, coreLib, pointerSize, abi, out var storeWidth) is { } found)
        {
            var boxed = AsBoxedEnum(
                TypedAsBoxed(BooleanBits(FloatingBits(found, expression, assignments, layout, coreLib), expression, assignments), expression, assignments, layout, coreLib),
                expression,
                method,
                assignments,
                layout);
            // 单写路径同样遵守 ECMA-335 装箱类型与 ARM64 窄写宽度不变式：
            // 1. 源值是宽度或 char 性不匹配的已知整数（如 long 装成 System.Int32、int 装成 System.Byte/Char）；
            // 2. 源值当前未定型，但写入装箱槽的 ARM64 指令本身是窄写（str w / strh / strb，AccessWidth < 8 且恰好等于装箱基元字节宽，
            //    说明寄存器可能装着更宽的 long 如 EnterArray(out long length) + str w8, [sp]）。
            // 若最终类型恰好与装箱基元一致，发射层会省去冗余强转；若确为更宽类型，则保留 (int)length。
            if (expression is SemanticExpression.RuntimeIntrinsic { Arguments.Length: >= 1 } boxCall
                && (found is not SemanticExpression.Local carrierLocal
                    || (!stores.SiteClasses.ContainsKey(carrierLocal)
                        && !stores.Carriers.Values.Any(carrier => carrier.Id == carrierLocal.Id)
                        && !stores.OffsetCarriers.Values.Any(carrier => carrier.Id == carrierLocal.Id)))
                && BoxedScalarFullName(boxCall.Arguments[0], assignments, layout, coreLib) is { } boxedScalarName)
            {
                boxed = EnforceSingleBoxScalarType(boxed, boxedScalarName, storeWidth);
            }
            folded++;
            if (TraceBox)
            {
                Console.Error.WriteLine($"[box] {method.Method.Name} {SemanticDump.Expression(expression)} → {SemanticDump.Expression(boxed)} : {boxed.Type.GetType().Name}");
            }

            // 装出来的 0 是一个对象，不是空指针：不标明的话，引用位上的整数 0 会按空指针写成 null。
            // 浮点的 0（装箱类是 Single / Double，FloatingBits 已按位转成 0f / 0.0）同理要标明，但得标成装箱：包一层转换会被定型成整数，
            // 写成 `(int)0f`，装进去的成了 int（Newtonsoft ReflectionUtils.GetDefaultValue 的 `return 0f;`）。
            var boxedObject = BoxedObjectFor(coreLib);
            return boxed is SemanticExpression.Constant { Type: TypeConstraint.Float } floatZero
                && SemanticConstants.TryInt64(floatZero, out var floatBits) && floatBits == 0
                ? new SemanticExpression.Unary(
                    "box",
                    floatZero,
                    new TypeConstraint.ManagedReference(boxedObject, expression.Evidence),
                    expression.Evidence)
                : boxed is SemanticExpression.Constant zero && SemanticConstants.TryInt64(zero, out var number) && number == 0
                ? new SemanticExpression.Unary(
                    "cast",
                    zero,
                    new TypeConstraint.ManagedReference(boxedObject, expression.Evidence),
                    expression.Evidence)
                : boxed.Type is TypeConstraint.ManagedValue valueType
                  && (keepBoxedHeader
                      || NeedsAggregateBox(layout, valueType, method.Method.DeclaringType))
                    // 保留装箱身份，避免把聚合值误解为偏移 0 的首字段（FirstRegisterWordFolding）。
                    // 后续还会按偏移 0 读 obj->klass（如共享泛型 List<T>.Enumerator 装箱后调 IDisposable.Dispose）时
                    // 也必须保留装箱包装，防止 UnknownLoadFolding 将 load(boxed, 0) 误折成值类型 0 号字段（如 _list）。
                    ? new SemanticExpression.Unary(
                        "box",
                        boxed,
                        new TypeConstraint.ManagedReference(boxedObject, expression.Evidence),
                        expression.Evidence)
                    : boxed;
        }

        if (!IsFieldDataPointerCall(expression, assignments, layout)
            && TryRuntimeUnbox(expression, assignments, castClass) is { } unboxed)
        {
            folded++;
            return unboxed;
        }

        if (TryUnboxAlreadyBoxedValue(expression, assignments, stores.Every) is { } unboxedValue)
        {
            folded++;
            return unboxedValue;
        }

        if (TryLoadOfUnbox(expression, assignments, castClass, facts, layout, pointerSize, expectedScalar) is { } loaded)
        {
            if (expression is SemanticExpression.RuntimeIntrinsic { Arguments: [var ptr, ..] })
            {
                RecordUnboxLocal(ptr, assignments, stores.FoldedUnboxLocals);
            }

            folded++;
            return loaded;
        }

        return expression switch
        {
            SemanticExpression.Call call => call with
            {
                Receiver = call.Receiver is { } receiver
                    ? Rewrite(receiver, method, assignments, stores, consumed, castClass, layout, facts, addressLocals, coreLib, pointerSize, abi, ref folded)
                    : null,
                Arguments = RewriteCallArguments(
                    call.Arguments, call.ParameterTypes, method, assignments, stores, consumed, castClass, layout, facts, addressLocals, coreLib, pointerSize, abi, ref folded)
            },
            SemanticExpression.RuntimeIntrinsic intrinsic => intrinsic with
            {
                Arguments = Rewrite(
                    intrinsic.Arguments, method, assignments, stores, consumed, castClass, layout, facts, addressLocals, coreLib, pointerSize, abi, ref folded)
            },
            SemanticExpression.NewObject created => created with
            {
                Arguments = RewriteCallArguments(
                    created.Arguments, created.ParameterTypes, method, assignments, stores, consumed, castClass, layout, facts, addressLocals, coreLib, pointerSize, abi, ref folded)
            },
            SemanticExpression.Binary binary => binary with
            {
                Left = Rewrite(
                    binary.Left, method, assignments, stores, consumed, castClass, layout, facts, addressLocals, coreLib, pointerSize, abi, ref folded),
                Right = Rewrite(
                    binary.Right, method, assignments, stores, consumed, castClass, layout, facts, addressLocals, coreLib, pointerSize, abi, ref folded)
            },
            SemanticExpression.Unary unary => unary with
            {
                Operand = Rewrite(
                    unary.Operand, method, assignments, stores, consumed, castClass, layout, facts, addressLocals, coreLib, pointerSize, abi, ref folded,
                    expectedScalar: unary.Operator is "cast" or "int_convert" or "uint_convert" or "float_convert" && unary.Type is TypeConstraint.Integer or TypeConstraint.Float ? unary.Type : null)
            },
            _ => expression
        };
    }

    private static ImmutableArray<SemanticExpression> RewriteCallArguments(
        ImmutableArray<SemanticExpression> expressions,
        ImmutableArray<TypeConstraint> parameterTypes,
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        BoxedStores stores,
        HashSet<int> consumed,
        long? castClass,
        IStaticFieldLookup layout,
        IReadOnlyDictionary<string, TypeKey> facts,
        IReadOnlySet<int> addressLocals,
        string coreLib,
        int pointerSize,
        TargetAbiDescriptor abi,
        ref int folded)
    {
        if (expressions.IsDefaultOrEmpty)
        {
            return expressions;
        }

        var builder = expressions.ToBuilder();
        var changed = false;
        for (var index = 0; index < builder.Count; index++)
        {
            var expected = !parameterTypes.IsDefaultOrEmpty
                && index < parameterTypes.Length
                && parameterTypes[index] is TypeConstraint.Integer or TypeConstraint.Float
                    ? parameterTypes[index]
                    : null;
            var next = Rewrite(
                builder[index], method, assignments, stores, consumed, castClass, layout, facts, addressLocals, coreLib, pointerSize, abi, ref folded,
                expectedScalar: expected);
            if (!ReferenceEquals(next, builder[index]))
            {
                builder[index] = next;
                changed = true;
            }
        }

        return changed ? builder.ToImmutable() : expressions;
    }

    private static ImmutableArray<SemanticExpression> Rewrite(
        ImmutableArray<SemanticExpression> expressions,
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        BoxedStores stores,
        HashSet<int> consumed,
        long? castClass,
        IStaticFieldLookup layout,
        IReadOnlyDictionary<string, TypeKey> facts,
        IReadOnlySet<int> addressLocals,
        string coreLib,
        int pointerSize,
        TargetAbiDescriptor abi,
        ref int folded)
    {
        if (expressions.IsDefaultOrEmpty)
        {
            return expressions;
        }

        var builder = expressions.ToBuilder();
        for (var index = 0; index < builder.Count; index++)
        {
            builder[index] = Rewrite(
                builder[index], method, assignments, stores, consumed, castClass, layout, facts, addressLocals, coreLib, pointerSize, abi, ref folded);
        }

        return builder.ToImmutable();
    }

    /// <summary>
    /// <c>il2cpp_codegen_would_box_to_non_null(klass, objBuffer)</c>（2021.2–6000 函数体没变）：
    /// 值类型恒为真，可空值类型看 <c>HasValue</c>，引用类型看缓冲里的指针。
    /// 共享泛型把 <c>t is not null</c> 编成这次调用，再用 <c>tbz w0, #0</c> 测返回值。
    /// 实参顺序和 <c>il2cpp_value_box</c> 一样，不能按装箱收成槽地址。
    /// </summary>
        private static bool IsZero(SemanticExpression expression) =>
            SemanticConstants.TryInt64(expression, out var value) && value == 0;

    private static SemanticExpression? TryBox(
        SemanticExpression expression,
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        BoxedStores stores,
        HashSet<int> consumed,
        long? castClass,
        IStaticFieldLookup layout,
        IReadOnlySet<int> addressLocals,
        string coreLib,
        int pointerSize,
        TargetAbiDescriptor abi,
        out int storeWidth)
    {
        storeWidth = 0;
        // helper 已经按体认成了别的操作（数组分配、对象分配……）就不是装箱：SZArrayNew(klass, 35) 与 Box(klass, &amp;v) 同形，
        // klass 读不出来时（运行时数据段保护加密的数组类 TypeInfo 槽）下面「载荷是标量」那条会把长度当成装进去的值，
        // `nameEN = new string[35] { … }` 成了 `nameEN = 35`。
        if (expression is not SemanticExpression.RuntimeIntrinsic call
            || !IsBoxLikeName(call.Name)
            || !BoxingFacts.HasTwoOperands(call))
        {
            return null;
        }

        var typeArgument = Unwrap(call.Arguments[0], assignments);
        if (typeArgument is SemanticExpression.RuntimeIntrinsic literal
            && (literal.Kind == SemanticIntrinsicKind.MetadataType || literal.Name.StartsWith("typeof:", StringComparison.Ordinal))
            && BoxingFacts.HasPureSlotOperands(literal, expectedBytes: 8)
            && BoxingFacts.TypeOf(literal) is null) return null;
        var viaCastClass = IsCastClass(typeArgument, assignments, castClass);
        var viaTypeInfo = IsTypeMetadataLoad(typeArgument, assignments, stores.Every);
        var viaResolvedType = IsResolvedValueType(typeArgument, assignments);
        if (!viaCastClass && !viaTypeInfo && !viaResolvedType)
        {
            return null;
        }

        var rawPayload = call.Arguments[1];
        // A native word returned by an opaque call may point to the value.
        // Width alone cannot justify replacing Box(klass, p) with p.
        if (Unwrap(rawPayload, assignments) is SemanticExpression.RuntimeIntrinsic opaque
            && opaque.Type is TypeConstraint.Integer { Width: var width } && width >= pointerSize * 8
            && EvaluationEffects.IsObservable(opaque)) return null;
        // Box(klass, &t)：帧槽恢复把 &t 写成了值类型局部 t 本身。t 与 klass 是同一个值类型时，装进去的就是 t 此刻的值，
        // C# 里把它传给 object 形参即可（隐式装箱）。用局部本身，不代入定义：t 定义之后可能被逐字段改写过
        // （DOTweenAnimation 的 `t = v; t.z = …; Box(Vector3, &t)`）。实参表尾巴上 caller-saved 寄存器的残留一并丢掉。
        if ((viaTypeInfo || viaResolvedType)
            && call.Operation is null or RuntimeOperation.Box
            && IsValueOfBoxedType(typeArgument, rawPayload, assignments, layout as IInstanceFieldLookup))
        {
            return rawPayload;
        }

        // 结构体首字段（偏移 0）的地址即结构体自身地址：结构体实例方法 `ToJson()` 中 `Box(typeof(S), &this)`
        // 经访问路径折叠被写成 `Box(typeof(S), this.FirstField)` 时，装进去的是宿主值类型 `this`。
        if ((viaTypeInfo || viaResolvedType)
            && call.Operation is null or RuntimeOperation.Box
            && LeadingFieldOwnerOfBoxedType(typeArgument, rawPayload, assignments, method, layout as IInstanceFieldLookup) is { } boxedOwner)
        {
            return boxedOwner;
        }

        // 小值类型（如 Nullable<bool>）经 φ 汇合进标量寄存器局部：各分支分别写入目标值类型与 0（default），
        // 局部自身尚带寄存器整数型，装进去的就是这颗值类型局部。
        if ((viaTypeInfo || viaResolvedType)
            && call.Operation is null or RuntimeOperation.Box
            && rawPayload is SemanticExpression.Local joinedValueLocal
            && stores.Every.TryGetValue(joinedValueLocal.Id, out var joinedDefs)
            && joinedDefs.Length > 0
            && joinedDefs.Any(def => IsValueOfBoxedType(typeArgument, def, assignments, layout as IInstanceFieldLookup))
            && joinedDefs.All(def => IsValueOfBoxedType(typeArgument, def, assignments, layout as IInstanceFieldLookup)
                || IsZero(Unwrap(def, assignments))))
        {
            return BoxedClassType(typeArgument, assignments, layout as IInstanceFieldLookup, call.Evidence) is { } boxedType
                ? joinedValueLocal with { Type = boxedType }
                : joinedValueLocal;
        }

        if ((viaTypeInfo || viaResolvedType) && layout is IInstanceFieldLookup instance
            && LiteralClass(typeArgument, assignments) is { } target)
        {
            var projected = ProjectValue(target, rawPayload, assignments, instance,
                method.Method.DeclaringType, addressLocals, out var blocked);
            if (projected is not null || blocked) return projected;
        }

        // 经帧槽转发/标量提升还原的基元装箱（`call.unknown(typeof(Int32), num3)` / `call.unknown(typeof(UInt64), len)`）：
        // `IsPrimitiveOfBoxedType` / `TryCoerceWideScalarPrimitive` 严格限定为已知基元类型（非数组类，绝不与 SZArrayNew 混淆）。
        if ((viaTypeInfo || viaResolvedType)
            && (call.Operation == RuntimeOperation.Box || (call.Operation is null && call.Arguments.Length == 2))
            && !addressLocals.Contains(rawPayload is SemanticExpression.Local rawPrimLocal ? rawPrimLocal.Id : -1))
        {
            if (IsPrimitiveOfBoxedType(typeArgument, rawPayload, assignments, addressLocals, stores.Every, abi))
            {
                return rawPayload;
            }

            if (TryCoerceWideScalarPrimitive(typeArgument, rawPayload, assignments, addressLocals, stores.Every, abi, deferBooleanTruth: true) is { } coercedPrim)
            {
                return coercedPrim;
            }
        }

        // 数据指针是一颗对象（C# 隐式拆箱的约定：UnBox / UnBox_Any 交回的数据指针写成了对象本身）：装进去的是 obj 按 klass
        // 拆出来的那颗值，源码就是 `(K)obj`，交给 object 时再隐式装箱（K 是引用类型时 UnBox_Any 是 castclass、装箱就是它自己，同一个写法）。
        // Newtonsoft CollectionWrapper<T>.IList.Insert：`_list.Insert(index, (T)value)` 是 UnBox_Any(value, T, 缓冲) 再 Box(T, 缓冲)，
        // 以前留成 `Invoke("call.unknown", typeof(T), value)`。
        if ((viaTypeInfo || viaResolvedType)
            && call.Operation is null or RuntimeOperation.Box
            && rawPayload is SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Field
            && rawPayload.Type is TypeConstraint.ManagedReference
            && BoxedClassType(typeArgument, assignments, layout as IInstanceFieldLookup, call.Evidence) is { } classType)
        {
            return new SemanticExpression.Unary("cast", rawPayload, classType, call.Evidence);
        }

        // 寄存器里的小结构体被拆着装箱（`ubfx w8, x0, #16, #16; strh w8, [sp]; Box(Int16, sp)`，前递之后是 Box(Int16, v >>u 16)，或 Box(Int16, v) 取低半）：
        // 移位的结果不会是地址，整颗结构体也不是指针，这就是值，只要装箱类型那么宽；哪个字段归访问路径按宽度解。
        if ((viaTypeInfo || viaResolvedType)
            && call.Operation is null or RuntimeOperation.Box
            && BoxedIntegerType(typeArgument, assignments, call.Evidence) is { } narrowed
            && (Unwrap(rawPayload, assignments) is SemanticExpression.Binary { Operator: ">>u" or ">>", Left: { Type: TypeConstraint.ManagedValue } }
                || rawPayload is SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Field
                    && rawPayload.Type is TypeConstraint.ManagedValue { Type: var carried }
                    && (layout as IInstanceFieldLookup)?.UnboxedInstanceSize(carried) is > 0 and <= 8))
        {
            // 移位的那一步一并代进来：这颗中间局部再没别的用处，留着只是一句算了不用的字节算术。
            var part = Unwrap(rawPayload, assignments) is SemanticExpression.Binary shifted ? shifted : rawPayload;
            return new SemanticExpression.Unary("truncate", part, narrowed, call.Evidence);
        }

        // 前面的趟已经把 &slot 换成了槽里的值（`str w19, [sp, #12]; Box(klass, sp + 12)` → Box(klass, x19)）：x19 是一次窄读的结果，
        // 宽度放不下指针，不是载荷的地址。按地址解就多解了一层（曾写成 `load.unknown(eventObj)`）。
        if (rawPayload is SemanticExpression.Local
            && Unwrap(rawPayload, assignments) is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown", AccessWidth: > 0 and < 8 })
        {
            return rawPayload;
        }

        var payload = Unwrap(rawPayload, assignments);
        // 槽地址还能对上局部 + 位移时，先看这个槽写了几次。两条路径各写一次再在汇合点
        // Box，按帧位移只会留下最后一次，double 那条就变成 long。
        // 第二实参就是帧基址局部本身（`sp#88 = sp - 48`，`store(v, sp#88)`，`Box(klass, sp#88)`）时，
        // 解开定义就对不上 store 的键了，按局部本身配。
        var rawSlot = rawPayload is SemanticExpression.Local rawLocal
            && stores.StoreCounts.GetValueOrDefault(new SlotKey(rawLocal.Id, 0)) > 1
            && !stores.EscapedSlots.Contains(new SlotKey(rawLocal.Id, 0));
        if (rawSlot ? TrySlotKey(rawPayload, out var slotKey) : TrySlotKey(payload, out slotKey))
        {
            if (stores.StoreCounts.GetValueOrDefault(slotKey) > 1)
            {
                if (!stores.Carriers.TryGetValue(slotKey, out var carrier))
                {
                    carrier = new SemanticExpression.Local(
                        stores.NextLocalId++,
                        null,
                        CarrierType(call, coreLib),
                        call.Evidence);
                    stores.Carriers[slotKey] = carrier;
                }

                NoteCarrierClass(stores, carrier, call.Arguments[0]);
                var site = carrier with { Evidence = call.Evidence };
                stores.SiteClasses[site] = call.Arguments[0];
                return site;
            }

            if (stores.ByLocal.TryGetValue(slotKey, out var stored))
            {
                consumed.Add(slotKey.Local);
                ConsumeStores(consumed, stores.ByLocal, stored);
                storeWidth = stores.StoreWidths.GetValueOrDefault(slotKey);
                return stored;
            }

            // 常数 / 局部先赋再 Box(&slot)：机器码是 str 到栈，语义 IR 经常只剩
            // `n = 15`。il2cpp 的 Box 第二实参永远是未装箱值的地址。
            if (slotKey.Displacement == 0
                && assignments.TryGetValue(slotKey.Local, out var defined)
                && IsScalarPayload(defined, assignments))
            {
                consumed.Add(slotKey.Local);
                return SemanticForwarding.Forwardable(payload, defined, assignments);
            }
        }

        // 同一帧基址上有多格：`Box(&sp+40)` 不能拿「最后一次以 sp 为基址的 store」。
        // 那一格可能是后面循环里的 KeyValuePair，真正装箱的是 40 处的枚举。
        // 先按相对入口 sp 的位移对，对上就不用整段基址。
        if (FramePointerAddressFolding.TryOffsetFromLostFrame(payload, assignments, out var frameOffset)
            && stores.ByFrameOffset.TryGetValue(frameOffset, out var framedFirst))
        {
            // 这一格写过不止一次：最后一次未必是装箱时的值（两条路径各写一次再汇合 Box），同样收成载体。
            if (stores.OffsetCounts.GetValueOrDefault(frameOffset) > 1
                && !stores.EscapedOffsets.Contains(frameOffset))
            {
                if (!stores.OffsetCarriers.TryGetValue(frameOffset, out var framedCarrier))
                {
                    framedCarrier = new SemanticExpression.Local(
                        stores.NextLocalId++,
                        null,
                        CarrierType(call, coreLib),
                        call.Evidence);
                    stores.OffsetCarriers[frameOffset] = framedCarrier;
                }

                NoteCarrierClass(stores, framedCarrier, call.Arguments[0]);
                var framedSite = framedCarrier with { Evidence = call.Evidence };
                stores.SiteClasses[framedSite] = call.Arguments[0];
                return framedSite;
            }

            stores.ConsumedOffsets.Add(frameOffset);
            if (!HasConstantDisplacement(payload) && SlotLocal(payload) is { } exactSlot)
            {
                consumed.Add(exactSlot);
            }

            ConsumeStores(consumed, stores.ByLocal, framedFirst);
            storeWidth = stores.OffsetWidths.GetValueOrDefault(frameOffset);
            return framedFirst;
        }

        if (SpillLocal(rawPayload, payload) is { } structLocal
            && stores.MismatchedSpill.TryGetValue(structLocal.Id, out var spilled))
        {
            // 栈上的 float/int 被套成大结构体之后，Box 的第二实参是整颗结构体，
            // 紧挨着的 store 却把标量写进它的引用字段。那一格不是字段，是被装的值。
            stores.MismatchedConsumed.Add(structLocal.Id);
            return spilled;
        }

        // 两条路径各 strb 到自己的槽，再把槽地址汇合进同一个局部去 Box。
        // 单赋值解不开这个局部，按整数把它当载荷会把栈地址当成 true/false。
        if ((viaCastClass || viaTypeInfo || viaResolvedType)
            && TryJoinedAddressPayload(
                rawPayload,
                payload,
                typeArgument,
                assignments,
                stores,
                call,
                layout,
                coreLib) is { } joined)
        {
            return joined;
        }

        // AArch64 的地址是 64 位：w 寄存器算出来的整数、浮点值都不可能是地址（`level + 1` 不是栈槽地址）；
        // 经整方法地址局部表证实不是地址的 64 位标量整数（如 64 位循环索引 `num2 + 1`）同样不是地址。
        // alloca 开出来的一块（完整泛型共享给 T 开的栈：`base - ((size + 15) & ~15)`）以及 FGS 的
        // `isValueType(T) ? param : &spill` 数据指针选择也是地址，绝不可在此处剥掉 Box 壳。
        var nonAddressScalar = IsProvablyNonAddressScalar(rawPayload, assignments, addressLocals, stores.Every, abi);
        var isFgsDataPointerSelect = layout.ClassValueTypeWordDisplacement is { } fgsValueTypeWord
            && fgsValueTypeWord > 0
            && payload is SemanticExpression.RuntimeIntrinsic { Name: "cselect" or "ssa.select", Arguments.Length: 3 } fgsSelect
            && Fgs.FgsProtocolLifter.IsValueTypeTestCondition(fgsSelect.Arguments[0], assignments, fgsValueTypeWord, out _);
        var payloadIsAddress = !nonAddressScalar && !IsNarrowValue(rawPayload) && !IsNarrowValue(payload)
            && (IsAddress(payload)
                || AddressDefinitions(rawPayload, payload, assignments, stores.Every, pointerSize)
                || FrameSlotFacts.IsDynamicStackAllocation(rawPayload, assignments)
                || isFgsDataPointerSelect);

        // 寄存器里的值直接 Box(klass, &local) 有时会先被当成整数传。
        // cast_class 这一路的载荷类型经常还是 Unknown（枚举 / 未绑定 SSA），
        // 不能再用标量谓词挡，否则会把已经认出来的 Box 打回去。
        // 载荷顺着局部看穿到调用时写回那个局部：定义还在原处，再抄一份调用就执行两次。
        if (viaCastClass && !payloadIsAddress)
        {
            ConsumeStores(consumed, stores.ByLocal, call.Arguments[1]);
            ConsumeStores(consumed, stores.ByLocal, payload);
            return SemanticForwarding.Forwardable(rawPayload, payload, assignments);
        }

        // klass 是 il2cpp_defaults 里的基元类（int32_class……）：装出来的就是那个基元类型的对象。
        // 载荷是枚举（metadata 里有 value__ 字段）或整数时，源码是显式转换 (int)e 再装箱，写成 (S)payload；
        // 直接写 payload 会把装出来的 Int32 说成 DayType。
        if (viaTypeInfo
            && !payloadIsAddress
            && RuntimeStructureFolding.IsDefaultsClassToken(typeArgument, layout, out var scalar)
            && IsScalarClassName(scalar.Name)
            && (IsEnumOrInteger(rawPayload, layout as IInstanceFieldLookup) || IsEnumOrInteger(payload, layout as IInstanceFieldLookup)))
        {
            ConsumeStores(consumed, stores.ByLocal, call.Arguments[1]);
            ConsumeStores(consumed, stores.ByLocal, payload);
            var forwarded = SemanticForwarding.Forwardable(rawPayload, payload, assignments);
            return payload.Type is TypeConstraint.Integer or TypeConstraint.Unknown
                   || rawPayload.Type is TypeConstraint.Integer or TypeConstraint.Unknown
                   || ScalarInteger(scalar.Name, call.Evidence) is not { } integer
                ? forwarded
                : new SemanticExpression.Unary(
                    integer.Signedness == Signedness.Unsigned ? "uint_convert" : "int_convert",
                    forwarded,
                    integer,
                    call.Evidence);
        }

        // 枚举载荷按底层整数基元类（如 `System.Int32` / `System.Byte`，来自 `metadata.type:` 或 `typeof:`）装箱：
        // IL / C# 源码是先把枚举强转为底层整数 `((int)enumVal)` 再装箱为 `Int32`，保留精准强转确保盒子运行时类型一致。
        if ((viaTypeInfo || viaResolvedType)
            && !payloadIsAddress
            && TryCoerceEnumToBoxedUnderlyingInteger(
                typeArgument,
                SemanticForwarding.Forwardable(rawPayload, payload, assignments),
                assignments,
                layout as IInstanceFieldLookup,
                method.Method.DeclaringType,
                call.Evidence) is { } coercedEnumBox)
        {
            ConsumeStores(consumed, stores.ByLocal, call.Arguments[1]);
            ConsumeStores(consumed, stores.ByLocal, payload);
            return coercedEnumBox;
        }

        // Box 只从数据指针处拷 sizeof(T) 个字节。载荷却是另一种更宽的值类型（ldp 的首 lane 按约定收成了整颗元素）：
        // 装进去的是它偏移 0 处恰好那么宽、同为浮点 / 整数的那个字段。
        if ((viaTypeInfo || viaResolvedType)
            && !payloadIsAddress
            && LeadingFieldOfWiderValue(typeArgument, rawPayload, payload, assignments, method, layout as IInstanceFieldLookup, pointerSize) is { } leading)
        {
            ConsumeStores(consumed, stores.ByLocal, call.Arguments[1]);
            ConsumeStores(consumed, stores.ByLocal, payload);
            return leading;
        }

        // 装的是一颗不超过一个寄存器字的结构体、载荷却是零常量：栈槽清零之后直接 Box(klass, &槽)（`var m = new Module(); ReadInto(reader, m);`），
        // 前面的趟把槽地址换成了槽里的值。装进去的是 default(S)，不是一个装箱的 0L——那是 Int64，类型没了
        // （g3 firstpass 二十一个 ES3Type_XxxModule.Read<T>：`ReadInto<T>(reader, (object)0L); return (object)0L;`）。
        if ((viaTypeInfo || viaResolvedType)
            && !payloadIsAddress
            && IsZero(payload)
            && SmallStructZero(typeArgument, assignments, layout as IInstanceFieldLookup, call.Evidence) is { } zeroed)
        {
            ConsumeStores(consumed, stores.ByLocal, call.Arguments[1]);
            ConsumeStores(consumed, stores.ByLocal, payload);
            return zeroed;
        }

        // typeof(T) / metadata.type 落地之后和 cast_class 是同一条
        // Box(RuntimeClass*, void*) 签名（metadata 27–39）。这里必须是标量，
        // 否则 SZArrayNew(typeof(T[]), n) 会被收成把长度装箱。
        // 若装箱类本身是非基元、非枚举的复合/包装结构体（如 RewardCurrency / Vector2Int），而载荷还是未拼回结构体的原始整数，
        // 绝不能直接脱箱成原始 long（那会在运行时装成 Int64 错类型）；留给 RegisterValueConstructionFolding 先按位构造成目标结构体再脱箱。
        if ((viaTypeInfo || viaResolvedType)
            && !payloadIsAddress
            && (nonAddressScalar || IsScalarPayload(payload, assignments))
            && !IsNonScalarStructBox(typeArgument, assignments, layout as IInstanceFieldLookup))
        {
            ConsumeStores(consumed, stores.ByLocal, call.Arguments[1]);
            ConsumeStores(consumed, stores.ByLocal, payload);
            return SemanticForwarding.Forwardable(rawPayload, payload, assignments);
        }

        return null;
    }

    private static bool IsNonScalarStructBox(
        SemanticExpression typeArgument,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IInstanceFieldLookup? lookup)
    {
        if (lookup is null
            || BoxedClassType(typeArgument, assignments, lookup, EvidenceSet.Empty) is not TypeConstraint.ManagedValue { Type: var boxedType }
            || FactDbSemanticAdapters.IsPrimitiveValueType(boxedType))
        {
            return false;
        }

        return !(lookup.ValueTypeInstanceFields(boxedType) is { Length: > 0 } fields
            && ValueImageDecoding.IsEnumLayout(fields));
    }

    /// <summary>
    /// 装的是 Boolean，载荷却是一个整数（cset 之外的 0 / 1 写法：符号位提取 <c>mvn; lsr w, #31</c>，写进栈格时定成了 uint）：
    /// 装进去的是 bool，值按真值写（<see cref="IntegerStrengthFolding.AsBoolean"/>），不然 <c>(object)((uint)~c &gt;&gt; 31)</c> 装成了 uint
    /// （Newtonsoft JValueDynamicProxy.TryBinaryOperation 的 &gt;= / &lt; 两个 case）。载荷是没有单一定义的局部（φ）时看不到各路的值，不动；
    /// 是形参本身时不动：IL 里装箱 bool 的必是一颗 bool，形参的声明类型以 metadata 为准（IR 上按 w 寄存器定成了 int 也一样）。
    /// </summary>
    private static SemanticExpression BooleanBits(
        SemanticExpression boxed,
        SemanticExpression box,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        if (box is not SemanticExpression.RuntimeIntrinsic { Arguments.Length: >= 1 } call
            || !IsBooleanType(call.Arguments[0], assignments))
        {
            return boxed;
        }

        // 窄写进 1 字节装箱槽（strb w, [sp]）在前期已被包装成 `truncate(x):i1`：剥开这层截断，按源整数的真值（如符号位提取）写成布尔式，
        // 避免落成 `Il2CppIntrinsics.Unary<bool>("truncate", ...)`。
        var candidate = boxed is SemanticExpression.Unary { Operator: "truncate", Operand: var truncatedOperand }
            && boxed.Type is TypeConstraint.Integer { Width: 1 }
            && truncatedOperand.Type is TypeConstraint.Integer { Width: > 1 }
            ? truncatedOperand
            : boxed;
        return candidate.Type is TypeConstraint.Integer { Width: > 1 }
            && candidate is not SemanticExpression.Parameter
            && !(candidate is SemanticExpression.Local local && !assignments.ContainsKey(local.Id))
                ? IntegerStrengthFolding.AsBoolean(candidate, assignments)
                : boxed;
    }

    /// <summary>
    /// 装的是 float / double：立即数先 mov 进整数寄存器写到栈槽，再 <c>Box(single_class / double_class, &amp;槽)</c>，
    /// 载荷收出来是那串位的整数常量。装进去的是这串位按浮点读出的值——<c>hash.Add("yo", 5.0)</c>，
    /// 不是 <c>hash.Add("yo", 4617315517961601024L)</c>（那会装成 Int64）。类来自 il2cpp_defaults 槽或 <c>typeof</c> 用法。
    /// </summary>
    /// <summary>
    /// 装箱的类是基元（System.Single …）时，装进去的那颗值就是这个基元。载荷是一次数值转换、自己却还带着弱类型（Unknown / object：
    /// 装箱结果的类型）时按这个基元定型——iTween.CleanArgs 的 <c>Box(Single, scvtf((int)value))</c>，转换定成了 object，
    /// 发射时按「fcvtzs 的结果」写成 <c>(int)value</c>，装进去的成了 int（静默错码）。
    /// </summary>
    private static SemanticExpression TypedAsBoxed(
        SemanticExpression boxed,
        SemanticExpression box,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IStaticFieldLookup layout,
        string coreLib)
    {
        if (boxed is not SemanticExpression.Unary { Operator: "float_convert" or "int_convert" or "uint_convert" or "sign_extend" or "zero_extend" or "truncate" } conversion
            || conversion.Type is TypeConstraint.Integer or TypeConstraint.Float or TypeConstraint.Enum
            || box is not SemanticExpression.RuntimeIntrinsic { Arguments.Length: >= 1 } call
            || BoxedScalarType(Unwrap(call.Arguments[0], assignments), assignments, layout, call.Evidence, coreLib) is not { } scalar
            || (scalar is TypeConstraint.ManagedValue __pv ? ByRefParameterAccessFolding.TryPrimitiveView(__pv.Type, __pv.Evidence, (int)(layout.PointerSize ?? 8)) : null) is not { } primitive
            || primitive is not (TypeConstraint.Integer or TypeConstraint.Float))
        {
            return boxed;
        }

        // float_convert 的结果只能是浮点：装箱类说是整数时两边对不上，不改。
        return conversion.Operator == "float_convert" && primitive is not TypeConstraint.Float
            ? boxed
            : conversion with { Type = primitive };
    }

    /// <summary>
    /// 装箱的类是枚举 T（metadata 里位移 0 是 <c>value__</c>）、载荷却还是整数：盒子里装的是 T 的值。常量写成 T 的常量，别的写成 <c>(T)值</c>。
    /// 写成整数就装成了 int 的盒子：<c>GetType()</c> / <c>is T</c> 都变了（iTween 的 <c>args.Add("easetype", EaseType.linear)</c>
    /// 成了 <c>args.Add("easetype", 21)</c>，读的那边按 <c>GetType() == typeof(EaseType)</c> 分支，走错了路）。
    /// 与 FrameCopyPropagation 认假装箱对象的枚举同一判据。
    /// </summary>
    private static SemanticExpression AsBoxedEnum(
        SemanticExpression boxed,
        SemanticExpression box,
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IStaticFieldLookup layout)
    {
        if (boxed.Type is not TypeConstraint.Integer
            && !(boxed is SemanticExpression.Constant && boxed.Type is TypeConstraint.Unknown)
            || box is not SemanticExpression.RuntimeIntrinsic { Arguments.Length: >= 1 } call
            || LiteralClass(call.Arguments[0], assignments) is not { } klass
            || (layout as IInstanceFieldLookup)?.FindInstanceField(klass, 0, method.Method.DeclaringType)
                is not { Key.Name: "value__", Type: TypeConstraint.Integer underlying })
        {
            return boxed;
        }

        var type = new TypeConstraint.Enum(klass, underlying, boxed.Evidence);
        return boxed is SemanticExpression.Constant constant
            ? constant with { Type = type }
            : new SemanticExpression.Unary("cast", boxed, type, boxed.Evidence);
    }

    private static SemanticExpression FloatingBits(
        SemanticExpression boxed,
        SemanticExpression box,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IStaticFieldLookup layout,
        string coreLib)
    {
        if (boxed is not SemanticExpression.Constant { Value: not (float or double) } constant
            || !SemanticConstants.TryInt64(constant, out var bits)
            || box is not SemanticExpression.RuntimeIntrinsic { Arguments.Length: >= 1 } call)
        {
            return boxed;
        }

        var klass = Unwrap(call.Arguments[0], assignments);
        var name = BoxedScalarType(klass, assignments, layout, call.Evidence, coreLib) is TypeConstraint.ManagedValue { Type: { Namespace: "System" } defaults }
            ? "System." + defaults.Name
            : klass is SemanticExpression.RuntimeIntrinsic intrinsic
              && FactDbVirtualDispatchResolver.TryParseTypeUsageName(intrinsic.Name, out _, out var fullName)
                ? fullName
                : null;
        return name switch
        {
            "System.Double" => new SemanticExpression.Constant(
                BitConverter.Int64BitsToDouble(bits), new TypeConstraint.Float(64, constant.Evidence), constant.Evidence),
            "System.Single" when bits is >= int.MinValue and <= uint.MaxValue => new SemanticExpression.Constant(
                BitConverter.Int32BitsToSingle(unchecked((int)bits)), new TypeConstraint.Float(32, constant.Evidence), constant.Evidence),
            _ => boxed
        };
    }

    /// <summary>
    /// <c>il2cpp_codegen_get_instance_field_data_pointer(obj, &amp;klass-&gt;fields[i])</c>（完整泛型共享读写实例字段）：第二实参是
    /// <c>klass-&gt;fields</c> 再加 i 个 FieldInfo，不是类。i 为 0 时它就是 <c>load(klass, fields)</c> 本身，和 <c>UnBox(obj, 读自 klass 的一格)</c>
    /// 同形；当拆箱收成 obj，字段地址就成了对象本身（g3 ObjectSequence.GetFirst 的 <c>startObject</c> 成了 <c>this</c>）。位移来自画像。
    /// </summary>
    private static bool IsFieldDataPointerCall(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IStaticFieldLookup layout) =>
        expression is SemanticExpression.RuntimeIntrinsic { Arguments.Length: >= 2 } call
        && IsBoxLikeName(call.Name)
        && layout.ClassFieldsDisplacement is { } fields
        && Unwrap(call.Arguments[1], assignments) is SemanticExpression.RuntimeIntrinsic
        {
            Name: "load.unknown" or "load.compound",
            Arguments.Length: 2
        } load
        && SemanticConstants.TryInt64(load.Arguments[1], out var offset)
        && offset == fields;

    /// <summary>
    /// <c>UnBox(obj, klass)</c>：第二实参是类型，第一实参是对象。
    /// C# 里拆箱是隐式的，留下 <c>obj</c>。
    /// <c>IsInst(obj, klass)</c> / <c>Castclass</c> 实参顺序一样，但结果是
    /// 转换后的引用，不是拆出来的值。操作已经标上时不能收成对象本身。
    /// </summary>
    private static SemanticExpression? TryRuntimeUnbox(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        long? castClass)
    {
        if (expression is not SemanticExpression.RuntimeIntrinsic call
            || !IsBoxLikeName(call.Name)
            || !BoxingFacts.HasOperands(call, RuntimeOperation.Unbox, 2))
        {
            return null;
        }

        var klass = Unwrap(call.Arguments[1], assignments);
        if (klass is SemanticExpression.RuntimeIntrinsic literal
            && (literal.Kind == SemanticIntrinsicKind.MetadataType || literal.Name.StartsWith("typeof:", StringComparison.Ordinal))
            && BoxingFacts.HasPureSlotOperands(literal, expectedBytes: 8)
            && BoxingFacts.TypeOf(literal) is null) return null;
        if (!IsCastClass(klass, assignments, castClass)
            && !IsTypeMetadataLoad(klass, assignments)
            && !IsResolvedValueType(klass, assignments)
            // 类实参是 Nullable：那是 UnBoxNullable / UnBox_Any 写缓冲，不是返回载荷地址的 UnBox（见 FoldUnboxNullable）。
            || NullableClass(call.Arguments[1], assignments) is not null)
        {
            return null;
        }

        var obj = Unwrap(call.Arguments[0], assignments);
        // 第一个实参是常数就不是对象：别的 helper（`Invoke(slot, itf, obj)` 的槽号）才这样传，当拆箱就把调用换成了那个常数。
        if (obj is SemanticExpression.Constant
            || IsCastClass(obj, assignments, castClass)
            || IsTypeMetadataLoad(obj, assignments)
            || IsResolvedValueType(obj, assignments)
            || IsAddress(obj))
        {
            return null;
        }

        // 值本身已经定成拆出来的那个类型（前面的趟按 C# 视角定的）就是它；别的值类型的值当对象交进来是寄存器字（见 RegisterLanes.ObjectWord）。
        return call.Arguments[0].Type is TypeConstraint.ManagedValue { Type: { } held }
            && LiteralClass(call.Arguments[1], assignments) is { } unboxed
            && SharedStorageFacts.Same(held, unboxed, null)
                ? call.Arguments[0]
                : RegisterLanes.ObjectWord(call.Arguments[0], call.Evidence);
    }

    private static Dictionary<SemanticStatement, SemanticStatement>? SharedUnboxProjections(
        SemanticMethod method, IReadOnlyDictionary<int, SemanticExpression> assignments,
        IStaticFieldLookup layout, int pointerSize, BoxedStores stores)
    {
        if (layout is not IInstanceFieldLookup fields) return null;
        Dictionary<SemanticStatement, SemanticStatement>? replacements = null;
        foreach (var (definition, reads) in BoxingFacts.SharedProjectionSources(method, assignments))
        {
            var members = new List<SemanticExpression.Field>(reads.Count);
            SemanticExpression.Unary? unboxed = null;
            foreach (var read in reads)
            {
                if (TryLoadOfUnbox(read.Value, assignments, layout.CastClassDisplacement, EmptyFacts, layout, pointerSize)
                    is not SemanticExpression.Field { Receiver: SemanticExpression.Unary
                        { Operator: "cast", Type: TypeConstraint.ManagedValue { Type: var type } } cast } field
                    || fields.IsValueType(type) != true
                    || unboxed is not null && !StructuralEquality.Equal(unboxed, cast)) break;
                unboxed ??= cast;
                members.Add(field);
            }
            if (unboxed is null || members.Count != reads.Count) continue;
            var local = new SemanticExpression.Local(stores.NextLocalId++, "t", unboxed.Type, definition.Evidence);
            replacements ??= new(ReferenceEqualityComparer.Instance);
            replacements[definition] = definition with { Target = local, Value = unboxed with { Evidence = definition.Evidence } };
            for (int i = 0; i < reads.Count; i++)
                replacements[reads[i]] = reads[i] with { Value = members[i] with { Receiver = local } };
        }
        return replacements;
    }

    private static bool TryProvenInlineBoxedObject(
        SemanticExpression rawBase,
        SemanticExpression unwrappedInner,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IReadOnlyDictionary<string, TypeKey> facts,
        IStaticFieldLookup layout,
        out SemanticExpression obj,
        out TypeKey valueType)
    {
        obj = default!;
        valueType = default;
        if (IsAddress(unwrappedInner) || IsTypeMetadataLoad(unwrappedInner, assignments))
        {
            return false;
        }

        if (unwrappedInner is SemanticExpression.Unary
            {
                Operator: "as" or "cast",
                Operand: var castOperand,
                Type: var castType
            }
            && ManagedArrayType.KeyOf(castType) is { } castKey
            && !BoxingFacts.IsNullable(castKey)
            && (IsScalarValueType(castKey) || (layout as IInstanceFieldLookup)?.IsValueType(castKey) == true))
        {
            obj = castOperand;
            valueType = castKey;
            return true;
        }

        var candidate = DisplacedBase(Unwrap(rawBase, assignments)) is var (basis, _) ? basis : rawBase;
        if (Identity(candidate, assignments) is { } key
            && facts.TryGetValue(key, out var proven)
            && !BoxingFacts.IsNullable(proven)
            && (IsScalarValueType(proven) || (layout as IInstanceFieldLookup)?.IsValueType(proven) == true))
        {
            obj = candidate;
            valueType = proven;
            return true;
        }

        return false;
    }

    private static SemanticExpression? TryLoadOfUnbox(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        long? castClass,
        IReadOnlyDictionary<string, TypeKey> facts,
        IStaticFieldLookup layout,
        int pointerSize = 8,
        TypeConstraint? expectedScalar = null)
    {
        if (expression is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown" or "load.compound",
                Arguments.Length: >= 1
            } load)
        {
            return null;
        }

        long offset = 0;
        if (load.Arguments.Length >= 2 && !SemanticConstants.TryInt64(load.Arguments[1], out offset))
        {
            return null;
        }

        // il2cpp_object_unbox 的返回值是载荷地址，读它就是读 (T)obj 的一段。T 来自拆箱调用的类实参（metadata.type），
        // 或支配这次读取的密封类型测试，不靠 ldrb/ldr 的宽度去猜 bool 还是 int。认不出 T 就留着：写成对象本身就丢了拆箱。
        var inner = Unwrap(load.Arguments[0], assignments);
        // 载荷地址先加了常量再读（`p = UnBox(obj) + 12; … load(p)`，汇合处的读拆回各臂后就是这样）：常量并进读的位移。
        // 拆箱之后数据指针按约定写成对象本身，这个常量不在这里并掉，就成了对象头里的位移。
        for (var depth = 0; depth < 4 && DisplacedBase(inner) is var (basis, added); depth++)
        {
            offset += added;
            inner = Unwrap(basis, assignments);
        }
        if (offset == 0
            && load.Name == "load.unknown"
            && !load.MarksReference
            && inner is SemanticExpression.Unary
            {
                Operator: "cast",
                Operand: { Type: TypeConstraint.ManagedReference } alreadyUnboxedObj,
                Type: TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Boolean" } }
            } alreadyUnboxedBool
            && (load.AccessWidth is 0 or 1))
        {
            _ = alreadyUnboxedObj;
            if (load.Type is TypeConstraint.Unknown
                || TypeConstraintShape.Same(load.Type, alreadyUnboxedBool.Type)
                || load.Type is TypeConstraint.Integer { Width: 1 })
            {
                return alreadyUnboxedBool;
            }

            if (load.Type is TypeConstraint.Integer { Width: >= 8 })
            {
                return new SemanticExpression.Unary("zero_extend", alreadyUnboxedBool, load.Type, load.Evidence);
            }
        }

        var isUnbox = TryRuntimeUnbox(inner, assignments, castClass) is not null
            || inner is SemanticExpression.RuntimeIntrinsic { Operation: RuntimeOperation.Unbox };
        if (!isUnbox)
        {
            var headerBytes = layout.ObjectHeaderSize is > 0 ? layout.ObjectHeaderSize.Value : 2L * pointerSize;
            if (offset >= headerBytes
                && TryProvenInlineBoxedObject(load.Arguments[0], inner, assignments, facts, layout, out var inlineObj, out var inlineValueType))
            {
                var payloadOff = offset - headerBytes;
                SemanticExpression inlineBoxed = inlineObj.Type is TypeConstraint.ManagedValue { Type: var inlineHeld }
                    && TypeKey.SameDefinition(inlineHeld, inlineValueType)
                        ? inlineObj
                        : new SemanticExpression.Unary(
                            "cast",
                            RegisterLanes.ObjectWord(inlineObj, load.Evidence),
                            new TypeConstraint.ManagedValue(inlineValueType, load.Evidence),
                            load.Evidence);
                if (payloadOff == 0
                    && (IsScalarValueType(inlineValueType)
                        ? load.Name == "load.unknown"
                        : load.AccessWidth > 0
                            && layout is IInstanceFieldLookup inlineWhole
                            && inlineWhole.UnboxedInstanceSize(inlineValueType) == load.AccessWidth))
                {
                    return inlineBoxed;
                }

                if (layout is IInstanceFieldLookup inlineLookup && !IsScalarValueType(inlineValueType))
                {
                    if (inlineLookup.FindInstanceField(inlineValueType, payloadOff, inlineValueType) is { } inlineField)
                    {
                        return new SemanticExpression.Field(inlineField.Key, inlineBoxed, false, inlineField.Type, load.Evidence);
                    }

                    return InstanceOffsetFields.Resolve(inlineValueType, payloadOff, inlineBoxed, inlineLookup, inlineValueType, load.Evidence);
                }
            }

            return null;
        }

        if (inner is not SemanticExpression.RuntimeIntrinsic { Arguments: [var obj, ..] } unbox
            || IsAddress(Unwrap(obj, assignments))
            || IsTypeMetadataLoad(Unwrap(obj, assignments), assignments))
        {
            return null;
        }

        var literal = unbox.Arguments.Length >= 2 ? LiteralClass(unbox.Arguments[1], assignments) : null;
        if ((literal ?? (Identity(obj, assignments) is { } key && facts.TryGetValue(key, out var proven) ? proven : null)) is not { } type)
        {
            // 1 参 `il2cpp_object_unbox(obj)` 的 0 偏移标量读取（例如 `obj is int` 与 `obj is Enum` 共享尾块合并后的
            // `writer.Write(*(int*)il2cpp_object_unbox(obj))` / `writer.Write(*(ulong*)il2cpp_object_unbox(obj))`）：
            // 当上游消费者（方法形参、目标变量、返回值或显式强转）给出了精确的 CLR 基元标量类型，且读宽匹配时，
            // 还原为显式拆箱强转 `(S)obj`。
            if (offset == 0
                && load.Name == "load.unknown"
                && unbox.Operation == RuntimeOperation.Unbox
                && unbox.Arguments.Length == 1
                && expectedScalar is TypeConstraint.Integer or TypeConstraint.Float
                && ScalarConstraintBytes(expectedScalar) is { } expectedBytes
                && (load.AccessWidth == 0 || load.AccessWidth == expectedBytes))
            {
                return new SemanticExpression.Unary(
                    "cast",
                    RegisterLanes.ObjectWord(obj, load.Evidence),
                    expectedScalar,
                    load.Evidence);
            }

            return null;
        }

        // 值本身已经定成 T（`GetData<int>` 的结果）：不用再转一次。别的值类型的值当对象交进 UnBox 是寄存器字（见 RegisterLanes.ObjectWord）。
        SemanticExpression boxed = obj.Type is TypeConstraint.ManagedReference { Type: { } carried } && TypeKey.SameDefinition(carried, type)
            || obj.Type is TypeConstraint.ManagedValue { Type: var held } && TypeKey.SameDefinition(held, type)
                ? obj
                : new SemanticExpression.Unary("cast", RegisterLanes.ObjectWord(obj, load.Evidence), new TypeConstraint.ManagedValue(type, load.Evidence), load.Evidence);

        // 结构体（含枚举）：读的宽度正好是整颗体积才是 (T)obj（g2 Extensions.GetSign 的 `(BigInteger)value` 是一次 16 字节读）。
        // 标量照旧只认 load.unknown。
        // 拆成类型形参（`(T)Enum.Parse(typeof(T), s)`，T 落在具体实例上才有这种标量读）：用户代码读不到 T 的字段，偏移 0 的读只能是整颗。
        if (offset == 0
            && (IsScalarValueType(type)
                ? load.Name == "load.unknown"
                : string.IsNullOrEmpty(type.Assembly) && string.IsNullOrEmpty(type.Namespace)
                    || load.AccessWidth > 0
                    && layout is IInstanceFieldLookup whole
                    && whole.UnboxedInstanceSize(type) == load.AccessWidth))
        {
            return boxed;
        }

        // 更窄或带位移的读是 (T)obj 的一个字段（`(int)eventObj` + `load(eventObj, 4/8/12)` 装箱的是 ValueTuple&lt;int, Vector3&gt;）。
        // 宽读（如 `ldr d0, [unbox(obj)]` 一次读走 Vector3 的 x、y）落到起点字段时保留 WideAccessEvidence，
        // 供后续 lane 读按定义处快照拆出后续分量。
        if (layout is IInstanceFieldLookup lookup && !IsScalarValueType(type))
        {
            if (lookup.FindInstanceField(type, offset, type) is { } field)
            {
                var fieldBytes = field.Type switch
                {
                    TypeConstraint.Float { Width: var bits } when bits > 0 => bits / 8,
                    TypeConstraint.Integer { Width: var bits } when bits > 0 => Math.Max(1, bits / 8),
                    TypeConstraint.Enum { Underlying.Width: var bits } when bits > 0 => Math.Max(1, bits / 8),
                    TypeConstraint.ManagedReference or TypeConstraint.NativePointer => pointerSize,
                    TypeConstraint.ManagedValue { Type: var innerValue } => lookup.UnboxedInstanceSize(innerValue, type) ?? 0,
                    _ => 0
                };
                var fieldEvidence = load.AccessWidth > 0 && fieldBytes > 0 && load.AccessWidth > fieldBytes
                    && WideAccessEvidence.Read(load.Evidence) is null
                        ? WideAccessEvidence.Tag(load.Evidence, load.AccessWidth, offset)
                        : load.Evidence;
                return new SemanticExpression.Field(field.Key, boxed, false, field.Type, fieldEvidence);
            }

            // 落在值类型字段内部（`node.Flags.RoadBlocks`，Flags 在 40）。
            return InstanceOffsetFields.Resolve(type, offset, boxed, lookup, type, load.Evidence);
        }

        return null;
    }

    /// <summary><c>basis + C</c> / <c>ptr.add(basis, C)</c> 的基址和常量。</summary>
    private static (SemanticExpression Basis, long Added)? DisplacedBase(SemanticExpression address) =>
        address switch
        {
            SemanticExpression.Binary { Operator: "+", Left: var left, Right: var right } when SemanticConstants.TryInt64(left, out var leading) =>
                (right, leading),
            SemanticExpression.Binary { Operator: "+", Left: var left, Right: var right } when SemanticConstants.TryInt64(right, out var trailing) =>
                (left, trailing),
            SemanticExpression.RuntimeIntrinsic { Name: "ptr.add", Arguments: [var basis, var step] } when SemanticConstants.TryInt64(step, out var stepped) =>
                (basis, stepped),
            _ => null
        };

    /// <summary>
    /// 装箱类实参（字面的类 / <c>typeof(T)</c>）说的那颗值的类型：值类型给 ManagedValue，其余（引用类型、类型形参）给 ManagedReference。
    /// 类型按 usage 名字取：<c>metadata.type:T</c> 在 typeof 语义下的类型是 System.Type，不是 T。
    /// </summary>
    private static TypeConstraint? BoxedClassType(
        SemanticExpression typeArgument,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IInstanceFieldLookup? lookup,
        EvidenceSet evidence)
    {
        if (LiteralClass(typeArgument, assignments) is not { } type)
        {
            return null;
        }

        return lookup?.IsValueType(type) == true
            ? new TypeConstraint.ManagedValue(type, evidence)
            : new TypeConstraint.ManagedReference(type, evidence);
    }

    private static readonly TypeKey UnsafeHelpers = new("mscorlib.dll", "System.Runtime.CompilerServices", "Unsafe");

    /// <summary>
    /// 拆箱结果的**地址本身**被用掉的那些局部：<c>p = UnBox(obj, K)</c> 之后 p 直接交给指针形参（<c>void*</c> / <c>T*</c>）。
    /// 「拆箱是隐式的，留下 obj」这条约定只对把载荷当值用的消费者成立（读它、当值类型方法的接收者、再装箱）；指针形参要的是
    /// <c>obj + sizeof(Il2CppObject)</c> 这个地址，把对象引用交过去是错的（少了对象头的 16 字节，类型检查也跟着丢了）。
    /// IL 里这是 <c>unbox K</c> 之后不 <c>ldobj</c>、直接拿托管指针用——C# 编译器不这样生成，是 IL 生成器写的
    /// （Entities 的 <c>AssemblyTypeRegistry</c>：<c>UnsafeUtility.MemCmp(unbox lhs, unbox rhs, size)</c>）。判据只看消费者形参的类型。
    /// </summary>
    private static HashSet<int> PayloadAddressConsumers(SemanticMethod method, IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        var result = new HashSet<int>();
        foreach (var node in method.Blocks.SelectMany(block => block.Statements).SelectMany(SemanticExpressionWalk.All))
        {
            if (node is not SemanticExpression.Call { ParameterTypes: { IsDefaultOrEmpty: false } parameters } call)
            {
                continue;
            }

            for (var index = 0; index < call.Arguments.Length && index < parameters.Length; index++)
            {
                if (parameters[index] is TypeConstraint.NativePointer
                    && call.Arguments[index] is SemanticExpression.Local local
                    && assignments.TryGetValue(local.Id, out var value)
                    && value is SemanticExpression.RuntimeIntrinsic { Operation: RuntimeOperation.Unbox })
                {
                    result.Add(local.Id);
                }
            }
        }

        return result;
    }

    /// <summary>
    /// <c>UnBox(obj, K)</c> 的结果当地址用：<c>Unsafe.AsPointer(ref Unsafe.Unbox&lt;K&gt;(obj))</c>——<c>Unsafe.Unbox</c> 就是 IL 的 <c>unbox</c>
    /// （空引用抛 NullReference、类型不符抛 InvalidCast、返回指向载荷的托管指针），<c>AsPointer</c> 把托管指针交成 <c>void*</c>。
    /// 类实参不是字面的类（没有对上守卫、类是汇合出来的）为空。
    /// <para>
    /// K 是引用类型时（IL 生成器对类也发 <c>unbox K</c>；il2cpp 照样翻成 <c>UnBox(obj, K)</c>）运行时做的是同一件事：验类、交回
    /// <c>obj + sizeof(Il2CppObject)</c>。C# 的 <c>Unsafe.Unbox&lt;T&gt;</c> 只收值类型（<c>where T : struct</c>），这时写成它的两步：
    /// <c>(K)obj</c> 验类，对象头之后的第一个字节的地址用「首字段就在对象头之后」的 <c>StrongBox&lt;byte&gt;</c> 取
    /// （<c>Unsafe.AsPointer(ref Unsafe.As&lt;StrongBox&lt;byte&gt;&gt;((K)obj).Value)</c>）。类型种类说不出时按值类型写（IL 的常规用法）。
    /// </para>
    /// </summary>
    private static SemanticExpression? PayloadAddress(
        SemanticExpression value,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IInstanceFieldLookup? kinds,
        TypeKey context,
        string coreLib)
    {
        if (value is not SemanticExpression.RuntimeIntrinsic { Operation: RuntimeOperation.Unbox, Arguments: [var obj, var klass] } unbox
            || LiteralClass(klass, assignments) is not { } type
            || NullableClass(klass, assignments) is not null)
        {
            return null;
        }

        var evidence = unbox.Evidence;
        var unsafeHelpers = UnsafeHelpersFor(coreLib);
        var boxedObject = BoxedObjectFor(coreLib);
        if (kinds?.IsValueType(type, context) == false)
        {
            var raw = new TypeKey(coreLib, "System", "Byte");
            var box = new TypeKey(coreLib, "System.Runtime.CompilerServices", "StrongBox`1", [raw]);
            var first = new TypeConstraint.Integer(8, Signedness.Unsigned, evidence);
            var header = new SemanticExpression.Call(
                new MethodKey(unsafeHelpers, "As", GenericArity: 1, GenericArguments: [box]),
                "Unsafe.As",
                null,
                [new SemanticExpression.Unary("cast", obj, new TypeConstraint.ManagedReference(type, evidence), evidence)],
                CallDispatch.Direct,
                new TypeConstraint.ManagedReference(box, evidence),
                evidence,
                [new TypeConstraint.ManagedReference(boxedObject, evidence)])
            {
                GenericArgumentsProven = true
            };
            return new SemanticExpression.Call(
                new MethodKey(unsafeHelpers, "AsPointer", GenericArity: 1, GenericArguments: [raw]),
                "Unsafe.AsPointer",
                null,
                [new SemanticExpression.Field(new FieldKey(box, "Value"), header, false, first, evidence)],
                CallDispatch.Direct,
                new TypeConstraint.NativePointer(null, MemoryRegion.UnknownHeap, evidence),
                evidence,
                [new TypeConstraint.ManagedByRef(raw, evidence)]);
        }

        var managed = new TypeConstraint.ManagedByRef(type, evidence);
        var payload = new SemanticExpression.Call(
            new MethodKey(unsafeHelpers, "Unbox", GenericArity: 1, GenericArguments: [type]),
            "Unsafe.Unbox",
            null,
            [obj],
            CallDispatch.Direct,
            managed,
            evidence,
            [new TypeConstraint.ManagedReference(boxedObject, evidence)])
        {
            GenericArgumentsProven = true
        };
        return new SemanticExpression.Call(
            new MethodKey(unsafeHelpers, "AsPointer", GenericArity: 1, GenericArguments: [type]),
            "Unsafe.AsPointer",
            null,
            [payload],
            CallDispatch.Direct,
            new TypeConstraint.NativePointer(null, MemoryRegion.UnknownHeap, evidence),
            evidence,
            [managed]);
    }

    /// <summary>拆箱调用的类实参是字面的类（<c>metadata.type</c>）时那个类型。</summary>
    private static TypeKey? LiteralClass(SemanticExpression klass, IReadOnlyDictionary<int, SemanticExpression> assignments)
        => Unwrap(klass, assignments) is SemanticExpression.RuntimeIntrinsic literal
            ? BoxingFacts.TypeOf(literal) : null;

    /// <summary>
    /// 每个块入口上已经成立的 <c>obj is T</c>。T 只收标量值类型：
    /// 结构体的 <c>ldr</c> 可能只是第一个字段，不能收成整颗 <c>(T)obj</c>。
    /// 字符串是密封 klass，但拆箱对它没有意义。
    /// </summary>
    private static Dictionary<int, Dictionary<string, TypeKey>> EstablishedScalarTypes(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IStaticFieldLookup layout,
        JumpTableRegistry? jumpTables)
    {
        var incoming = new Dictionary<int, Dictionary<string, TypeKey>>
        {
            [method.EntryBlockId] = []
        };
        var queue = new Queue<int>();
        var queued = new HashSet<int> { method.EntryBlockId };
        queue.Enqueue(method.EntryBlockId);
        var blocks = method.Blocks.ToDictionary(block => block.Id);
        while (queue.Count > 0)
        {
            var id = queue.Dequeue();
            queued.Remove(id);
            if (!blocks.TryGetValue(id, out var block)
                || !incoming.TryGetValue(id, out var facts)
                || block.Statements.Length == 0)
            {
                continue;
            }

            switch (block.Statements[^1])
            {
                case SemanticStatement.ConditionalBranch branch:
                    Propagate(
                        incoming, queue, queued, branch.TrueBlock,
                        EdgeFacts(facts, branch.Condition, takenTrue: true, assignments, layout));
                    Propagate(
                        incoming, queue, queued, branch.FalseBlock,
                        EdgeFacts(facts, branch.Condition, takenTrue: false, assignments, layout));
                    break;
                case SemanticStatement.Branch branch:
                    Propagate(incoming, queue, queued, branch.TargetBlock, facts);
                    break;
                // switch 的跳转表（机器层读出了表才知道去哪）：每个分支目标都带着进来时成立的事实。
                // 不走它，switch 之后各 case 里 `value is float` 守着的拆箱都没有事实（Newtonsoft 的 WriteTokenAsync）。
                case SemanticStatement.IndirectBranch indirect
                    when jumpTables is not null && JumpTableSwitchProvider.TableOf(jumpTables, indirect) is { } table:
                    foreach (var target in table.Cases.Select(item => item.Target.Id).Distinct())
                    {
                        Propagate(incoming, queue, queued, target, facts);
                    }

                    break;
            }
        }

        return incoming;
    }

    private static void Propagate(
        Dictionary<int, Dictionary<string, TypeKey>> incoming,
        Queue<int> queue,
        HashSet<int> queued,
        int target,
        Dictionary<string, TypeKey> facts)
    {
        if (!incoming.TryGetValue(target, out var existing))
        {
            incoming[target] = new Dictionary<string, TypeKey>(facts);
        }
        else
        {
            var meet = IntersectFacts(existing, facts);
            if (SameFacts(existing, meet))
            {
                return;
            }

            incoming[target] = meet;
        }

        if (queued.Add(target))
        {
            queue.Enqueue(target);
        }
    }

    private static Dictionary<string, TypeKey> EdgeFacts(
        Dictionary<string, TypeKey> incoming,
        SemanticExpression condition,
        bool takenTrue,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IStaticFieldLookup layout)
    {
        var facts = new Dictionary<string, TypeKey>(incoming);
        if (TryScalarTypeTest(condition, takenTrue, assignments, layout, out var key, out var type))
        {
            facts[key] = type;
        }

        return facts;
    }

    private static bool TryScalarTypeTest(
        SemanticExpression condition,
        bool takenTrue,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IStaticFieldLookup layout,
        out string key,
        out TypeKey type)
    {
        key = string.Empty;
        type = default;
        condition = Unwrap(condition, assignments);
        var isNegated = false;
        while (condition is SemanticExpression.Unary { Operator: "!" } neg)
        {
            isNegated = !isNegated;
            condition = Unwrap(neg.Operand, assignments);
        }

        if (condition is SemanticExpression.Unary { Operator: "is", Operand: var isOperand, Type: var isConstraint }
            && ManagedArrayType.KeyOf(isConstraint) is { } isTypeKey
            && !BoxingFacts.IsNullable(isTypeKey)
            && (IsUnboxableValueType(isTypeKey, layout) || (layout as IInstanceFieldLookup)?.IsValueType(isTypeKey) == true)
            && (isNegated ? !takenTrue : takenTrue)
            && Identity(isOperand, assignments) is { } isIdentity)
        {
            key = isIdentity;
            type = isTypeKey;
            return true;
        }

        if (isNegated)
        {
            takenTrue = !takenTrue;
        }

        if (condition is not SemanticExpression.Binary { Operator: "==" or "!=" or "eq" or "ne" } binary)
        {
            return false;
        }

        var positive = binary.Operator is "==" or "eq";
        if (TryAsTest(binary.Left, binary.Right, assignments, out var obj, out type)
            || TryAsTest(binary.Right, binary.Left, assignments, out obj, out type))
        {
            // (obj as T) == null 的真边不是 T；(obj as T) != null 的真边才是。
            var isType = positive ? !takenTrue : takenTrue;
            if (!isType || !IsUnboxableValueType(type, layout) || Identity(obj, assignments) is not { } found)
            {
                return false;
            }

            key = found;
            return true;
        }

        if (!positive && takenTrue || positive && !takenTrue)
        {
            return false;
        }

        if (!TryKlassCompare(binary.Left, binary.Right, assignments, layout, out obj, out type)
            && !TryKlassCompare(binary.Right, binary.Left, assignments, layout, out obj, out type))
        {
            return false;
        }

        if (!IsUnboxableValueType(type, layout) || Identity(obj, assignments) is not { } klassKey)
        {
            return false;
        }

        key = klassKey;
        return true;
    }

    private static bool TryAsTest(
        SemanticExpression castSide,
        SemanticExpression nullSide,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        out SemanticExpression obj,
        out TypeKey type)
    {
        obj = null!;
        type = default;
        if (Unwrap(castSide, assignments) is not SemanticExpression.Unary { Operator: "as", Operand: var operand } cast
            || cast.Type is not TypeConstraint.ManagedReference { Type: { } found }
            || !IsNullConstant(Unwrap(nullSide, assignments)))
        {
            return false;
        }

        obj = operand;
        type = found;
        return true;
    }

    /// <summary>
    /// 内联的 <c>UnBox(obj, T)</c>：类型检查 <c>obj-&gt;klass-&gt;element_class != T-&gt;element_class</c>（不等就抛 InvalidCast，
    /// <see cref="FoldElementClassGuard"/> 删的就是它）留在调用点，被调方只剩 <c>Object::Unbox(obj)</c>（<c>add x0, x0, #16</c>）——
    /// 类不是那次调用的实参，调用点上只有对象。相等那条边直接进到的块里对同一个对象的拆箱调用，把检查比的那个类补成它的类实参：
    /// 回到 <c>UnBox(obj, T)</c> 的规范形，认拆箱的各处照旧按类实参定型（跨块、经局部转手的读也跟着这次调用走，不用再沿路径带事实）。
    /// </summary>
    private static SemanticMethod AttachInlineUnboxClass(
        SemanticMethod method,
        long? elementClass,
        IInstanceFieldLookup? lookup,
        ref int folded)
    {
        var assignments = SingleAssignments(method);
        var context = method.Method.DeclaringType;
        var witnessFolded = 0;
        var witnessed = SemanticExpressionMap.Map(method, expression =>
        {
            if (expression is not SemanticExpression.RuntimeIntrinsic
                {
                    Operation: RuntimeOperation.Unbox,
                    Arguments: [var unboxed]
                } bare)
            {
                return expression;
            }

            static TypeKey? ValueTypeWitness(TypeConstraint tc, IInstanceFieldLookup? fieldLookup, TypeKey declaringContext)
            {
                TypeKey? candidate = tc switch
                {
                    TypeConstraint.ManagedValue { Type: var vt } => vt,
                    TypeConstraint.Enum { Type: var et } => et,
                    TypeConstraint.ManagedReference { Type: var rt } => rt,
                    _ => null
                };
                if (candidate is not { } key
                    || (key.Namespace == "System" && key.Name is "Object" or "ValueType" or "Enum"))
                {
                    return null;
                }

                return FactDbSemanticAdapters.IsPrimitiveValueType(key)
                    || fieldLookup?.IsValueType(key, declaringContext) == true
                        ? key
                        : null;
            }

            var witness = ValueTypeWitness(unboxed.Type, lookup, context)
                ?? ValueTypeWitness(Unwrap(unboxed, assignments).Type, lookup, context);
            if (witness is not { } valueKey)
            {
                return expression;
            }

            witnessFolded++;
            var token = new SemanticExpression.RuntimeIntrinsic(
                $"metadata.type:{valueKey.FullName}",
                [],
                new TypeConstraint.ManagedReference(valueKey, bare.Evidence),
                bare.Evidence)
            {
                UsageType = valueKey
            };
            return bare with { Arguments = [unboxed, token] };
        });
        if (witnessFolded > 0)
        {
            method = witnessed;
            folded += witnessFolded;
            assignments = SingleAssignments(method);
        }

        if (elementClass is not { } offset)
        {
            return method;
        }

        Dictionary<int, ImmutableArray<int>>? predecessors = null;
        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            if (block.Statements.Length == 0
                || block.Statements[^1] is not SemanticStatement.ConditionalBranch branch
                || Unwrap(branch.Condition, assignments) is not SemanticExpression.Binary { Operator: "==" or "!=" or "eq" or "ne" } compare
                || !(TryInlineUnboxCheck(compare.Left, compare.Right, assignments, offset, out var obj, out var klass)
                    || TryInlineUnboxCheck(compare.Right, compare.Left, assignments, offset, out obj, out klass))
                || Identity(obj, assignments) is not { } key)
            {
                continue;
            }

            var guarded = compare.Operator is "==" or "eq" ? branch.TrueBlock : branch.FalseBlock;
            if (guarded == block.Id
                || !blocks.TryGetValue(guarded, out var target)
                || (predecessors ??= HfaReturnUseFolding.Predecessors(method)).GetValueOrDefault(guarded) is not [_])
            {
                continue;
            }

            var statements = (rewritten.TryGetValue(guarded, out var seen) ? seen : target).Statements;
            var attached = statements
                .Select(statement => SemanticExpressionRewrite.Statement(statement, expression =>
                    expression is SemanticExpression.RuntimeIntrinsic { Operation: RuntimeOperation.Unbox, Arguments: [var unboxed] } bare
                    && Identity(unboxed, assignments) == key
                        ? bare with { Arguments = [unboxed, klass] }
                        : expression))
                .ToImmutableArray();
            if (!attached.SequenceEqual(statements))
            {
                rewritten[guarded] = new SemanticBlock(guarded, attached, target.ExceptionSuccessors);
                folded++;
            }
        }

        return rewritten.Count == 0 ? method : SemanticReachability.KeepReachable(method, rewritten);
    }

    /// <summary>
    /// <c>load(load(obj), element_class)</c> 对 <c>load(K, element_class)</c>：一边经对象头取类（<c>load(obj)</c> / <c>load(obj, 0)</c>），
    /// 另一边直接拿着类。两边都像「对象的类」时分不清谁是谁，不认。
    /// </summary>
    private static bool TryInlineUnboxCheck(
        SemanticExpression objectSide,
        SemanticExpression classSide,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        long offset,
        out SemanticExpression obj,
        out SemanticExpression klass)
    {
        obj = null!;
        klass = null!;
        return ElementClassOf(objectSide, assignments, offset) is { } tested
            && ObjectOfKlassRead(tested, assignments) is { } found
            && ElementClassOf(classSide, assignments, offset) is { } expected
            && ObjectOfKlassRead(expected, assignments) is null
            && (obj = found) is not null
            && (klass = expected) is not null;
    }

    /// <summary><c>load(X, element_class)</c> 的 X（原样，不看穿局部）。</summary>
    private static SemanticExpression? ElementClassOf(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        long offset) =>
        Unwrap(expression, assignments) is SemanticExpression.RuntimeIntrinsic
        {
            Name: "load.unknown" or "load.compound",
            Arguments: [var basis, var displacement]
        }
        && IsOffset(displacement, offset)
            ? basis
            : null;

    /// <summary><c>load(obj)</c> / <c>load(obj, 0)</c>（对象头上的类）的 obj；类令牌、别的写法为 null。</summary>
    private static SemanticExpression? ObjectOfKlassRead(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments) =>
        Unwrap(expression, assignments) is SemanticExpression.RuntimeIntrinsic
        {
            Name: "load.unknown" or "load.compound",
            Arguments: [var owner, .. var rest]
        }
        && (rest.Length == 0 || rest.Length == 1 && IsOffset(rest[0], 0))
        && owner is not SemanticExpression.Constant
            ? owner
            : null;

    private static bool TryKlassCompare(
        SemanticExpression klassSide,
        SemanticExpression classSide,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IStaticFieldLookup layout,
        out SemanticExpression obj,
        out TypeKey type)
    {
        obj = null!;
        type = default;
        TypeKey found;
        if (RuntimeStructureFolding.IsDefaultsClassToken(Unwrap(classSide, assignments), layout, out var canonical))
        {
            found = canonical;
        }
        else if (Unwrap(classSide, assignments) is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown",
                Arguments: [var defaults, var displacement]
            }
            || !TryConstantOffset(displacement, out var offset)
            || layout.DefaultsClassAt(offset) is not { } slot
            || !IsConstantAddress(Unwrap(defaults, assignments), assignments))
        {
            return false;
        }
        else
        {
            found = slot;
        }

        if (Unwrap(klassSide, assignments) is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown",
                Arguments: [var basis, ..] arguments
            }
            || arguments.Length > 2
            || arguments.Length == 2 && !(TryConstantOffset(arguments[1], out var klassOffset) && klassOffset == 0)
            || basis is SemanticExpression.Constant)
        {
            return false;
        }

        obj = basis;
        type = found;
        return true;
    }

    private static bool IsConstantAddress(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        var current = Unwrap(expression, assignments);
        return current is SemanticExpression.Constant { Value: not null }
            || current is SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown",
                Arguments: [SemanticExpression.Constant { Value: not null }, ..]
            };
    }

    private static bool TryConstantOffset(SemanticExpression expression, out long offset)
    {
        offset = 0;
        if (expression is not SemanticExpression.Constant { Value: { } value }
            || ToInt64(value) is not { } number)
        {
            return false;
        }

        offset = number;
        return true;
    }

    private static bool IsNullConstant(SemanticExpression expression) =>
        expression is SemanticExpression.Constant { Value: null }
        || expression is SemanticExpression.Constant { Value: { } value } && ToInt64(value) == 0;

    /// <summary>
    /// 拆箱读能收成 <c>(T)obj</c> 的 T：标量值类型，或体积量得到的其他值类型（结构体 / 枚举）。结构体的一次读可能只是第一个字段，
    /// 读的宽度必须正好是整颗体积（<see cref="TryLoadOfUnbox"/> 查）。
    /// </summary>
    private static bool IsUnboxableValueType(TypeKey type, IStaticFieldLookup layout) =>
        IsScalarValueType(type)
        || layout is IInstanceFieldLookup lookup
            && lookup.IsValueType(type) is true
            && lookup.UnboxedInstanceSize(type) is > 0;

    private static bool IsScalarValueType(TypeKey type) =>
        type.Namespace == "System"
        && type.Name is "Boolean" or "Char" or "Byte" or "SByte"
            or "Int16" or "UInt16" or "Int32" or "UInt32" or "Int64" or "UInt64"
            or "Single" or "Double";

    private static string? Identity(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        var current = Unwrap(expression, assignments);
        return current switch
        {
            SemanticExpression.Parameter parameter => $"p:{parameter.Index}",
            SemanticExpression.Local local => $"l:{local.Id}",
            // 局部里装的是一次字段读 / 调用结果（`x = this.param; if (x is T) …unbox(x)`）：那颗值就是这个局部。
            _ => expression is SemanticExpression.Local holder ? $"l:{holder.Id}" : null
        };
    }

    private static Dictionary<string, TypeKey> IntersectFacts(
        Dictionary<string, TypeKey> left,
        Dictionary<string, TypeKey> right)
    {
        var meet = new Dictionary<string, TypeKey>();
        foreach (var (key, type) in left)
        {
            if (right.TryGetValue(key, out var other) && other == type)
            {
                meet[key] = type;
            }
        }

        return meet;
    }

    private static bool SameFacts(
        Dictionary<string, TypeKey> left,
        Dictionary<string, TypeKey> right)
    {
        if (left.Count != right.Count)
        {
            return false;
        }

        foreach (var (key, type) in left)
        {
            if (!right.TryGetValue(key, out var other) || other != type)
            {
                return false;
            }
        }

        return true;
    }

    /// <summary>
    /// <c>UnBoxNullable(obj, Nullable&lt;T&gt; 类, 缓冲)</c>（<c>(T?)obj</c>）把结果写进栈上的缓冲、不返回值。
    /// 前两个实参和 <c>UnBox(obj, klass)</c> 一样，按拆箱收成 <c>obj</c> 就丢了这次写，后面读缓冲读到的是没写过的内存
    /// （JValue.WriteToAsync 的 <c>(Guid?)_value</c> 成了 <c>default</c>）。libil2cpp 断言它的类实参是 Nullable；
    /// 装箱对象的 klass 永远不是 Nullable，UnBox 拿不到它。按这个分开，改写成把 <c>(T?)obj</c> 整颗写进缓冲，读由栈槽趟接上。
    /// 结果被用到的（<c>UnBox_Any</c> 返回缓冲地址）不在这里收。
    /// </summary>
    private static TypeKey? ResolveUnboxNullableType(
        SemanticExpression klass,
        SemanticExpression storage,
        SemanticExpression.RuntimeIntrinsic call,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IStaticFieldLookup layout,
        string coreLib,
        TypeKey declaringContext)
    {
        if (NullableClass(klass, assignments) is { } directNullable)
        {
            return directNullable;
        }

        if (layout.ClassElementClassDisplacement is { } elemOff
            && ElementClassOf(klass, assignments, elemOff) is { } ownerKlass
            && NullableClass(ownerKlass, assignments) is { } fromElem)
        {
            return fromElem;
        }

        if (call.Operation == RuntimeOperation.Unbox
            && LiteralClass(klass, assignments) is { } elemType
            && !BoxingFacts.IsNullable(elemType)
            && (FactDbSemanticAdapters.IsPrimitiveValueType(elemType)
                || (layout as IInstanceFieldLookup)?.IsValueType(elemType, declaringContext) == true))
        {
            return new TypeKey(coreLib, "System", "Nullable`1", [elemType]);
        }

        if (storage is SemanticExpression.Local { Type: TypeConstraint.ManagedValue { Type: var storageVal } }
            && BoxingFacts.IsNullable(storageVal)
            && (call.Operation == RuntimeOperation.Unbox
                || (LiteralClass(klass, assignments) is { } matchingElem
                    && storageVal.Arguments.Length == 1
                    && TypeKey.SameDefinition(matchingElem, storageVal.Arguments[0]))))
        {
            return storageVal;
        }

        return null;
    }

    private static SemanticMethod FoldUnboxNullable(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IStaticFieldLookup layout,
        string coreLib,
        ref int folded)
    {
        var rewritten = new Dictionary<int, SemanticBlock>();
        int? nextId = null;
        foreach (var block in method.Blocks)
        {
            var statements = block.Statements;
            for (var index = 0; index < statements.Length; index++)
            {
                if (statements[index] is not SemanticStatement.Expression
                    {
                        Value: SemanticExpression.RuntimeIntrinsic { Arguments: [var obj, var klass, var storage, ..] } call
                    } expression
                    || !(IsBoxLikeName(call.Name) || call.Operation == RuntimeOperation.Unbox)
                    || !BoxingFacts.HasOperands(call, RuntimeOperation.Unbox, 3)
                    || ResolveUnboxNullableType(klass, storage, call, assignments, layout, coreLib, method.Method.DeclaringType) is not { } nullable
                    || Unwrap(obj, assignments) is SemanticExpression.Constant
                    || IsTypeMetadataLoad(Unwrap(obj, assignments), assignments)
                    || Unwrap(storage, assignments) is SemanticExpression.Constant
                    || IsTypeMetadataLoad(Unwrap(storage, assignments), assignments))
                {
                    continue;
                }

                var evidence = expression.Evidence;
                var nullableConstraint = new TypeConstraint.ManagedValue(nullable, evidence);
                SemanticExpression result = Unwrap(obj, assignments) is SemanticExpression.Unary
                    {
                        Operator: "as",
                        Operand: var asSource,
                        Type: TypeConstraint.ManagedReference { Type: { } asTarget }
                    } && nullable.Arguments.Length == 1 && TypeKey.SameDefinition(asTarget, nullable.Arguments[0])
                        ? new SemanticExpression.Unary("as", asSource, nullableConstraint, evidence)
                        : new SemanticExpression.Unary("cast", obj, nullableConstraint, evidence);

                if (storage is SemanticExpression.Local { Type: TypeConstraint.ManagedValue { Type: var st } } promotedLocal
                    && BoxingFacts.IsNullable(st))
                {
                    statements = statements.SetItem(index, new SemanticStatement.Assign(promotedLocal, result, evidence));
                    folded++;
                    continue;
                }

                // A frame write can be forwarded to several field reads or disappear
                // altogether. The checked conversion still happens once at the call.
                if (FramePointerAddressFolding.TryOffsetFromLostFrame(storage, assignments, out _))
                {
                    nextId ??= MaxLocalId(method) + 1;
                    var holder = new SemanticExpression.Local(nextId.Value, "t", result.Type, evidence);
                    nextId++;
                    statements = statements.Insert(index++, new SemanticStatement.Assign(holder, result, evidence));
                    result = holder;
                }
                statements = statements.SetItem(index, new SemanticStatement.StoreIntrinsic(
                    "store.compound",
                    [
                        result,
                        storage,
                        new SemanticExpression.Constant(0L, new TypeConstraint.Integer(64, Signedness.Signed, evidence), evidence)
                    ],
                    evidence)
                {
                    ValueCount = 1
                });
                folded++;
            }

            if (!statements.Equals(block.Statements))
            {
                rewritten[block.Id] = new SemanticBlock(block.Id, statements, block.ExceptionSuccessors);
            }
        }

        return rewritten.Count == 0 ? method : SemanticReachability.KeepReachable(method, rewritten);
    }

    /// <summary>类实参是 <c>Nullable&lt;T&gt;</c> 的类型字面量时给出它（带 T）。</summary>
    private static TypeKey? NullableClass(SemanticExpression klass, IReadOnlyDictionary<int, SemanticExpression> assignments) =>
        LiteralClass(klass, assignments) is { } nullable && BoxingFacts.IsNullable(nullable)
            ? nullable
            : null;

    /// <summary>
    /// 拆箱读收成 <c>(T)obj</c> 之后，<c>il2cpp_object_unbox</c> 的结果没人再读。
    /// 它只做指针加法，删掉不会丢掉副作用。
    /// </summary>
    private static void RecordUnboxLocal(
        SemanticExpression pointer,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        HashSet<int> foldedUnboxLocals)
    {
        var current = pointer;
        var seen = new HashSet<int>();
        while (true)
        {
            if (current is SemanticExpression.Local local)
            {
                if (!seen.Add(local.Id))
                {
                    return;
                }

                foldedUnboxLocals.Add(local.Id);
                if (!assignments.TryGetValue(local.Id, out var next))
                {
                    return;
                }

                current = next;
                continue;
            }

            if (DisplacedBase(current) is var (basis, _))
            {
                current = basis;
                continue;
            }

            return;
        }
    }

    private static SemanticMethod DropUnreadObjectUnbox(
        SemanticMethod method,
        HashSet<int> foldedUnboxLocals,
        ref int folded)
    {
        var reads = new HashSet<int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            foreach (var local in SemanticExpressionWalk.All(statement).OfType<SemanticExpression.Local>())
            {
                if (statement is SemanticStatement.Assign assign && ReferenceEquals(assign.Target, local))
                {
                    continue;
                }

                reads.Add(local.Id);
            }
        }

        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var kept = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            var changed = false;
            foreach (var statement in block.Statements)
            {
                var discard = statement switch
                {
                    SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var id },
                        Value: SemanticExpression.RuntimeIntrinsic call } when !reads.Contains(id) =>
                        BoxingFacts.CanDiscard(call, foldedUnboxLocals.Contains(id)),
                    SemanticStatement.Expression { Value: SemanticExpression.RuntimeIntrinsic call } =>
                        BoxingFacts.CanDiscard(call, false),
                    _ => false
                };
                if (discard)
                {
                    folded++;
                    changed = true;
                    continue;
                }

                kept.Add(statement);
            }

            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(block.Id, kept.ToImmutable(), block.ExceptionSuccessors);
            }
        }

        return rewritten.Count == 0
            ? method
            : SemanticReachability.KeepReachable(method, rewritten);
    }

    /// <summary>
    /// 几个循环共用同一个栈格装箱：每处都是 <c>t = 值; Box(klass, &amp;t)</c>，栈格被恢复成一个
    /// 多次赋值的局部。单赋值表解不开它，消费栈写之后只剩一处赋值，会被代换到所有装箱点。
    /// 同一块里紧挨着的上一次赋值（中间没有别的调用碰过它）就是这次装的值。
    /// </summary>
    internal static SemanticMethod ForwardSharedSlotPayloads(SemanticMethod method, ref int folded)
    {
        var writes = new Dictionary<int, int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target })
            {
                writes[target.Id] = writes.GetValueOrDefault(target.Id) + 1;
            }
        }

        var rewritten = new Dictionary<int, SemanticBlock>();
        var forwarded = 0;
        foreach (var block in method.Blocks)
        {
            var latest = new Dictionary<int, SemanticExpression>();
            var statements = block.Statements.ToBuilder();
            var changed = false;
            for (var index = 0; index < statements.Count; index++)
            {
                var next = statements[index];
                var replaced = false;
                // 装箱结果落在汇合变量上（几条路径共用同一段 Format 尾巴）时不动：各路径的载荷要在汇合点
                // 一起解，单独改一路会让汇合两边对不上。
                var merged = next is SemanticStatement.Assign { Target: SemanticExpression.Local result }
                    && writes.GetValueOrDefault(result.Id) > 1;
                var mapped = merged ? next : SemanticExpressionMap.Map(next, expression =>
                {
                    if (expression is not SemanticExpression.RuntimeIntrinsic { Operation: RuntimeOperation.Box } box
                        || !IsBoxLikeName(box.Name)
                        || !BoxingFacts.HasTwoOperands(box)
                        || box.Arguments[1] is not SemanticExpression.Local slot
                        || writes.GetValueOrDefault(slot.Id) <= 1
                        || !latest.TryGetValue(slot.Id, out var value))
                    {
                        return expression;
                    }

                    replaced = true;
                    return box with { Arguments = box.Arguments.SetItem(1, value) };
                });
                if (replaced)
                {
                    next = mapped;
                    statements[index] = next;
                    changed = true;
                    forwarded++;
                }

                // 栈格也可能经 store 或被调方（拿到它的地址）改写，IR 里看不出写的是哪一格：
                // 碰到任何 store 或调用就全部作废，只认赋值和装箱之间什么都没有的情形。
                if (next is SemanticStatement.StoreIntrinsic || SemanticExpressionWalk.All(next).Any(IsCall))
                {
                    latest.Clear();
                }

                if (next is SemanticStatement.Assign { Target: SemanticExpression.Local assigned, Value: var assignedValue })
                {
                    foreach (var stale in latest.Where(entry => entry.Value is SemanticExpression.Local { Id: var id } && id == assigned.Id).Select(entry => entry.Key).ToList())
                    {
                        latest.Remove(stale);
                    }

                    latest.Remove(assigned.Id);
                    if (assignedValue is SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Constant)
                    {
                        latest[assigned.Id] = assignedValue;
                    }
                }
            }

            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(block.Id, statements.ToImmutable(), block.ExceptionSuccessors);
            }
        }

        if (forwarded == 0)
        {
            return method;
        }

        folded += forwarded;
        return SemanticReachability.KeepReachable(method, rewritten);
    }

    private static bool IsCall(SemanticExpression expression) =>
        expression is SemanticExpression.Call or SemanticExpression.NewObject
        || expression is SemanticExpression.RuntimeIntrinsic intrinsic
            && intrinsic.Name.StartsWith("call.", StringComparison.Ordinal);

    private static bool IsBoxLikeName(string name) =>
        name is "call.unknown" or "call.unbox" or "unbox" or "call.box" or "box";

    private static bool IsBooleanType(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        var current = Unwrap(expression, assignments);
        return current is SemanticExpression.RuntimeIntrinsic intrinsic
            && FactDbVirtualDispatchResolver.TryParseTypeUsageName(
                intrinsic.Name,
                out _,
                out var fullName)
            && (fullName is "Boolean" or "System.Boolean" or "bool"
                || fullName.EndsWith(".Boolean", StringComparison.Ordinal));
    }

    private static bool SamePayload(SemanticExpression left, SemanticExpression right) =>
        (left, right) switch
        {
            (SemanticExpression.Local first, SemanticExpression.Local second) =>
                first.Id == second.Id,
            (SemanticExpression.Parameter first, SemanticExpression.Parameter second) =>
                first.Index == second.Index,
            _ => false
        };

    private static void ConsumeStores(
        HashSet<int> consumed,
        IReadOnlyDictionary<SlotKey, SemanticExpression> stores,
        SemanticExpression payload)
    {
        foreach (var (key, value) in stores)
        {
            if (SamePayload(payload, value))
            {
                consumed.Add(key.Local);
            }
        }
    }

    /// <summary>
    /// 类型槽解析出来之后，装箱的第一实参就是那个类型本身，不再绕 <c>cast_class</c>
    /// 也不再从 GOT 上载入。<c>Box(RuntimeClass*, void*)</c> 的签名从 metadata 27
    /// （Unity 2020.3）到 39（6000.3）没变过，而它在 stripped 镜像里没有符号，按名字
    /// 授权的 helper 表绑不上，只能靠形状认。
    ///
    /// 数组要排掉：数组是引用类型，压根不装箱，而 <c>SZArrayNew(typeof(T[]), 长度)</c>
    /// 与装箱只差第二实参——认错了就会把长度当成被装的值。真正把两者分开的是第二实参
    /// 得是个写过的栈槽地址，那一步在调用处，这里只负责挡掉数组。
    /// </summary>
    private static bool IsResolvedValueType(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments) =>
        Unwrap(expression, assignments) is SemanticExpression.RuntimeIntrinsic intrinsic
        && FactDbVirtualDispatchResolver.TryParseTypeUsageName(
            intrinsic.Name,
            out _,
            out var fullName)
        && ManagedArrayType.RankOf(fullName) == 0;

    private static bool IsCastClass(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        long? castClass)
    {
        if (castClass is not { } offset)
        {
            return false;
        }

        var current = Unwrap(expression, assignments);
        return current is SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown",
                Arguments.Length: >= 2
            } load
            && IsOffset(load.Arguments[1], offset);
    }

    /// <summary>
    /// GOT/映像里的 TypeInfo 指针，以及再读一档 klass 字段。int/uint 装箱经常
    /// 不走 <c>cast_class</c>，而是 <c>Box(load.unknown(页, off), &amp;stack)</c>。
    /// </summary>
    private static bool IsTypeMetadataLoad(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IReadOnlyDictionary<int, ImmutableArray<SemanticExpression>>? every = null,
        int depth = 0)
    {
        if (depth > 6)
        {
            return false;
        }

        var current = Unwrap(expression, assignments);
        if (current is SemanticExpression.Local local
            && every is not null
            && every.TryGetValue(local.Id, out var definitions)
            && definitions.Length > 1)
        {
            // 两条路径各从自己的 TypeInfo 槽取出 klass，再汇合去 Box。
            // 每一边都是类型元数据才认；有一边不是就不是装箱。
            return definitions.All(definition =>
                IsTypeMetadataLoad(definition, assignments, every, depth + 1));
        }

        if (current is SemanticExpression.RuntimeIntrinsic named
            && FactDbVirtualDispatchResolver.TryParseTypeUsageName(
                named.Name,
                out _,
                out var usageName))
        {
            // 数组 TypeInfo 不是装箱 klass。SZArrayNew(typeof(T[]), n) 第一实参
            // 也是 typeof / metadata.type，Rank>0 时不能走装箱形状。
            return ManagedArrayType.RankOf(usageName) == 0;
        }

        if (current is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown",
                Arguments.Length: >= 1
            } load)
        {
            return false;
        }

        var basis = Unwrap(load.Arguments[0], assignments);
        return basis is SemanticExpression.Constant { Value: not null }
            || IsTypeMetadataLoad(basis, assignments, every, depth + 1);
    }

    /// <summary>
    /// 装箱载荷必须是值，不能是对象 / TypeInfo / 栈地址。否则会把
    /// <c>SZArrayNew(typeof(T[]), n)</c> 的长度或别的指针收成被装的值。
    /// </summary>
    private static bool IsScalarPayload(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        var current = Unwrap(expression, assignments);
        // 「是个加法就是地址」只对 64 位的值成立：w 寄存器里算出来的和（`index + 1`，结果宽 32）放不下 AArch64 的地址，
        // 与 TryBox 里 payloadIsAddress 的判据一致。以前把 `string.Format("…{0}…", index + 1)` 的装箱当成地址放过，留成
        // `call.unknown(typeof(Int32), index)`（game_10 SwimRaceRaceService.BuildRankViewData）。
        if (IsAddress(current) && !IsNarrowValue(current) && !IsNarrowValue(expression)
            || IsTypeMetadataLoad(current, assignments)
            || current is SemanticExpression.RuntimeIntrinsic
            {
                Name: "Default" or "Uninitialized"
            })
        {
            return false;
        }

        return current switch
        {
            SemanticExpression.Constant { Value: int or uint or long or ulong or short
                or ushort or byte or sbyte or bool or float or double or char } => true,
            SemanticExpression.Parameter { Type: TypeConstraint.Integer or TypeConstraint.Float
                or TypeConstraint.Enum } => true,
            SemanticExpression.Local { Type: TypeConstraint.Integer or TypeConstraint.Float
                or TypeConstraint.Enum } => true,
            SemanticExpression.Field { Type: TypeConstraint.Integer or TypeConstraint.Float
                or TypeConstraint.Enum } => true,
            _ => current.Type is TypeConstraint.Integer or TypeConstraint.Float
                or TypeConstraint.Enum
        };
    }
    }
}
