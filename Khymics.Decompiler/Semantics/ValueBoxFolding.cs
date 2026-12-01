using System.Collections.Immutable;
using Khymics.Decompiler.Disassembly;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Metadata;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Structuring;

namespace Khymics.Decompiler.Semantics;

public sealed record ValueBoxFoldingResult(SemanticMethod Method, int Folded);

/// <summary>
/// 把值类型/枚举装箱、拆箱的内联形状收成那个值。
///
/// 装箱：il2cpp 的 <c>il2cpp_value_box</c> 对枚举和整数会先读
/// <c>klass-&gt;cast_class</c>（底层类型），再
/// <c>Box(cast_class, &amp;value)</c>。语义 IR 里就是
/// <c>call.unknown(load.unknown(type, cast_class), payload)</c>。有的装箱
/// 直接拿 GOT 上的 TypeInfo（再读一档 klass 字段），第二实参仍是栈槽地址。
/// C# 里装箱是隐式的，<c>string.Format("{0}", e)</c> 直接写 <c>e</c>。
///
/// 拆箱：<c>Object::Unbox(obj, klass)</c>（libil2cpp 2020–6000 签名没变）
/// 是 <c>call.unknown(obj, load.unknown(type, cast_class))</c>，随后
/// <c>load.unknown</c> 读出槽里的值。源码里就是把 <c>obj</c> 当那个值用。
/// 第一实参必须不是类型、也不是栈地址，才能和装箱对调的两实参分开。
///
/// <c>il2cpp_object_unbox(obj)</c> 只有一个实参，返回
/// <c>(char*)obj + sizeof(Il2CppObject)</c>（2020–6000 都是对象头之后）。
/// 紧接着的标量 <c>load</c> 才是拆出来的值。类型不靠访问宽度猜：
/// 能走到这次拆箱的边上已经有 <c>obj is T</c>（密封 klass 比较，或
/// <c>(obj as T) != null</c>），而且 T 是标量值类型，才收成 <c>(T)obj</c>。
///
/// 位移必须来自画像，对不上就改走 TypeInfo 形状；两条都对不上才不折。
/// 折完之后，只为这次装箱服务的栈槽 <c>store.unknown</c> 也一并拿掉。
/// </summary>
public static class ValueBoxFolding
{
    public static ValueBoxFoldingResult Apply(
        SemanticMethod method,
        IStaticFieldLookup? layout,
        JumpTableRegistry? jumpTables = null)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (layout is null)
        {
            return new ValueBoxFoldingResult(method, 0);
        }

        var castClass = layout.CastClassDisplacement;

        // would_box_to_non_null(klass, buffer) 和 value_box 的实参顺序一样，
        // 但结果是 bool（tbz w0, #0），不是装出来的对象。先收成空检查，
        // 否则下面会把槽地址当成装箱载荷。
        var folded = 0;
        method = AttachInlineUnboxClass(method, layout.ClassElementClassDisplacement, ref folded);
        method = FoldWouldBoxProbes(method, ref folded);
        method = ForwardSharedSlotPayloads(method, ref folded);
        method = FoldUnboxNullable(method, SingleAssignments(method), ref folded);
        var assignments = SingleAssignments(method);
        var stores = CollectStores(method, assignments, EveryAssignment(method));
        var consumed = new HashSet<int>();
        var valueTypes = EstablishedScalarTypes(method, assignments, layout, jumpTables);
        var addressed = PayloadAddressConsumers(method, assignments);
        var addressLocals = CollectAddressLocals(method);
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
                // 拆箱结果当地址交给指针形参：它是载荷的地址，不是那颗对象（见 PayloadAddressConsumers）。类说不出的原样留着——
                // 留成看得见的残留，不收成 `obj`。
                if (statements[index] is SemanticStatement.Assign { Target: SemanticExpression.Local carrier, Value: var payload } carried
                    && addressed.Contains(carrier.Id))
                {
                    if (PayloadAddress(payload, assignments, layout as IInstanceFieldLookup, method.Method.DeclaringType) is { } address)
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
                                Arguments = Rewrite(raise.Arguments, method, assignments, stores, consumed, castClass, layout, facts, addressLocals, ref folded)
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
        var guarded = FoldElementClassGuard(
            stripped,
            layout.ClassElementClassDisplacement,
            ref folded);
        var cleaned = DeadLocalElimination.DropUnusedPureLoads(guarded);
        return folded == 0 && ReferenceEquals(cleaned, method)
            ? new ValueBoxFoldingResult(method, 0)
            : new ValueBoxFoldingResult(cleaned, folded);
    }

    private static readonly bool TraceBox = Environment.GetEnvironmentVariable("IL2CPP_TRACE_BOX") == "1";

    private static readonly TypeKey BoxedObject = new("mscorlib.dll", "System", "Object");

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
        ref int folded) =>
        statement switch
        {
            SemanticStatement.Assign assign => assign with
            {
                Value = MarkedBox(
                    assign,
                    Rewrite(assign.Value, method, assignments, stores, consumed, castClass, layout, facts, addressLocals, ref folded),
                    method,
                    assignments)
            },
            SemanticStatement.Expression { Value: SemanticExpression.RuntimeIntrinsic { Operation: null } voidCall } expression
                when voidCall.Arguments.Length > 2 || TryRuntimeUnbox(voidCall, assignments, castClass) is null => expression with
            {
                // 顶层空返回语句（结果从未被赋给局部）：il2cpp_value_box 是纯产出值的调用，
                // 带多实参或输出缓冲的顶层 call.unknown（如 runtime_constrained_call、RaiseInvalidCastException）
                // 只改写实参，绝不把调用本身折成装箱；但 2 参且能通过 TryRuntimeUnbox 的拆箱检查仍照常收。
                Value = voidCall with
                {
                    Arguments = Rewrite(voidCall.Arguments, method, assignments, stores, consumed, castClass, layout, facts, addressLocals, ref folded)
                }
            },
            SemanticStatement.Expression expression => expression with
            {
                Value = Rewrite(
                    expression.Value, method, assignments, stores, consumed, castClass, layout, facts, addressLocals, ref folded)
            },
            SemanticStatement.Return { Value: { } value } returned => returned with
            {
                Value = Rewrite(value, method, assignments, stores, consumed, castClass, layout, facts, addressLocals, ref folded)
            },
            SemanticStatement.ConditionalBranch branch => branch with
            {
                Condition = Rewrite(branch.Condition, method, assignments, stores, consumed, castClass, layout, facts, addressLocals, ref folded)
            },
            SemanticStatement.Throw thrown => thrown with
            {
                Value = Rewrite(thrown.Value, method, assignments, stores, consumed, castClass, layout, facts, addressLocals, ref folded)
            },
            SemanticStatement.StoreIntrinsic store => store with
            {
                Arguments = Rewrite(store.Arguments, method, assignments, stores, consumed, castClass, layout, facts, addressLocals, ref folded)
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
        IReadOnlyDictionary<int, SemanticExpression> assignments) =>
        assign is { Target: SemanticExpression.Local carrier, Value: SemanticExpression.RuntimeIntrinsic { Operation: RuntimeOperation.Box } }
        && value is not SemanticExpression.RuntimeIntrinsic { Operation: RuntimeOperation.Box }
        && value.Type is not (TypeConstraint.ManagedReference or TypeConstraint.Unknown)
        && (!assignments.ContainsKey(carrier.Id) || CopiedIntoMerged(carrier.Id, method, assignments))
            ? new SemanticExpression.Unary("box", value, new TypeConstraint.ManagedReference(BoxedObject, value.Evidence), value.Evidence)
            : value;

    private static bool CopiedIntoMerged(int local, SemanticMethod method, IReadOnlyDictionary<int, SemanticExpression> assignments) =>
        method.Blocks.SelectMany(block => block.Statements).Any(statement =>
            statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: SemanticExpression.Local { Id: var source } }
            && source == local
            && !assignments.ContainsKey(target.Id));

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
        ref int folded)
    {
        if (TryBox(expression, method, assignments, stores, consumed, castClass, layout, addressLocals, out var storeWidth) is { } found)
        {
            var boxed = AsBoxedEnum(
                TypedAsBoxed(BooleanBits(FloatingBits(found, expression, assignments, layout), expression, assignments), expression, assignments, layout),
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
                && BoxedScalarFullName(boxCall.Arguments[0], assignments, layout) is { } boxedScalarName)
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
            return boxed is SemanticExpression.Constant { Type: TypeConstraint.Float } floatZero
                && SemanticConstants.TryInt64(floatZero, out var floatBits) && floatBits == 0
                ? new SemanticExpression.Unary(
                    "box",
                    floatZero,
                    new TypeConstraint.ManagedReference(BoxedObject, expression.Evidence),
                    expression.Evidence)
                : boxed is SemanticExpression.Constant zero && SemanticConstants.TryInt64(zero, out var number) && number == 0
                ? new SemanticExpression.Unary(
                    "cast",
                    zero,
                    new TypeConstraint.ManagedReference(BoxedObject, expression.Evidence),
                    expression.Evidence)
                : boxed.Type is TypeConstraint.ManagedValue
                  && ValueTypeAbiLayout.IsTwoRegisterAggregate((layout as IAbiLayoutClassifier)?.TryClassifyValueTypeReturn(boxed.Type))
                    // 标明是装箱：引用位置上的裸两寄存器值只是读了它的第一个寄存器（FirstRegisterWordFolding）。
                    ? new SemanticExpression.Unary(
                        "box",
                        boxed,
                        new TypeConstraint.ManagedReference(BoxedObject, expression.Evidence),
                        expression.Evidence)
                    : boxed;
        }

        if (!IsFieldDataPointerCall(expression, assignments, layout)
            && TryRuntimeUnbox(expression, assignments, castClass) is { } unboxed)
        {
            folded++;
            return unboxed;
        }

        if (TryLoadOfUnbox(expression, assignments, castClass, facts, layout) is { } loaded)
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
                    ? Rewrite(receiver, method, assignments, stores, consumed, castClass, layout, facts, addressLocals, ref folded)
                    : null,
                Arguments = Rewrite(
                    call.Arguments, method, assignments, stores, consumed, castClass, layout, facts, addressLocals, ref folded)
            },
            SemanticExpression.RuntimeIntrinsic intrinsic => intrinsic with
            {
                Arguments = Rewrite(
                    intrinsic.Arguments, method, assignments, stores, consumed, castClass, layout, facts, addressLocals, ref folded)
            },
            SemanticExpression.NewObject created => created with
            {
                Arguments = Rewrite(
                    created.Arguments, method, assignments, stores, consumed, castClass, layout, facts, addressLocals, ref folded)
            },
            SemanticExpression.Binary binary => binary with
            {
                Left = Rewrite(
                    binary.Left, method, assignments, stores, consumed, castClass, layout, facts, addressLocals, ref folded),
                Right = Rewrite(
                    binary.Right, method, assignments, stores, consumed, castClass, layout, facts, addressLocals, ref folded)
            },
            SemanticExpression.Unary unary => unary with
            {
                Operand = Rewrite(
                    unary.Operand, method, assignments, stores, consumed, castClass, layout, facts, addressLocals, ref folded)
            },
            _ => expression
        };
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
                builder[index], method, assignments, stores, consumed, castClass, layout, facts, addressLocals, ref folded);
        }

        return builder.ToImmutable();
    }

    /// <summary>
    /// <c>il2cpp_codegen_would_box_to_non_null(klass, objBuffer)</c>（2021.2–6000 函数体没变）：
    /// 值类型恒为真，可空值类型看 <c>HasValue</c>，引用类型看缓冲里的指针。
    /// 共享泛型把 <c>t is not null</c> 编成这次调用，再用 <c>tbz w0, #0</c> 测返回值。
    /// 实参顺序和 <c>il2cpp_value_box</c> 一样，不能按装箱收成槽地址。
    /// </summary>
    private static SemanticMethod FoldWouldBoxProbes(SemanticMethod method, ref int folded)
    {
        var probes = new Dictionary<int, (SemanticExpression TypeToken, SemanticExpression Buffer)>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is not SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local local,
                    Value: SemanticExpression.RuntimeIntrinsic call
                }
                || !TryWouldBox(call, out var typeToken, out var buffer)
                || probes.ContainsKey(local.Id))
            {
                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local again }
                    && probes.ContainsKey(again.Id))
                {
                    probes.Remove(again.Id);
                }

                continue;
            }

            probes[local.Id] = (typeToken, buffer);
        }

        if (probes.Count == 0)
        {
            return method;
        }

        // x0 在合流处留下的拷贝（`x0#929 = x0#289`，没人读）不算用了探测的结果。
        method = DeadLocalElimination.Apply(method).Method;
        var other = new HashSet<int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.ConditionalBranch branch
                && TryBoolProbe(branch.Condition, out var probed, out _)
                && probes.ContainsKey(probed))
            {
                continue;
            }

            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local defined }
                && probes.ContainsKey(defined.Id))
            {
                NoteOtherLocals(statement, defined.Id, probes, other);
                continue;
            }

            NoteOtherLocals(statement, excluded: null, probes, other);
        }

        foreach (var id in other)
        {
            probes.Remove(id);
        }

        if (probes.Count == 0)
        {
            return method;
        }

        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>();
            var changed = false;
            foreach (var statement in block.Statements)
            {
                if (statement is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local local
                    }
                    && probes.ContainsKey(local.Id))
                {
                    folded++;
                    changed = true;
                    continue;
                }

                if (statement is SemanticStatement.ConditionalBranch branch
                    && TryBoolProbe(branch.Condition, out var probed, out var nullWhenTrue)
                    && probes.TryGetValue(probed, out var probe))
                {
                    statements.Add(branch with
                    {
                        Condition = NullProbe(probe.TypeToken, probe.Buffer, nullWhenTrue, branch.Evidence)
                    });
                    folded++;
                    changed = true;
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

    private static void NoteOtherLocals(
        SemanticStatement statement,
        int? excluded,
        Dictionary<int, (SemanticExpression TypeToken, SemanticExpression Buffer)> probes,
        HashSet<int> other)
    {
        foreach (var expression in SemanticExpressionWalk.All(statement))
        {
            if (expression is SemanticExpression.Local local
                && local.Id != excluded
                && probes.ContainsKey(local.Id))
            {
                other.Add(local.Id);
            }
        }
    }

    private static bool TryWouldBox(
        SemanticExpression.RuntimeIntrinsic call,
        out SemanticExpression typeToken,
        out SemanticExpression buffer)
    {
        typeToken = default!;
        buffer = default!;
        if (call.Name is not ("call.unknown" or "box")
            || call.Operation is not null
            || call.Arguments.Length < 2
            || !IsTypeToken(call.Arguments[0]))
        {
            return false;
        }

        typeToken = call.Arguments[0];
        buffer = call.Arguments[1];
        return true;
    }

    private static bool IsTypeToken(SemanticExpression expression) =>
        expression is SemanticExpression.RuntimeIntrinsic intrinsic
        && (intrinsic.Name.StartsWith("metadata.type", StringComparison.Ordinal)
            || intrinsic.Name.StartsWith("metadata.candidate:", StringComparison.Ordinal)
            || intrinsic.Name is "typeof");

    /// <summary>
    /// 返回值进了 <c>w0</c> 再 <c>tbz/tbnz</c>：<c>(flag &amp; 1) == 0</c> 或直接和 0 比。
    /// <paramref name="nullWhenTrue"/> 为真时，条件成立表示「装出来会是 null」。
    /// </summary>
    private static bool TryBoolProbe(
        SemanticExpression condition,
        out int local,
        out bool nullWhenTrue)
    {
        local = 0;
        nullWhenTrue = false;
        if (condition is not SemanticExpression.Binary { Operator: "==" or "!=" } compare)
        {
            return false;
        }

        if (IsZero(compare.Right) && TryFlag(compare.Left, out local))
        {
            nullWhenTrue = compare.Operator == "==";
            return true;
        }

        if (IsZero(compare.Left) && TryFlag(compare.Right, out local))
        {
            nullWhenTrue = compare.Operator == "==";
            return true;
        }

        return false;
    }

    private static bool TryFlag(SemanticExpression expression, out int local)
    {
        local = 0;
        if (expression is SemanticExpression.Unary { Operator: "truncate" or "cast" } unary)
        {
            expression = unary.Operand;
        }

        if (expression is SemanticExpression.Local direct)
        {
            local = direct.Id;
            return true;
        }

        if (expression is not SemanticExpression.Binary { Operator: "&" } mask)
        {
            return false;
        }

        if (IsOne(mask.Right) && mask.Left is SemanticExpression.Local left)
        {
            local = left.Id;
            return true;
        }

        if (IsOne(mask.Left) && mask.Right is SemanticExpression.Local right)
        {
            local = right.Id;
            return true;
        }

        return false;
    }

    private static bool IsZero(SemanticExpression expression) =>
        expression is SemanticExpression.Constant constant && IsSmallInteger(constant.Value, 0);

    private static bool IsOne(SemanticExpression expression) =>
        expression is SemanticExpression.Constant constant && IsSmallInteger(constant.Value, 1);

    private static bool IsSmallInteger(object? value, int expected) => value switch
    {
        byte number => number == expected,
        sbyte number => number == expected,
        short number => number == expected,
        ushort number => number == expected,
        int number => number == expected,
        uint number => number == expected,
        long number => number == expected,
        ulong number => number == (ulong)expected,
        _ => false
    };

    private static SemanticExpression NullProbe(
        SemanticExpression typeToken,
        SemanticExpression buffer,
        bool nullWhenTrue,
        EvidenceSet evidence)
    {
        // would_box_to_non_null(typeof(T), &val) 对非空值类型（含 0 / Vector3(0,1,2)）恒为 true，
        // 对引用类型 / Nullable<U> / 未约束泛型形参 T 等价于 (object)val != null（绝不能用 load(buf) != 0）。
        var objectType = new TypeConstraint.ManagedReference(BoxedObject, evidence);
        if (typeToken is SemanticExpression.RuntimeIntrinsic token
            && FactDbVirtualDispatchResolver.TryParseTypeUsageName(token.Name, out _, out var fullName)
            && IsKnownNonNullablePrimitive(fullName))
        {
            return new SemanticExpression.Constant(
                !nullWhenTrue,
                new TypeConstraint.Integer(1, Signedness.Unsigned, evidence),
                evidence);
        }

        var loaded = new SemanticExpression.RuntimeIntrinsic(
            "load.unknown",
            [buffer],
            new TypeConstraint.Unknown(evidence),
            evidence);
        var nullConstant = new SemanticExpression.Constant(null, objectType, evidence);
        return new SemanticExpression.Binary(
            nullWhenTrue ? "==" : "!=",
            loaded,
            nullConstant,
            new TypeConstraint.Integer(1, Signedness.Unsigned, evidence),
            evidence);
    }

    private static bool IsKnownNonNullablePrimitive(string fullName) =>
        fullName is "System.Boolean" or "System.Byte" or "System.SByte"
            or "System.Int16" or "System.UInt16" or "System.Char"
            or "System.Int32" or "System.UInt32" or "System.Int64" or "System.UInt64"
            or "System.Single" or "System.Double" or "System.Decimal"
            or "System.IntPtr" or "System.UIntPtr";

    private static SemanticExpression? TryBox(
        SemanticExpression expression,
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        BoxedStores stores,
        HashSet<int> consumed,
        long? castClass,
        IStaticFieldLookup layout,
        IReadOnlySet<int> addressLocals,
        out int storeWidth)
    {
        storeWidth = 0;
        // helper 已经按体认成了别的操作（数组分配、对象分配……）就不是装箱：SZArrayNew(klass, 35) 与 Box(klass, &amp;v) 同形，
        // klass 读不出来时（warplane 的数组类 TypeInfo 槽被 PairIP 加密）下面「载荷是标量」那条会把长度当成装进去的值，
        // `nameEN = new string[35] { … }` 成了 `nameEN = 35`。
        if (expression is not SemanticExpression.RuntimeIntrinsic call
            || !IsBoxLikeName(call.Name)
            || call.Operation is not (null or RuntimeOperation.Box)
            || call.Arguments.Length < 2)
        {
            return null;
        }

        // il2cpp_value_box(Il2CppClass* klass, void* data) 只有两个形参；未定性的 call.unknown 若在第 3 个及以后的实参位置
        // 带着栈帧地址或动态栈分配地址（如 runtime_constrained_call / invoker 的 params 与 retVal 输出缓冲），它绝不是装箱调用。
        if (call.Operation is null && call.Arguments.Length > 2)
        {
            for (var extraIndex = 2; extraIndex < call.Arguments.Length; extraIndex++)
            {
                var extra = Unwrap(call.Arguments[extraIndex], assignments);
                if (IsAddress(extra) || FullySharedValueFolding.IsDynamicStackAllocation(call.Arguments[extraIndex], assignments))
                {
                    return null;
                }
            }
        }

        var typeArgument = Unwrap(call.Arguments[0], assignments);
        var viaCastClass = IsCastClass(typeArgument, assignments, castClass);
        var viaTypeInfo = IsTypeMetadataLoad(typeArgument, assignments, stores.Every);
        var viaResolvedType = IsResolvedValueType(typeArgument, assignments);
        if (!viaCastClass && !viaTypeInfo && !viaResolvedType)
        {
            return null;
        }

        var rawPayload = call.Arguments[1];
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

        if ((viaTypeInfo || viaResolvedType)
            && call.Operation is null or RuntimeOperation.Box
            && SingleFieldValue(typeArgument, rawPayload, assignments, layout as IInstanceFieldLookup) is { } wrapped)
        {
            return wrapped;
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
                        CarrierType(call),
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
                        CarrierType(call),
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
                layout) is { } joined)
        {
            return joined;
        }

        // AArch64 的地址是 64 位：w 寄存器算出来的整数、浮点值都不可能是地址（`level + 1` 不是栈槽地址）；
        // 经整方法地址局部表证实不是地址的 64 位标量整数（如 64 位循环索引 `num2 + 1`）同样不是地址。
        // alloca 开出来的一块（完整泛型共享给 T 开的栈：`base - ((size + 15) & ~15)`）也是地址，装进去的是那块里的值。
        var nonAddressScalar = IsProvablyNonAddressScalar(rawPayload, assignments, addressLocals, stores.Every);
        var payloadIsAddress = !nonAddressScalar && !IsNarrowValue(rawPayload) && !IsNarrowValue(payload)
            && (IsAddress(payload)
                || AddressDefinitions(rawPayload, payload, assignments, stores.Every)
                || FullySharedValueFolding.IsDynamicStackAllocation(rawPayload, assignments));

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

        // Box 只从数据指针处拷 sizeof(T) 个字节。载荷却是另一种更宽的值类型（ldp 的首 lane 按约定收成了整颗元素）：
        // 装进去的是它偏移 0 处恰好那么宽、同为浮点 / 整数的那个字段。
        if ((viaTypeInfo || viaResolvedType)
            && !payloadIsAddress
            && LeadingFieldOfWiderValue(typeArgument, rawPayload, payload, assignments, method, layout as IInstanceFieldLookup) is { } leading)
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
        IStaticFieldLookup layout)
    {
        if (boxed is not SemanticExpression.Unary { Operator: "float_convert" or "int_convert" or "uint_convert" or "sign_extend" or "zero_extend" or "truncate" } conversion
            || conversion.Type is TypeConstraint.Integer or TypeConstraint.Float or TypeConstraint.Enum
            || box is not SemanticExpression.RuntimeIntrinsic { Arguments.Length: >= 1 } call
            || BoxedScalarType(Unwrap(call.Arguments[0], assignments), assignments, layout, call.Evidence) is not { } scalar
            || PrimitiveValueFieldFolding.PrimitiveConstraint(scalar) is not { } primitive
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
        IStaticFieldLookup layout)
    {
        if (boxed is not SemanticExpression.Constant { Value: not (float or double) } constant
            || !SemanticConstants.TryInt64(constant, out var bits)
            || box is not SemanticExpression.RuntimeIntrinsic { Arguments.Length: >= 1 } call)
        {
            return boxed;
        }

        var klass = Unwrap(call.Arguments[0], assignments);
        var name = BoxedScalarType(klass, assignments, layout, call.Evidence) is TypeConstraint.ManagedValue { Type: { Namespace: "System" } defaults }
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
            || call.Operation is not (null or RuntimeOperation.Unbox)
            || call.Arguments.Length < 2)
        {
            return null;
        }

        var klass = Unwrap(call.Arguments[1], assignments);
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
            && TypeKey.SameDefinition(held, unboxed)
                ? call.Arguments[0]
                : RegisterLanes.ObjectWord(call.Arguments[0], call.Evidence);
    }

    private static SemanticExpression? TryLoadOfUnbox(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        long? castClass,
        IReadOnlyDictionary<string, TypeKey> facts,
        IStaticFieldLookup layout)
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
        var isUnbox = TryRuntimeUnbox(inner, assignments, castClass) is not null
            || inner is SemanticExpression.RuntimeIntrinsic { Operation: RuntimeOperation.Unbox };
        if (!isUnbox
            || inner is not SemanticExpression.RuntimeIntrinsic { Arguments: [var obj, ..] } unbox
            || IsAddress(Unwrap(obj, assignments))
            || IsTypeMetadataLoad(Unwrap(obj, assignments), assignments))
        {
            return null;
        }

        var literal = unbox.Arguments.Length >= 2 ? LiteralClass(unbox.Arguments[1], assignments) : null;
        if ((literal ?? (Identity(obj, assignments) is { } key && facts.TryGetValue(key, out var proven) ? proven : null)) is not { } type)
        {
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
                    TypeConstraint.ManagedReference or TypeConstraint.NativePointer => 8,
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
        if (Unwrap(typeArgument, assignments) is not SemanticExpression.RuntimeIntrinsic literal
            || !FactDbVirtualDispatchResolver.TryParseTypeUsageName(literal.Name, out var assembly, out var fullName)
            || FactDbVirtualDispatchResolver.TypeKeyFromFullName(assembly, fullName) is not { } type)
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
        TypeKey context)
    {
        if (value is not SemanticExpression.RuntimeIntrinsic { Operation: RuntimeOperation.Unbox, Arguments: [var obj, var klass] } unbox
            || LiteralClass(klass, assignments) is not { } type
            || NullableClass(klass, assignments) is not null)
        {
            return null;
        }

        var evidence = unbox.Evidence;
        if (kinds?.IsValueType(type, context) == false)
        {
            var raw = new TypeKey("mscorlib.dll", "System", "Byte");
            var box = new TypeKey("mscorlib.dll", "System.Runtime.CompilerServices", "StrongBox`1", [raw]);
            var first = new TypeConstraint.Integer(8, Signedness.Unsigned, evidence);
            var header = new SemanticExpression.Call(
                new MethodKey(UnsafeHelpers, "As", GenericArity: 1, GenericArguments: [box]),
                "Unsafe.As",
                null,
                [new SemanticExpression.Unary("cast", obj, new TypeConstraint.ManagedReference(type, evidence), evidence)],
                CallDispatch.Direct,
                new TypeConstraint.ManagedReference(box, evidence),
                evidence,
                [new TypeConstraint.ManagedReference(BoxedObject, evidence)])
            {
                GenericArgumentsProven = true
            };
            return new SemanticExpression.Call(
                new MethodKey(UnsafeHelpers, "AsPointer", GenericArity: 1, GenericArguments: [raw]),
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
            new MethodKey(UnsafeHelpers, "Unbox", GenericArity: 1, GenericArguments: [type]),
            "Unsafe.Unbox",
            null,
            [obj],
            CallDispatch.Direct,
            managed,
            evidence,
            [new TypeConstraint.ManagedReference(BoxedObject, evidence)])
        {
            GenericArgumentsProven = true
        };
        return new SemanticExpression.Call(
            new MethodKey(UnsafeHelpers, "AsPointer", GenericArity: 1, GenericArguments: [type]),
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
    {
        if (Unwrap(klass, assignments) is not SemanticExpression.RuntimeIntrinsic literal
            || !FactDbVirtualDispatchResolver.TryParseTypeUsageName(literal.Name, out var assembly, out var fullName))
        {
            return null;
        }

        return literal.Type is TypeConstraint.ManagedReference { Type: { } type }
            ? type
            : FactDbVirtualDispatchResolver.TypeKeyFromFullName(assembly, fullName);
    }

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
    private static SemanticMethod AttachInlineUnboxClass(SemanticMethod method, long? elementClass, ref int folded)
    {
        if (elementClass is not { } offset)
        {
            return method;
        }

        var assignments = SingleAssignments(method);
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
    private static SemanticMethod FoldUnboxNullable(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        ref int folded)
    {
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var statements = block.Statements;
            for (var index = 0; index < statements.Length; index++)
            {
                if (statements[index] is not SemanticStatement.Expression
                    {
                        Value: SemanticExpression.RuntimeIntrinsic { Arguments: [var obj, var klass, var storage, ..] } call
                    } expression
                    || !IsBoxLikeName(call.Name)
                    || call.Operation is RuntimeOperation.IsInst or RuntimeOperation.CastClass or RuntimeOperation.Box
                    || NullableClass(klass, assignments) is not { } nullable
                    || Unwrap(obj, assignments) is SemanticExpression.Constant
                    || IsTypeMetadataLoad(Unwrap(obj, assignments), assignments)
                    || Unwrap(storage, assignments) is SemanticExpression.Constant
                    || IsTypeMetadataLoad(Unwrap(storage, assignments), assignments))
                {
                    continue;
                }

                var evidence = expression.Evidence;
                statements = statements.SetItem(index, new SemanticStatement.StoreIntrinsic(
                    "store.compound",
                    [
                        new SemanticExpression.Unary("cast", obj, new TypeConstraint.ManagedValue(nullable, evidence), evidence),
                        storage,
                        new SemanticExpression.Constant(0L, new TypeConstraint.Integer(64, Signedness.Signed, evidence), evidence)
                    ],
                    evidence));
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
        LiteralClass(klass, assignments) is { Namespace: "System", Name: "Nullable`1" or "Nullable", GenericArguments: [_] } nullable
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
                if (statement is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local { Id: var id },
                        Value: SemanticExpression.RuntimeIntrinsic { Operation: RuntimeOperation.Unbox } unbox
                    }
                    && (unbox.Arguments.Length <= 1 || foldedUnboxLocals.Contains(id))
                    && !reads.Contains(id))
                {
                    folded++;
                    changed = true;
                    continue;
                }

                if (statement is SemanticStatement.Expression
                    {
                        Value: SemanticExpression.RuntimeIntrinsic { Operation: RuntimeOperation.Unbox, Arguments.Length: <= 1 }
                    })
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
                        || box.Arguments.Length < 2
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
        IStaticFieldLookup layout)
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

        var carrierType = BoxedScalarType(typeArgument, assignments, layout, call.Evidence)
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
        IReadOnlyDictionary<int, ImmutableArray<SemanticExpression>> every)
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
        return definitions.All(definition => IsAddress(Unwrap(definition, assignments)) || Analyst.AddressForm.Of(definition, assignments).IsFrame);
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
        EvidenceSet evidence)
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
                new TypeKey("mscorlib.dll", "System", "Boolean"),
                evidence);
        }

        return null;
    }

    private static string? BoxedScalarFullName(
        SemanticExpression typeArgument,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IStaticFieldLookup layout)
    {
        if (BoxedScalarType(typeArgument, assignments, layout, typeArgument.Evidence)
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
        IInstanceFieldLookup? lookup)
    {
        if (lookup is null
            || Unwrap(typeArgument, assignments) is not SemanticExpression.RuntimeIntrinsic
            {
                Type: TypeConstraint.ManagedReference { Type: { Namespace: "System" } boxed }
            }
            || ScalarBytes(boxed.Name) is not { } size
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

        var matchesBoxed = klass.Type is TypeConstraint.ManagedReference { Type: { } boxed }
            && TypeKey.SameDefinition(candidate, boxed)
            || FactDbVirtualDispatchResolver.TryParseTypeUsageName(klass.Name, out _, out var usage)
                && string.Equals(usage, candidate.Definition.FullName, StringComparison.Ordinal);
        if (!matchesBoxed)
        {
            return null;
        }

        return lookup.FindInstanceField(candidate, 0, method.Method.DeclaringType) is { } first
            && string.Equals(first.Key.Name, fieldKey.Name, StringComparison.Ordinal)
                ? owner
                : null;
    }

    private static bool IsValueOfBoxedType(
        SemanticExpression typeArgument,
        SemanticExpression rawPayload,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IInstanceFieldLookup? lookup) =>
        // 构造出来的那颗值（寄存器里按位拼的小结构体，RegisterValueConstructionFolding 写成了 `new Vector2Int(x, y)` / `default(T)`）
        // 以及拆箱得到的托管值转换（`(BigInteger)value` 再交回 `il2cpp_value_box` 给 `WriteValue(object)`）同样就是装进去的值。
        rawPayload is SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Field or SemanticExpression.NewObject
            or SemanticExpression.Unary { Operator: "cast" }
            or SemanticExpression.RuntimeIntrinsic { Name: "Default", Arguments.Length: 0 }
        && rawPayload.Type is TypeConstraint.ManagedValue { Type: { } value }
        && Unwrap(typeArgument, assignments) is SemanticExpression.RuntimeIntrinsic
        {
            Type: TypeConstraint.ManagedReference { Type: { } boxed }
        } klass
        && (TypeKey.SameDefinition(value, boxed)
            || IsSharedEnumOf(value, boxed, lookup)
            // `metadata.type:T` 在 typeof 语义下定成了 System.Type：按名字里的 T 比。
            || FactDbVirtualDispatchResolver.TryParseTypeUsageName(klass.Name, out _, out var usage)
                && string.Equals(usage, value.Definition.FullName, StringComparison.Ordinal));

    /// <summary>这一次 <c>Box(klass, 值)</c> 装的就是这颗值时给出它；不是时为 null。</summary>
    internal static SemanticExpression? RecoveredPayload(
        SemanticExpression expression,
        TypeKey? context,
        IInstanceFieldLookup? lookup,
        IReadOnlyDictionary<int, SemanticExpression>? assignments = null,
        IReadOnlySet<int>? addressLocals = null)
    {
        if (expression is not SemanticExpression.RuntimeIntrinsic { Operation: RuntimeOperation.Box, Arguments: [var klass, var payload, ..] } call
            || !IsBoxLikeName(call.Name))
        {
            return null;
        }

        var map = assignments ?? new Dictionary<int, SemanticExpression>();
        // 结构体的地址就是它首字段（偏移 0）的地址：槽定成了外层那颗值（`ValueTuple<Range, bool, bool>`）时，装箱的是首字段。
        for (var depth = 0; depth < 3 && !IsValueOfBoxedType(klass, payload, map, lookup); depth++)
        {
            if (lookup is null
                || payload is not (SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Field)
                || payload.Type is not TypeConstraint.ManagedValue { Type: var outer }
                || lookup.ValueTypeInstanceFields(outer, context)?.FirstOrDefault(field => field.Offset == 0) is not
                    { Type: TypeConstraint.ManagedValue } first)
            {
                break;
            }

            payload = new SemanticExpression.Field(first.Key, payload, false, first.Type, payload.Evidence);
        }

        if (IsValueOfBoxedType(klass, payload, map, lookup))
        {
            return payload;
        }

        // 基元装箱（`il2cpp_value_box(typeof(Int32), &slot)`）：经帧槽转发或描出数组读（BoundHelperFolding）还原后，
        // 载荷本身（或其单赋值定义，如 `arr[i]`）已具有与装箱类型精确匹配的基元类型。
        if (IsPrimitiveOfBoxedType(klass, payload, map))
        {
            return payload;
        }

        // ARM64 64 位寄存器承载的循环计数器 / 标量整数（i64:Unknown，如 `index + 1`）经帧槽转发进入 `box(typeof(Int32), val)`：
        // 只有明确证明它不是帧/对象地址时，才按装箱基元类型收窄回 `(int)val`，防止把未转发的原始 `&slot` 误当成整数装箱。
        if (TryCoerceWideScalarPrimitive(klass, payload, map, addressLocals) is { } narrowed)
        {
            return narrowed;
        }

        return null;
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
        IReadOnlySet<int>? addressLocals)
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
            "UInt16" or "Char" => new TypeConstraint.Integer(16, Signedness.Unsigned, evidence),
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
            || !IsProvablyNonAddressScalar(rawPayload, assignments, addressLocals))
        {
            return null;
        }

        if (rawPayload.Type is TypeConstraint.Integer srcInt
            && targetType is TypeConstraint.Integer dstInt
            && srcInt.Width == dstInt.Width
            && srcInt.Signedness == dstInt.Signedness)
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
        IReadOnlyDictionary<int, ImmutableArray<SemanticExpression>>? everyAssignment = null)
    {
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
                case SemanticExpression.Local local:
                    if (local.PreferredName is "sp"
                        || (local.PreferredName is "x29" && addressLocals is null)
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

    /// <summary>收集整方法中任何可能持有栈帧/对象/内部指针的局部集合（用于区分标量整数与未转发的 i64 地址）。</summary>
    internal static HashSet<int> CollectAddressLocals(SemanticMethod method)
    {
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
                if (target.PreferredName is "sp"
                    || target.Type is TypeConstraint.ManagedReference or TypeConstraint.ManagedByRef or TypeConstraint.ManagedValue or TypeConstraint.NativePointer
                    || Analysis.Origins.OriginScope.Current is { } facts
                        && Analysis.Origins.OriginScope.FormOf(value) is { } form
                        && IsDefiniteAddressKind(facts.Classify(form).Kind)
                    || LooksDirectlyAddressLike(value, assignedIds))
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
        static bool LooksDirectlyAddressLike(SemanticExpression expr, HashSet<int> assignedIds) =>
            SemanticExpressionWalk.All(expr).Any(node => node switch
            {
                SemanticExpression.Local { PreferredName: "sp" } => true,
                SemanticExpression.Local { PreferredName: "x29", Id: var fpId } when !assignedIds.Contains(fpId) => true,
                SemanticExpression.Parameter p when ByRefParameterAccessFolding.IsByRef(p) => true,
                SemanticExpression.RuntimeIntrinsic
                {
                    Name: "ptr.add" or "ptr.subtract" or "frame.slot" or "unknown"
                        or WritebackFolding.AddressWriteback or WritebackFolding.StoreWriteback
                } => true,
                SemanticExpression.RuntimeIntrinsic { Operation: RuntimeOperation.Unbox } => true,
                _ => node.Type is TypeConstraint.ManagedReference or TypeConstraint.ManagedByRef or TypeConstraint.ManagedValue or TypeConstraint.NativePointer
            });
    }

    private static bool IsPrimitiveOfBoxedType(
        SemanticExpression typeArgument,
        SemanticExpression rawPayload,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        var boxedName = BoxedSystemPrimitiveName(typeArgument, assignments);
        if (boxedName is null)
        {
            return false;
        }

        var unwrapped = Unwrap(rawPayload, assignments);
        var payloadType = unwrapped.Type;
        if (payloadType is TypeConstraint.Unknown
            && unwrapped is SemanticExpression.ArrayElement element
            && ManagedArrayType.TryElement(element.Array.Type, out var elemType))
        {
            payloadType = elemType;
        }

        return boxedName switch
        {
            "Boolean" => payloadType is TypeConstraint.Integer { Width: 1 },
            "SByte" => payloadType is TypeConstraint.Integer { Width: 8, Signedness: Signedness.Signed },
            "Byte" => payloadType is TypeConstraint.Integer { Width: 8, Signedness: Signedness.Unsigned or Signedness.Unknown },
            "Int16" => payloadType is TypeConstraint.Integer { Width: 16, Signedness: Signedness.Signed },
            "UInt16" or "Char" => payloadType is TypeConstraint.Integer { Width: 16, Signedness: Signedness.Unsigned or Signedness.Unknown },
            "Int32" => payloadType is TypeConstraint.Integer { Width: 32, Signedness: Signedness.Signed or Signedness.Unknown },
            "UInt32" => payloadType is TypeConstraint.Integer { Width: 32, Signedness: Signedness.Unsigned },
            "Int64" => payloadType is TypeConstraint.Integer { Width: 64, Signedness: Signedness.Signed },
            "UInt64" => payloadType is TypeConstraint.Integer { Width: 64, Signedness: Signedness.Unsigned },
            "Single" => payloadType is TypeConstraint.Float { Width: 32 },
            "Double" => payloadType is TypeConstraint.Float { Width: 64 },
            _ => false
        };
    }

    /// <summary>
    /// <c>Box(klass, &amp;t)</c> 的 &amp;t 要到帧槽恢复之后才变成值类型局部 t 本身，那时前面几轮装箱折叠早跑完了：
    /// 帧槽恢复之后再看一遍，载荷是那颗装箱类型的值（局部 / 形参 / 字段）就是它（传给 object 形参即隐式装箱）。
    /// sanandreas WorldSystem 与 game_2 HeseriKit 的 <c>string.Format("{0}", 枚举 / 结构体)</c>。
    /// </summary>
    public static ValueBoxFoldingResult FoldRecoveredPayloads(SemanticMethod method, IInstanceFieldLookup? lookup)
    {
        ArgumentNullException.ThrowIfNull(method);
        var assignments = SingleAssignments(method);
        var addressLocals = CollectAddressLocals(method);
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
                    if (RecoveredPayload(expression, method.Method.DeclaringType, lookup, assignments, addressLocals) is not { } payload)
                    {
                        return expression;
                    }

                    folded++;
                    return payload.Type is TypeConstraint.Integer or TypeConstraint.Float or TypeConstraint.Unknown
                        || (payload.Type is TypeConstraint.ManagedValue
                            && ValueTypeAbiLayout.IsTwoRegisterAggregate((lookup as IAbiLayoutClassifier)?.TryClassifyValueTypeReturn(payload.Type)))
                        ? new SemanticExpression.Unary(
                            "box",
                            payload,
                            new TypeConstraint.ManagedReference(BoxedObject, expression.Evidence),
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

        return folded == 0
            ? new ValueBoxFoldingResult(method, 0)
            : new ValueBoxFoldingResult(SemanticReachability.KeepReachable(method, rewritten), folded);
    }

    /// <summary>
    /// 只有一个实例字段的值类型（<c>struct ArrayWrapper&lt;T&gt; { T[] array; }</c>）：帧槽恢复常把这颗值收成它唯一的字段（槽里那 8 字节就是字段），
    /// Box 的载荷于是是字段的值，装进去的是以它为字段的那颗值。载荷得是值本身（局部 / 形参 / 字段读），字段与载荷都是引用、或同一个值类型——
    /// 不是槽地址（那是整数 / 指针）。sanandreas SyncedBag.SetStringArray 的 <c>JsonUtility.ToJson(new ArrayWrapper&lt;string&gt; { array = array })</c>
    /// （构造内联成 <c>str x21, [sp, #8]</c> 加一次写屏障），以前写成 <c>call.unknown(typeof(ArrayWrapper), array)</c>。
    /// </summary>
    private static SemanticExpression? SingleFieldValue(
        SemanticExpression typeArgument,
        SemanticExpression rawPayload,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IInstanceFieldLookup? lookup)
    {
        if (lookup is null
            || rawPayload is not (SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Field)
            || Unwrap(typeArgument, assignments) is not SemanticExpression.RuntimeIntrinsic
            {
                Type: TypeConstraint.ManagedReference { Type: { } boxed }
            }
            || lookup.IsValueType(boxed) != true
            || lookup.ValueTypeInstanceFields(boxed) is not [var field]
            || !(field.Type is TypeConstraint.ManagedReference && rawPayload.Type is TypeConstraint.ManagedReference
                || field.Type is TypeConstraint.ManagedValue { Type: var fieldValue }
                    && rawPayload.Type is TypeConstraint.ManagedValue { Type: var payloadValue }
                    && TypeKey.SameDefinition(fieldValue, payloadValue)))
        {
            return null;
        }

        var evidence = rawPayload.Evidence;
        return new SemanticExpression.NewObject(boxed, [rawPayload], new TypeConstraint.ManagedValue(boxed, evidence), evidence, [field.Type])
        {
            Members = [field.Key]
        };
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

    private static int? ScalarBytes(string name) => name switch
    {
        "Boolean" or "Byte" or "SByte" => 1,
        "Char" or "Int16" or "UInt16" => 2,
        "Int32" or "UInt32" or "Single" => 4,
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
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is not SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local local
                } assign)
            {
                continue;
            }

            counts[local.Id] = counts.GetValueOrDefault(local.Id) + 1;
            values[local.Id] = assign.Value;
        }

        // 与 SemanticDefinitions 同样的两条：交给 ref / out 形参的局部（`object value = null; TryGetValue(key, out value)`
        // 之后 value 是被调方写的，不是那次清零）、按部分写过的值类型局部，那一次赋值都不是它的值。
        var excluded = SemanticDefinitions.ByRefArguments(method);
        excluded.UnionWith(SemanticDefinitions.PartiallyWritten(method));
        return values
            .Where(entry => counts[entry.Key] == 1 && !excluded.Contains(entry.Key))
            .ToDictionary(entry => entry.Key, entry => entry.Value);
    }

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
    private static TypeConstraint CarrierType(SemanticExpression.RuntimeIntrinsic call) =>
        new TypeConstraint.ManagedReference(BoxedObject, call.Evidence);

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

        var addressed = AddressValueUses(method, assignments).Keys;
        var live = LiveSlotLocals(method, consumed, addressed);
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var kept = block.Statements
                .Where(statement => !IsConsumedBoxingStore(statement, consumed, live, stores, assignments, addressed))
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
        IReadOnlySet<SlotKey>? addressed = null)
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
            && !(addressed is not null && TrySlotKey(StoreAddress(store), out var written) && addressed.Contains(written)))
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

    private static HashSet<int> LiveSlotLocals(SemanticMethod method, IReadOnlySet<int> consumed, IReadOnlySet<SlotKey>? addressed = null)
    {
        var live = new HashSet<int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (IsConsumedBoxingStore(statement, consumed, live, addressed: addressed))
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

        var assignments = SingleAssignments(method);
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            if (block.Statements.Length == 0
                || block.Statements[^1] is not SemanticStatement.ConditionalBranch branch
                || !IsElementClassCompare(branch.Condition, assignments, offset)
                || !TryThrowVersusFallthrough(
                    method,
                    branch.TrueBlock,
                    branch.FalseBlock,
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

    private static bool TryThrowVersusFallthrough(
        SemanticMethod method,
        int trueBlock,
        int falseBlock,
        out int success)
    {
        success = 0;
        var trueThrows = IsThrowBlock(method, trueBlock);
        var falseThrows = IsThrowBlock(method, falseBlock);
        if (trueThrows == falseThrows)
        {
            return false;
        }

        success = trueThrows ? falseBlock : trueBlock;
        return true;
    }

    private static bool IsThrowBlock(SemanticMethod method, int blockId)
    {
        var block = method.Blocks.FirstOrDefault(item => item.Id == blockId);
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
        long offset)
    {
        var current = Unwrap(condition, assignments);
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
        // obj->klass 已被前置 `obj is T` 折成同一类型令牌 K 时，退化为恒假自比较 `K->element_class != K->element_class`。
        return leftType != rightType
            || (leftType && rightType && SemanticDefinitions.StructurallyEqual(left, right));
    }

    private static bool TryElementClassBasis(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        long offset,
        out SemanticExpression basis)
    {
        basis = null!;
        var current = Unwrap(expression, assignments);
        if (current is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown" or "load.compound",
                Arguments.Length: >= 2
            } load
            || !IsOffset(load.Arguments[1], offset))
        {
            return false;
        }

        basis = Unwrap(load.Arguments[0], assignments);
        if (IsTypeMetadataLoad(basis, assignments) || IsResolvedValueType(basis, assignments))
        {
            return true;
        }

        // obj->klass：load(obj) 或 load(obj, 0)
        if (basis is SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown" or "load.compound"
            } klass)
        {
            if (klass.Arguments.Length == 1)
            {
                basis = Unwrap(klass.Arguments[0], assignments);
                return true;
            }

            if (klass.Arguments.Length >= 2 && IsOffset(klass.Arguments[1], 0))
            {
                basis = Unwrap(klass.Arguments[0], assignments);
                return true;
            }
        }

        return true;
    }

    private static IEnumerable<SemanticExpression> Roots(SemanticStatement statement) =>
        statement switch
        {
            SemanticStatement.Assign assign => Wrap(assign.Value).Concat(
                assign.Target is SemanticExpression.Local ? [] : Wrap(assign.Target)),
            SemanticStatement.Expression expression => Wrap(expression.Value),
            SemanticStatement.Return { Value: { } value } => Wrap(value),
            SemanticStatement.Throw thrown => Wrap(thrown.Value),
            SemanticStatement.ConditionalBranch branch => Wrap(branch.Condition),
            SemanticStatement.StoreIntrinsic store => store.Arguments,
            _ => []
        };

    /// <summary>直接子表达式：与 <see cref="SemanticExpressionWalk.Children"/> 同一份清单（自己列一份时漏了数组各维长度、初始化器、二维下标、await，那里读的栈格会被当成没人读），lambda 体除外。</summary>
    private static IEnumerable<SemanticExpression> Children(SemanticExpression expression) =>
        // lambda 体是另一个方法里执行的，不算宿主这一句的读写。
        expression is SemanticExpression.Lambda ? [] : SemanticExpressionWalk.Children(expression);

    private static IEnumerable<SemanticExpression> Wrap(params SemanticExpression?[] items) =>
        items.Where(item => item is not null)!;
}
