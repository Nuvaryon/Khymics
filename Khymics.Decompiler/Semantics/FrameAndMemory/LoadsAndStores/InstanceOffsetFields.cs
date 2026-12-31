using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 按「对象 + 常量位移」找回实例字段。位移落在 HFA 内部时收成
/// <c>this.boundsCenter.z</c>，而不是留下 <c>load.unknown(this, 72)</c>。
///
/// AAPCS64 对 <c>Vector3</c> 是 <c>stp s0, s1</c> 再 <c>str s2</c>：整段字段
/// 对上之后，+4/+8 就是按布局顺序的第 1/2 个浮点分量。分量名来自值类型自己的
/// 字段表，不绑某个脚本。
/// </summary>
internal static class InstanceOffsetFields
{
    public const int Float32Stride = 4;

    /// <summary>
    /// AAPCS64 把相邻同宽整数收进 <c>ldp w,w</c> / <c>ldr q</c> 时的字节步长。
    /// <c>bool</c> 在 il2cpp 里是 1 字节；<c>int</c> 是 4。宽度对不上就不配对。
    /// </summary>
    public static int IntegerByteStride(int widthBits) =>
        widthBits <= 8 ? 1 : widthBits / 8;
    public const int MaxHfaComponents = 4;
    public const int ObjectHeader = 16;

    /// <summary>
    /// 栈上值类型局部有时带着假 <c>Il2CppObject</c> 头：<c>memcpy</c> 从 +16 开始抄，
    /// 字段写却是 <c>store(v, slot, 16)</c> 这种装箱位移。元数据表按未装箱查。
    ///
    /// 判据都不绑某个脚本：
    /// 1. 偏移 16 上写下托管引用（装箱后第一字段）——第一趟还看得见这条 store，
    ///    这是装箱布局的硬证据。打包整数不是头：未装箱槽上 @16 常是两颗 float；
    /// 2. 值类型含托管引用时先假设装箱（后一趟 <c>store @16</c> 已经收成字段写，
    ///    只剩 <c>@44</c> 那种尾巴，仍要按 -16 查）；
    /// 3. 但 codegen 里栈上局部就是未装箱的 <c>T</c>（il2cpp <c>Class::HasReferences</c>
    ///    只给 GC / 数组装箱用）。剩余 store 对未装箱字段表的命中多于装箱表时，
    ///    从集合里拿掉——否则含引用结构体的 <c>Normal</c>@32 会被减成 Point 内部。
    /// </summary>
    public static HashSet<int> BoxedStackLocals(
        SemanticMethod method,
        IInstanceFieldLookup? lookup = null,
        TypeKey? context = null,
        int objectHeader = ObjectHeader)
    {
        var boxed = new HashSet<int>();
        var headerEvidence = new HashSet<int>();
        var stores = new List<(int Id, TypeKey Type, long Offset)>();
        var fieldWrites = new List<(int Id, FieldKey Key)>();
        var producedUnboxed = new HashSet<int>();
        var producedElsewhere = new HashSet<int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            // 局部的定义本身就说明它是不是装箱的：调用按值返回的结构体、new T()、
            // default、从字段 / 数组元素抄出来的整颗值都是未装箱的 T；只有从内存读出的
            // 指针（load.unknown）、装箱 helper 才可能是带头的对象。
            if (statement is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local defined,
                    Value: var produced
                }
                && defined.Type is TypeConstraint.ManagedValue)
            {
                (IsUnboxedProducer(produced) ? producedUnboxed : producedElsewhere).Add(defined.Id);
            }

            // 经 sret 写进局部的结构体返回值（`list.GetEnumerator()` 的枚举器）：调用没有结果局部，
            // 结构体写在 StructureReturn 指的局部里，那也是一颗未装箱的 T。
            if (statement is SemanticStatement.Expression
                {
                    Value: SemanticExpression.Call { StructureReturn: SemanticExpression.Local buffer }
                }
                && buffer.Type is TypeConstraint.ManagedValue)
            {
                producedUnboxed.Add(buffer.Id);
            }

            // 按值返回的值类型局部（本方法的 sret 缓冲 `return t`）：装箱对象只能按引用返回，返回的这颗就是未装箱的 T。
            // MercuryAPI.CreateDefaultGameInfoParameters 往 sret 里逐字段写 17 个字段：@16 是字符串，类型又含引用，按装箱查之后每个字段都错位 16 字节。
            if (statement is SemanticStatement.Return { Value: { } returnedValue }
                && ReturnedValueLocal(returnedValue) is { } returned)
            {
                producedUnboxed.Add(returned.Id);
            }

            // 直接当值类型实例方法接收者用的局部（`enumerator.MoveNext()` / `.Dispose()`）：il2cpp 给结构体方法传的
            // this 是未装箱数据的地址，装箱对象得先 +头 才能当 this，那一步在 IR 里是看得见的 ptr.add。
            // 局部本身就是 this，它就是栈上那颗未装箱的 T。
            foreach (var expression in SemanticExpressionWalk.All(statement))
            {
                if (expression is SemanticExpression.Call
                    {
                        Receiver: SemanticExpression.Local { Type: TypeConstraint.ManagedValue } receiver
                    })
                {
                    producedUnboxed.Add(receiver.Id);
                }

                // 按值交给调用的实参（`RegisterCommand(info)`：帧上那颗恢复出来的局部）也一样：要的是这颗值，不是对象。
                // 以前只剩 @24 那条写时按「含引用先当装箱」减 16，落到了 @8 的字段上（sa CoreCommands.Start：CommandInfo 的尾巴写进了 description）。
                if (expression is SemanticExpression.Call { Arguments: var arguments })
                {
                    producedUnboxed.UnionWith(arguments
                        .OfType<SemanticExpression.Local>()
                        .Where(argument => argument.Type is TypeConstraint.ManagedValue)
                        .Select(argument => argument.Id));
                }
            }

            if (TryStackLocalStore(statement, out var stored, out var offset, out var value)
                && ValueTypeKey(stored.Type) is { } storedType)
            {
                stores.Add((stored.Id, storedType, offset));
                // 装箱头后面第一字段才是托管引用。未装箱槽上 @16 常是两颗
                // float 打成的 ulong（Point.z 和 Velocity.x），不是 Il2CppObject。
                // 未装箱布局在 @16 本来就有字段（可以在嵌套的值类型字段里，状态机结构体的 builder 就是）时，
                // 这次写按未装箱解释得通，不算硬证据，留给下面按命中数判。清零（stp xzr / q0）尤其常见。
                if (offset == objectHeader
                    && IsBoxedHeaderWrite(value)
                    && (stored.Type is TypeConstraint.ManagedValue
                        || lookup?.FindInstanceField(storedType, 0, context) is not null)
                    && !(lookup is not null && UnboxedFieldAt(storedType, objectHeader, lookup, context)))
                {
                    boxed.Add(stored.Id);
                    headerEvidence.Add(stored.Id);
                }
            }

            if (statement is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Field
                    {
                        Receiver: SemanticExpression.Local fieldLocal
                    } field
                })
            {
                fieldWrites.Add((fieldLocal.Id, field.Key));
            }

            foreach (var expression in SemanticExpressionWalk.All(statement))
            {
                if (expression is SemanticExpression.Local local
                    && local.Type is TypeConstraint.ManagedValue { Type: { } type }
                    && HasManagedReferences(type, lookup, context)
                    // 方法自己这个值类型的局部是 this 的视图（状态机结构体）：il2cpp 给结构体方法传的 this 是未装箱数据的地址。
                    && !(context is { } declaring && TypeKey.SameDefinition(type, declaring)))
                {
                    boxed.Add(local.Id);
                }

                // 读和写一样说明位移是按哪张表算的。
                if (expression is SemanticExpression.RuntimeIntrinsic { Name: var name, Arguments: [SemanticExpression.Local read, var position, ..] }
                    && name.StartsWith("load.", StringComparison.Ordinal)
                    && read.Type is TypeConstraint.ManagedValue { Type: { } readType }
                    && SemanticConstants.TryInt64(position, out var readOffset))
                {
                    stores.Add((read.Id, readType, readOffset));
                }
            }
        }

        // 定义全是未装箱来源、又没有 @16 写引用这种硬证据的局部，不按装箱查。
        foreach (var id in producedUnboxed)
        {
            if (!producedElsewhere.Contains(id) && !headerEvidence.Contains(id))
            {
                boxed.Remove(id);
            }
        }

        if (lookup is not null)
        {
            foreach (var group in stores.GroupBy(store => store.Id))
            {
                if (!boxed.Contains(group.Key) || headerEvidence.Contains(group.Key))
                {
                    continue;
                }

                var type = group.First().Type;
                var unboxedHits = 0;
                var boxedHits = 0;
                foreach (var store in group)
                {
                    if (lookup.FindInstanceField(type, store.Offset, context) is not null)
                    {
                        unboxedHits++;
                    }

                    if (store.Offset >= objectHeader
                        && lookup.FindInstanceField(
                            type,
                            store.Offset - objectHeader,
                            context) is not null)
                    {
                        boxedHits++;
                    }
                }

                foreach (var write in fieldWrites)
                {
                    if (write.Id == group.Key && FieldMatchesLayout(type, write.Key, lookup, context))
                    {
                        unboxedHits++;
                    }
                }

                if (unboxedHits > boxedHits)
                {
                    boxed.Remove(group.Key);
                }
            }
        }

        return boxed;
    }

    /// <summary>按值返回的值类型局部：<c>return t</c>，或整颗读出来再返回（<c>return load.compound(t)</c>）。</summary>
    private static SemanticExpression.Local? ReturnedValueLocal(SemanticExpression value) => value switch
    {
        SemanticExpression.Local { Type: TypeConstraint.ManagedValue } local => local,
        SemanticExpression.RuntimeIntrinsic
        {
            Name: "load.compound" or "load.unknown",
            Arguments: [SemanticExpression.Local { Type: TypeConstraint.ManagedValue } read]
        } => read,
        _ => null
    };

    /// <summary>
    /// 产出一颗未装箱 T 的定义：按值返回的调用（sret / 寄存器）、值类型构造、default、
    /// 整颗字段 / 数组元素 / 形参 / 别的值类型局部的抄写，以及按 lane 拼出来的值。
    /// </summary>
    private static bool IsUnboxedProducer(SemanticExpression value) => value switch
    {
        SemanticExpression.Call => true,
        SemanticExpression.NewObject => true,
        SemanticExpression.RuntimeIntrinsic
        {
            Name: "Default" or "Uninitialized" or "insert.register_lane" or "insert.compound_part"
        } => true,
        SemanticExpression.Field { Type: TypeConstraint.ManagedValue } => true,
        SemanticExpression.ArrayElement { Type: TypeConstraint.ManagedValue } => true,
        SemanticExpression.Parameter { Type: TypeConstraint.ManagedValue } => true,
        SemanticExpression.Local { Type: TypeConstraint.ManagedValue } => true,
        _ => false
    };

    /// <summary>
    /// 装箱槽在 +16 写下第一字段：引用、空指针，或把这一格清零。
    /// 非零整数不是头——未装箱槽上 @16 常是两颗 float 打成的 ulong。
    /// </summary>
    /// <summary>未装箱布局在 <paramref name="offset"/> 处有字段起点（顺着嵌套的值类型字段往里找）。</summary>
    private static bool UnboxedFieldAt(TypeKey type, long offset, IInstanceFieldLookup lookup, TypeKey? context)
    {
        for (var depth = 0; depth < 8; depth++)
        {
            if (lookup.FindInstanceField(type, offset, context) is not null)
            {
                return true;
            }

            if (lookup.FindEnclosingValueField(type, offset, out var start, context) is not
                {
                    Type: TypeConstraint.ManagedValue { Type: { } nested }
                })
            {
                return false;
            }

            type = nested;
            offset -= start;
        }

        return false;
    }

    private static bool IsBoxedHeaderWrite(SemanticExpression value)
    {
        if (value.Type is TypeConstraint.ManagedReference or TypeConstraint.NativePointer
            || value is SemanticExpression.Constant { Value: null })
        {
            return true;
        }

        return SemanticConstants.TryInt64(value, out var integer) && integer == 0;
    }

    private static bool TryStackLocalStore(
        SemanticStatement statement,
        out SemanticExpression.Local destination,
        out long offset,
        out SemanticExpression value)
    {
        destination = null!;
        offset = 0;
        value = null!;
        if (statement is not SemanticStatement.StoreIntrinsic store
            || store.Arguments.Length < 3
            || !SemanticConstants.TryInt64(store.Arguments[^1], out offset))
        {
            return false;
        }

        value = store.Arguments[0];
        var target = store.Name == "store.compound" && store.Arguments.Length >= 4
            ? store.Arguments[2]
            : store.Arguments[1];
        if (target is not SemanticExpression.Local local)
        {
            return false;
        }

        destination = local;
        return true;
    }

    private static TypeKey? ValueTypeKey(TypeConstraint type) => type switch
    {
        TypeConstraint.ManagedValue { Type: { } value } => value,
        TypeConstraint.ManagedReference { Type: { } reference } => reference,
        _ => null
    };

    private static bool FieldMatchesLayout(
        TypeKey owner,
        FieldKey key,
        IInstanceFieldLookup lookup,
        TypeKey? context)
    {
        if (lookup is not IValueTypePartLookup parts)
        {
            return lookup.FindInstanceField(owner, 0, context) is { } first
                && first.Key.Name == key.Name
                && TypeKey.SameDefinition(first.Key.DeclaringType, key.DeclaringType);
        }

        for (var index = 0; index < 32; index++)
        {
            if (parts.FindInstanceFieldByLayoutIndex(owner, index, context) is not { } field)
            {
                return false;
            }

            if (field.Key.Name == key.Name
                && TypeKey.SameDefinition(field.Key.DeclaringType, key.DeclaringType))
            {
                return true;
            }
        }

        return false;
    }

    /// <summary>
    /// 值类型是否含托管引用。il2cpp 的 <c>Class::HasReferences</c> 只描述 GC 位图
    /// （字段是引用，或嵌套结构体自己 HasReferences），<em>不</em>表示栈槽带
    /// <c>Il2CppObject</c> 头。栈上局部仍按未装箱 <c>T</c> 铺；只有看见 @16 非
    /// float 写，或剩余 store 更贴装箱表时，才按装箱位移查。
    /// </summary>
    public static bool HasManagedReferences(
        TypeKey type,
        IInstanceFieldLookup? lookup,
        TypeKey? context,
        int depth = 0)
    {
        if (lookup is not IValueTypePartLookup parts || depth >= 4)
        {
            return false;
        }

        for (var index = 0; index < 32; index++)
        {
            if (parts.FindInstanceFieldByLayoutIndex(type, index, context) is not { } field)
            {
                return false;
            }

            if (field.Type is TypeConstraint.ManagedReference)
            {
                return true;
            }

            if (field.Type is TypeConstraint.ManagedValue { Type: { } nested }
                && HasManagedReferences(nested, lookup, context, depth + 1))
            {
                return true;
            }
        }

        return false;
    }

    public static long UnboxStackOffset(
        SemanticExpression destination,
        long offset,
        HashSet<int> boxedLocals,
        int objectHeader = ObjectHeader)
    {
        if (offset < objectHeader
            || boxedLocals.Count == 0
            || destination is not SemanticExpression.Local local
            || !boxedLocals.Contains(local.Id))
        {
            return offset;
        }

        return offset - objectHeader;
    }

    public static SemanticExpression.Field? Resolve(
        TypeKey owner,
        long offset,
        SemanticExpression receiver,
        IInstanceFieldLookup lookup,
        TypeKey? context,
        EvidenceSet evidence,
        TypeKey? usedAs = null)
    {
        if (lookup.FindInstanceField(owner, offset, context) is { } exact
            && !ConflictsWithUse(exact.Type, usedAs))
        {
            if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_LANE") == "1"
                && exact.Key.Name == "hasValue")
            {
                Console.Error.WriteLine($"[has] exact owner={owner.Name} off={offset}");
            }

            return new SemanticExpression.Field(
                exact.Key,
                receiver,
                false,
                exact.Type,
                UnknownMemoryProof.ForField(
                    evidence,
                    receiver,
                    owner,
                    offset,
                    exact.Type,
                    lookup,
                    context,
                    fieldName: exact.Key.Name));
        }

        if (usedAs is { Name.Length: > 0 } use
            && lookup.FindInstanceFieldUsedAs(owner, offset, use, context) is { } typed)
        {
            return new SemanticExpression.Field(
                typed.Key,
                receiver,
                false,
                typed.Type,
                UnknownMemoryProof.ForField(
                    evidence,
                    receiver,
                    owner,
                    offset,
                    typed.Type,
                    lookup,
                    context,
                    fieldName: typed.Key.Name));
        }

        if (TryNestedValueField(owner, offset, receiver, lookup, context, evidence, usedAs)
            is { } nested)
        {
            return nested;
        }

        if (lookup is not IValueTypePartLookup parts)
        {
            return null;
        }

        for (var index = 1; index < MaxHfaComponents; index++)
        {
            var start = offset - index * (long)Float32Stride;
            if (start < 0)
            {
                break;
            }

            if (lookup.FindInstanceField(owner, start, context) is not { } aggregate
                || aggregate.Type is not TypeConstraint.ManagedValue { Type: { } valueType }
                || parts.FindInstanceFieldByLayoutIndex(valueType, index, context) is not { } component
                || ConflictsWithUse(component.Type, usedAs))
            {
                continue;
            }

            if (usedAs is { Name.Length: > 0 }
                && SharedGenericUseFolding.ConcreteWitness(usedAs) is { } concrete
                && !TypeKey.SameDefinition(concrete, valueType))
            {
                continue;
            }

            var parent = new SemanticExpression.Field(
                aggregate.Key,
                receiver,
                false,
                aggregate.Type,
                evidence);
            return new SemanticExpression.Field(
                component.Key,
                parent,
                false,
                component.Type,
                evidence);
        }

        return null;
    }

    /// <summary>
    /// <c>klass-&gt;static_fields + off</c>：恰好是静态字段起点，或落在静态值类型
    /// 内部（<c>currentPosition.z</c>、<c>m_Settings.contribution</c>）。
    /// 和实例 <see cref="Resolve"/> 同一套布局，不绑脚本或 Unity 版本。
    /// </summary>
    public static SemanticExpression.Field? ResolveStatic(
        IStaticFieldLookup statics,
        IInstanceFieldLookup instances,
        TypeKey owner,
        long offset,
        TypeKey? context,
        EvidenceSet evidence,
        TypeKey? usedAs = null)
    {
        ArgumentNullException.ThrowIfNull(statics);
        ArgumentNullException.ThrowIfNull(instances);
        if (statics.FindStaticField(owner, offset, context) is { } exact
            && !ConflictsWithUse(exact.Type, usedAs))
        {
            return new SemanticExpression.Field(
                exact.Key,
                null,
                true,
                exact.Type,
                UnknownMemoryProof.ForField(
                    evidence,
                    new SemanticExpression.Field(exact.Key, null, true, exact.Type, evidence),
                    owner,
                    offset,
                    exact.Type,
                    instances,
                    context,
                    fieldName: exact.Key.Name));
        }

        if (TryNestedStaticValueField(
                statics,
                instances,
                owner,
                offset,
                context,
                evidence,
                usedAs) is { } nested)
        {
            return nested;
        }

        if (instances is not IValueTypePartLookup parts)
        {
            return null;
        }

        for (var index = 1; index < MaxHfaComponents; index++)
        {
            var start = offset - index * (long)Float32Stride;
            if (start < 0)
            {
                break;
            }

            if (statics.FindStaticField(owner, start, context) is not { } aggregate
                || aggregate.Type is not TypeConstraint.ManagedValue { Type: { } valueType }
                || parts.FindInstanceFieldByLayoutIndex(valueType, index, context) is not { } component
                || ConflictsWithUse(component.Type, usedAs))
            {
                continue;
            }

            var parent = new SemanticExpression.Field(
                aggregate.Key,
                null,
                true,
                aggregate.Type,
                evidence);
            return new SemanticExpression.Field(
                component.Key,
                parent,
                false,
                component.Type,
                evidence);
        }

        return null;
    }

    /// <summary>
    /// 静态存储上的内嵌值类型：<c>currentPosition</c> 在 28，<c>z</c> 在 36。
    /// 体积量不到就交给 HFA 4 字节回退，不把后面的标量静态偷成前一个结构体。
    /// </summary>
    private static SemanticExpression.Field? TryNestedStaticValueField(
        IStaticFieldLookup statics,
        IInstanceFieldLookup instances,
        TypeKey owner,
        long offset,
        TypeKey? context,
        EvidenceSet evidence,
        TypeKey? usedAs)
    {
        for (var probe = offset - 1; probe >= 0 && offset - probe <= 512; probe--)
        {
            if (statics.FindStaticField(owner, probe, context) is not { } outer)
            {
                continue;
            }

            if (outer.Type is not TypeConstraint.ManagedValue { Type: { } valueType }
                || instances.UnboxedInstanceSize(valueType, context) is not { } size)
            {
                return null;
            }

            if (offset >= probe + size)
            {
                return null;
            }

            if (instances.FindInstanceField(valueType, offset - probe, context) is not { } inner)
            {
                // 落在更深一层的值类型字段里（MMSpringVector4Event 的静态 e 在 0、e.MoveToValue 在 20，z 再 +8）：按实例同一条布局往里钻。
                return TryNestedValueField(
                    valueType,
                    offset - probe,
                    new SemanticExpression.Field(outer.Key, null, true, outer.Type, evidence),
                    instances,
                    context,
                    evidence,
                    usedAs);
            }

            // 分量对不上使用点类型：这次读比单个 float 宽，或 SSA 把切片猜成了更宽的向量。
            // 字节仍然整段落在这颗静态字段里，源码是那颗字段，不是基址类型上的另一个成员。
            if (ConflictsWithUse(inner.Type, usedAs))
            {
                return new SemanticExpression.Field(outer.Key, null, true, outer.Type, evidence);
            }

            var parent = new SemanticExpression.Field(
                outer.Key,
                null,
                true,
                outer.Type,
                evidence);
            return new SemanticExpression.Field(
                inner.Key,
                parent,
                false,
                inner.Type,
                evidence);
        }

        return null;
    }

    /// <summary>
    /// 位移落在内嵌值类型字段里：<c>ExportArea.WorldBounds.extents.y</c>
    /// 是宿主 0 上 24 字节的 <c>Bounds</c>，再进 12 上的 <c>Vector3</c>，相对 +4。
    /// 罩不住当前这一层就继续往更早的起点探，不要整段放弃；对不上再递归进内层。
    /// 和 <c>SemanticLoweringSession.TryNestedValueField</c> 同一条 il2cpp 布局。
    /// </summary>
    private static SemanticExpression.Field? TryNestedValueField(
        TypeKey owner,
        long offset,
        SemanticExpression receiver,
        IInstanceFieldLookup lookup,
        TypeKey? context,
        EvidenceSet evidence,
        TypeKey? usedAs,
        int depth = 0)
    {
        if (depth >= 4)
        {
            return null;
        }

        for (var probe = offset - 1; probe >= 0 && offset - probe <= 512; probe--)
        {
            if (lookup.FindInstanceField(owner, probe, context) is not { } outer)
            {
                continue;
            }

            if (outer.Type is not TypeConstraint.ManagedValue { Type: { } valueType }
                || lookup.UnboxedInstanceSize(valueType, context) is not { } size
                || offset >= probe + size)
            {
                continue;
            }

            var innerOffset = offset - probe;
            var parent = new SemanticExpression.Field(
                outer.Key,
                receiver,
                false,
                outer.Type,
                evidence);
            if (lookup.FindInstanceField(valueType, innerOffset, context) is { } inner
                && !ConflictsWithUse(inner.Type, usedAs))
            {
                return new SemanticExpression.Field(
                    inner.Key,
                    parent,
                    false,
                    inner.Type,
                    evidence);
            }

            if (TryNestedValueField(
                    valueType,
                    innerOffset,
                    parent,
                    lookup,
                    context,
                    evidence,
                    usedAs,
                    depth + 1) is { } deeper)
            {
                return deeper;
            }
        }

        return null;
    }

    /// <summary>
    /// 使用点已经是引用类型（<c>get_transform</c> / <c>StartAiming</c>）时，
    /// 同偏移上的 float / Color.a 不是这次 load。HFA 分量只在使用点也对得上
    /// 那个聚合类型时才收。
    /// </summary>
    private static bool ConflictsWithUse(TypeConstraint fieldType, TypeKey? usedAs)
    {
        if (usedAs is null
            || SharedGenericUseFolding.ConcreteWitness(usedAs) is not { } concrete)
        {
            return false;
        }

        return fieldType switch
        {
            TypeConstraint.Float or TypeConstraint.Integer or TypeConstraint.Enum => true,
            TypeConstraint.ManagedValue { Type: { } value }
                when !TypeKey.SameDefinition(value, concrete) => true,
            TypeConstraint.ManagedReference { Type: { } reference }
                when TypeKey.SameDefinition(reference, concrete) => false,
            TypeConstraint.ManagedReference when IsValueLikeUse(concrete) => true,
            TypeConstraint.ManagedReference => false,
            _ => false
        };
    }

    /// <summary>
    /// 使用点是标量 / HFA 时，同偏移上的引用字段不是这次 load。
    /// Vector2/3/4 是 AAPCS64 的布局约定，不是某个脚本的类型名。
    /// </summary>
    private static bool IsValueLikeUse(TypeKey type) =>
        type.Namespace is "System"
            && type.Name is "Single" or "Double" or "Byte" or "SByte"
                or "Int16" or "Int32" or "Int64" or "UInt16" or "UInt32"
                or "UInt64" or "Boolean" or "Char" or "IntPtr" or "UIntPtr"
                or "Decimal"
        || type.Name is "Vector2" or "Vector3" or "Vector4" or "Quaternion" or "Color";
}
