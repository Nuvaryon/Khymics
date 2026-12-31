using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

internal sealed partial class SemanticLoweringSession
{
    /// <summary>
    /// 偏移落在某个值类型字段内部时的嵌套访问，比如 <c>this.locString.mTerm</c>。
    ///
    /// 值类型字段是内联在宿主对象里的（CLR 与 il2cpp 都如此，不随 Unity 版本或
    /// metadata 版本变），所以宿主的字段表只记下那个字段自己的起点，落在它内部的偏移
    /// 一律查不到，整条访问就只能留成 <c>store.unknown(v, this, 200)</c>——读的人既
    /// 看不出写的是哪个字段，也看不出它属于哪个结构体。
    ///
    /// 从偏移往前找最近的字段，若它是值类型、体积又覆盖住这个偏移，就在它的类型里按
    /// 相对偏移再查一层。查不到就不认——宁可留着 intrinsic，也不发一个偏移对不上的字段名。
    /// </summary>
    /// <summary>
    /// 标量访存（宽度取自指令，≤ 8 字节）落在值类型字段的起点、却比字段窄时，读写的是它里面从起点开始、恰好那么宽的那一层：
    /// <c>ldr s0, [model, #m_Settings]</c> 是 <c>model.m_Settings.bloom.intensity</c>。按 metadata 布局沿 0 号字段一层层往里找，
    /// 叶子宽度对上才换；对不上（8 字节读两个 4 字节字段）就保持原样。
    /// </summary>
    private SemanticExpression.Field NarrowToAccessedLeaf(SemanticExpression.Field field, int access) =>
        LeafAtStart(field, access) ?? field;

    /// <summary>
    /// 比开头那个标量叶子还窄的读（<c>ldrb w8, [x0, #m_Navigation]</c> 读 40 字节的 Navigation 开头那个 4 字节枚举 m_Mode 的低字节，再 <c>tbnz w8, #0</c>）：
    /// 沿 0 号字段走到第一个不是结构体的叶子（枚举停在它自己），叶子比读宽宽时就是那个叶子按读宽截下来的低几个字节（小端），按指令零 / 符号扩展。
    /// 以前停在外层整颗（<c>(ulong)navigation &amp; 1</c>，CS0030，Rewired 十二处）。叶子量不出宽度、读宽不比它窄时返回 null。
    /// </summary>
    private SemanticExpression? TruncatedLeadingScalar(SemanticExpression.Field field, int access, bool signed)
    {
        if (access is not (1 or 2 or 4) || _resolvers.Fields is not IInstanceFieldLookup lookup)
        {
            return null;
        }

        SemanticExpression current = field;
        for (var depth = 0; depth < 8; depth++)
        {
            if (current.Type is not TypeConstraint.ManagedValue { Type: { } valueType }
                || lookup.ValueTypeInstanceFields(valueType) is [{ Key.Name: "value__" }])
            {
                break;
            }

            if (lookup.FindInstanceField(valueType, 0) is not { } first)
            {
                return null;
            }

            current = new SemanticExpression.Field(first.Key, current, false, first.Type, current.Evidence);
        }

        return !ReferenceEquals(current, field)
            && FieldWidth(current.Type, lookup) is { } width
            && width > access
            && current.Type is not TypeConstraint.ManagedReference and not TypeConstraint.ManagedByRef and not TypeConstraint.NativePointer
                ? new SemanticExpression.Unary(
                    "truncate",
                    current,
                    new TypeConstraint.Integer(access * 8, signed ? Signedness.Signed : Signedness.Unsigned, field.Evidence),
                    field.Evidence)
                : null;
    }

    /// <summary>
    /// 值类型 <paramref name="whole"/> 里从起点开始、恰好 <paramref name="access"/> 字节宽的那一层字段（沿 0 号字段往里找）。
    /// 找不到（宽度对不上、量不出体积）返回 null。
    /// </summary>
    private SemanticExpression.Field? LeafAtStart(SemanticExpression whole, int access)
    {
        if (access is <= 0 or > 8 || _resolvers.Fields is not IInstanceFieldLookup lookup)
        {
            return null;
        }

        var current = whole;
        for (var depth = 0; depth < 8; depth++)
        {
            if (current.Type is not TypeConstraint.ManagedValue { Type: { } valueType }
                || lookup.UnboxedInstanceSize(valueType) is not { } size
                || size <= access
                || (lookup.FindInstanceField(valueType, 0) ?? UnionMemberOfWidth(lookup, valueType, 0, access, _abi.PointerSize)) is not { } first
                || FieldWidth(first.Type, lookup, _abi.PointerSize) is not { } width
                || width < access)
            {
                return null;
            }

            var next = new SemanticExpression.Field(first.Key, current, false, first.Type, current.Evidence);
            if (width == access)
            {
                return next;
            }

            current = next;
        }

        return null;
    }

    /// <summary>
    /// 值类型 <paramref name="whole"/> 里从 <paramref name="offset"/>（未装箱位移）开始、恰好 <paramref name="access"/> 字节宽的那一层字段：
    /// 沿布局逐层找罩住这一段的字段，起点对上、宽度对上就是它；它本身是值类型就在里面接着找。跨两个字段、落在标量
    /// 中间、量不出体积时返回 null——宁可留着 intrinsic，也不发一个对不上的字段名。
    /// </summary>
    private SemanticExpression.Field? LeafAt(SemanticExpression whole, long offset, int access)
    {
        if (access is <= 0 or > 16 || offset < 0 || _resolvers.Fields is not IInstanceFieldLookup lookup)
        {
            return null;
        }

        var current = whole;
        var relative = offset;
        for (var depth = 0; depth < 8; depth++)
        {
            if (current.Type is not TypeConstraint.ManagedValue { Type: { } valueType }
                || lookup.UnboxedInstanceSize(valueType) is not { } size
                || relative + access > size)
            {
                return null;
            }

            // 罩住 relative 的字段：从 relative 往前找最近的字段起点（值类型体积有限，扫一段就够）。
            InstanceFieldBinding? covering = null;
            var start = 0L;
            for (var probe = relative; probe >= 0 && relative - probe < size; probe--)
            {
                if ((lookup.FindInstanceField(valueType, probe)
                        ?? (probe == relative ? UnionMemberOfWidth(lookup, valueType, probe, access, _abi.PointerSize) : null)) is { } found)
                {
                    covering = found;
                    start = probe;
                    break;
                }
            }

            if (covering is null
                || FieldWidth(covering.Type, lookup, _abi.PointerSize) is not { } width
                || relative - start + access > width)
            {
                return null;
            }

            var next = new SemanticExpression.Field(covering.Key, current, false, covering.Type, current.Evidence);
            relative -= start;
            if (relative == 0 && width == access)
            {
                return next;
            }

            current = next;
        }

        return null;
    }

    /// <summary>
    /// 显式布局的联合在这个偏移上有不止一个字段（Color32 的 int rgba 与 byte r）：宽度正好等于这次访问的那个，唯一时才认。
    /// </summary>
    private static InstanceFieldBinding? UnionMemberOfWidth(IInstanceFieldLookup lookup, TypeKey owner, long offset, int access, int pointerSize = 8) =>
        lookup.InstanceFieldsAt(owner, offset) is { Count: >= 2 } members
        && members.Where(member => FieldWidth(member.Type, lookup, pointerSize) == access).ToList() is [var only]
            ? only
            : null;

    /// <summary>
    /// 往值类型字段里写一个整数立即数（字节像，见 <see cref="ValueImageDecoding"/>）：写宽等于值的体积是整颗赋值
    /// <c>m_Settings = new Settings { excludeSkybox = true }</c>；比体积窄、又没有恰好那么宽的起点叶子，是只写了前几个字节，
    /// 拆成落在这一段里的各个标量字段的写（<c>m_Settings.shutterAngle = 270f; m_Settings.sampleCount = 10;</c>）——
    /// 写成整颗赋值会把没写到的字段一起盖掉。字段跨出写宽、填充非零、位型对不上字段类型时返回 null。
    /// </summary>
    private ImmutableArray<SemanticStatement>? TryValueImageFieldStore(
        SsaOperation operation,
        SemanticExpression.Field target,
        SemanticExpression value,
        EvidenceSet evidence)
    {
        var access = AccessSize(operation);
        if (_resolvers.Fields is not IInstanceFieldLookup lookup
            || operation.Attributes?.ContainsKey("vector-lane") == true
            || operation.Attributes?.GetValueOrDefault("pair") == "true"
            || target.Type is not TypeConstraint.ManagedValue { Type: { } type }
            || !ValueImageDecoding.IsAggregate(type, lookup)
            || lookup.UnboxedInstanceSize(type) is not int size
            || access is not (1 or 2 or 4 or 8)
            || access > size
            || !ValueImageDecoding.TryImage(value, out var image, out var defined)
            || defined < access)
        {
            return null;
        }

        var bytes = image.AsSpan(0, access);
        if (access == size)
        {
            return ValueImageDecoding.Whole(type, bytes, lookup, null, evidence) is { } whole
                ? [new SemanticStatement.Assign(target, whole, evidence)]
                : null;
        }

        return ValueImageDecoding.Prefix(type, bytes, lookup, null, evidence) is { Length: > 0 } leaves
            ? [
                .. leaves.Select(leaf => (SemanticStatement)new SemanticStatement.Assign(
                    leaf.Path.Aggregate(
                        (SemanticExpression)target,
                        (receiver, field) => new SemanticExpression.Field(field.Key, receiver, false, field.Type, evidence)),
                    leaf.Value,
                    evidence))
            ]
            : null;
    }

    /// <summary>
    /// 这个字段占几个字节。量不出来就返回 <see langword="null"/>，那种情况不做宽度校验。
    /// </summary>
    /// <remarks>
    /// 宽度按字节向上取整：bool 记成 1 位的整数，在内存里占 1 字节（<c>Nullable&lt;T&gt;.hasValue</c>，<c>ldrb w0, [x19, #0x20]</c> 读的就是它）。
    /// 枚举按底层整数的宽度（<c>enum : byte</c> 只占 1 字节）。
    /// </remarks>
    private static long? FieldWidth(TypeConstraint type, IInstanceFieldLookup lookup, int pointerSize = 8) =>
        type switch
        {
            TypeConstraint.Integer { Width: > 0 and var bits } => (bits + 7) / 8,
            TypeConstraint.Float { Width: > 0 and var bits } => (bits + 7) / 8,
            TypeConstraint.ManagedReference or TypeConstraint.ManagedByRef
                or TypeConstraint.NativePointer => pointerSize,
            TypeConstraint.Enum { Underlying.Width: > 0 and var bits } => (bits + 7) / 8,
            TypeConstraint.Enum => 4,
            TypeConstraint.ManagedValue { Type: { } value } => lookup.UnboxedInstanceSize(value),
            _ => null
        };

    /// <summary>这颗值是对象引用加一个非零常量（对象内部某个字段的地址）。</summary>
    private bool IsInteriorReference(SsaValueId value) =>
        Definition(value) is { Opcode: MachineOpcode.Add, Inputs: [var left, var right] }
        && (ConstantOf(right) is { } rightOffset && rightOffset != 0 && Value(left).Type is TypeConstraint.ManagedReference
            || ConstantOf(left) is { } leftOffset && leftOffset != 0 && Value(right).Type is TypeConstraint.ManagedReference);

    private bool TryNestedValueField(
        SsaOperation operation,
        out SemanticExpression.Field field)
    {
        field = null!;
        if (_resolvers.Fields is not IInstanceFieldLookup lookup
            || !TryAttributeInt(operation, "displacement", out var displacement)
            || displacement <= 0
            || !TryAttributeInt(operation, "addressInput", out var receiverIndex)
            || receiverIndex < 0
            || receiverIndex >= operation.Inputs.Length)
        {
            return false;
        }

        // klass 指针上的位移是运行时类结构（cctor_finished、static_fields…），它的 `ref T` 定型只是为了 object_new。
        if (_resolvers.Fields?.IsRuntimeClassPointer(_source, operation.Inputs[receiverIndex]) == true
            || _resolvers.Fields?.IsRuntimeMetadataPointer(_source, operation.Inputs[receiverIndex]) == true)
        {
            return false;
        }

        // 基址可能是对象内部的偏移指针（`Add` / `Subtract` / 回写 / 各臂同宿主同偏移的 `Phi`）：
        // 先尝试按地址分解折回真正宿主与累计位移（如 `&this.<result>5__2 + 16` → `this + 96` → `this.<result>5__2.PlacedByCategory`）；
        // 拆不回单一宿主但已确认是内部指针时绝不可按它继承的宿主基类型从偏移 0 错解字段。
        var addressValueId = operation.Inputs[receiverIndex];
        TypeKey? decomposedOwner = null;
        if (_resolvers.Fields?.TryDecomposeAddress(_source, addressValueId, displacement, out var hostId, out var totalOffset, out decomposedOwner) == true
            && totalOffset > 0)
        {
            addressValueId = hostId;
            displacement = totalOffset;
        }
        else if (IsInteriorReference(addressValueId)
            || _resolvers.Fields?.IsInteriorAddress(_source, addressValueId) == true)
        {
            return false;
        }

        var receiver = Value(addressValueId);
        // 宿主可以是对象，也可以是栈上 / 局部里的结构体（枚举器局部里的 current.value）。
        TypeKey? ownerKey = decomposedOwner ?? receiver.Type switch
        {
            TypeConstraint.ManagedReference { Type: { } reference } => reference,
            TypeConstraint.ManagedValue { Type: var value } => value,
            _ => null
        };
        if (ownerKey is not { } owner
            || ManagedArrayType.IsArray(receiver.Type))
        {
            // 数组没有实例字段可嵌套，元素访问另有出路；往前探 512 个偏移、每个偏移查一遍
            // 类型表，对一个大帧里成百条元素写就是几分钟。
            return false;
        }

        if (TryResolveNestedValueField(receiver, owner, displacement, receiver.Type is TypeConstraint.ManagedValue, lookup, operation, depth: 0, out var resolved))
        {
            field = resolved;
            return true;
        }

        return false;
    }

    private bool TryResolveNestedValueField(
        SemanticExpression receiver,
        TypeKey owner,
        long displacement,
        bool ownerIsUnboxedValue,
        IInstanceFieldLookup lookup,
        SsaOperation operation,
        int depth,
        out SemanticExpression.Field? field)
    {
        field = null;
        if (depth >= 8)
        {
            return false;
        }

        // 先检查完整未装箱字段表（值类型宿主支持任意深度及显式联合布局）。
        if (ownerIsUnboxedValue && lookup.CompleteUnboxedInstanceFields(owner) is { Count: > 0 } allFields)
        {
            if (depth > 0)
            {
                foreach (var (off, binding) in allFields)
                {
                    if (off == displacement
                        && (FieldWidth(binding.Type, lookup, _abi.PointerSize) is not { } w || AccessSize(operation) <= w))
                    {
                        field = new SemanticExpression.Field(binding.Key, receiver, false, binding.Type, operation.Evidence);
                        return true;
                    }
                }
            }

            foreach (var (off, outer) in allFields)
            {
                if (off > displacement || (depth == 0 && off == displacement))
                {
                    continue;
                }

                if (outer.Type is not TypeConstraint.ManagedValue { Type: { } valueType }
                    || lookup.UnboxedInstanceSize(valueType) is not { } size
                    || displacement >= off + size)
                {
                    continue;
                }

                var outerExpr = new SemanticExpression.Field(outer.Key, receiver, false, outer.Type, operation.Evidence);
                if (TryResolveNestedValueField(outerExpr, valueType, displacement - off, ownerIsUnboxedValue: true, lookup, operation, depth + 1, out field))
                {
                    return true;
                }
            }

            return false;
        }

        // 结合 FindInstanceField 与 InstanceFieldsAt（支持 [StructLayout(Explicit)] 显式联合，不会因最近字段不涵盖就过早放弃）。
        if (depth > 0)
        {
            foreach (var direct in CandidatesAt(lookup, owner, displacement))
            {
                if (FieldWidth(direct.Type, lookup, _abi.PointerSize) is not { } directWidth || AccessSize(operation) <= directWidth)
                {
                    field = new SemanticExpression.Field(direct.Key, receiver, false, direct.Type, operation.Evidence);
                    return true;
                }
            }
        }

        var startProbe = depth == 0 ? displacement - 1 : displacement;
        for (var probe = startProbe; probe >= 0 && displacement - probe <= 512; probe--)
        {
            var candidates = CandidatesAt(lookup, owner, probe);
            if (candidates.Count == 0)
            {
                continue;
            }

            foreach (var outer in candidates)
            {
                if (outer.Type is not TypeConstraint.ManagedValue { Type: { } valueType }
                    || lookup.UnboxedInstanceSize(valueType) is not { } size
                    || displacement >= probe + size)
                {
                    continue;
                }

                var outerExpr = new SemanticExpression.Field(outer.Key, receiver, false, outer.Type, operation.Evidence);
                if (TryResolveNestedValueField(outerExpr, valueType, displacement - probe, ownerIsUnboxedValue: true, lookup, operation, depth + 1, out field))
                {
                    return true;
                }
            }
        }

        return false;

        static IReadOnlyList<InstanceFieldBinding> CandidatesAt(IInstanceFieldLookup fieldLookup, TypeKey type, long off)
        {
            var multiple = fieldLookup.InstanceFieldsAt(type, off);
            if (multiple.Count > 0)
            {
                return multiple;
            }

            return fieldLookup.FindInstanceField(type, off) is { } single ? [single] : [];
        }
    }
}
