using Khymics.Decompiler.Profiles;

namespace Khymics.Decompiler.Analysis.Specialization;

/// <summary>
/// 一段存储里已知的位：<see cref="Mask"/> 为 1 的位上的值是 <see cref="Value"/> 的对应位，其余位不知道。
/// <see cref="NonZero"/>：哪一位是 1 说不出，但整颗 64 位值不是 0（运行时填好之后不为空的指针）。只对 64 位宽的值有意义，截断之后不再成立。
/// </summary>
public readonly record struct KnownBits(ulong Value, ulong Mask, bool NonZero = false)
{
    public bool Covers(ulong demanded) => (demanded & ~Mask) == 0;
}

/// <summary>
/// 一个类型在当前实例化里的形状：是不是值类型、（值类型的）值占多少字节；数组类型另带元素在数组里占的字节数与维数；
/// 其余静态类型特征（是否枚举、是否 Nullable&lt;T&gt;、是否 ref struct、是否开放泛型定义）已知时一并给出。
/// </summary>
public readonly record struct ClassShape(
    bool IsValueType,
    int? ValueSize,
    bool IsArray = false,
    int? ElementSize = null,
    int? ArrayRank = null,
    bool? IsEnum = null,
    bool? IsNullable = null,
    bool? IsByRefLike = null,
    bool? IsGenericDefinition = null,
    bool? HasInlineArray = null,
    bool? IsSealed = null,
    bool? IsInterface = null,
    bool? IsAbstract = null,
    byte? TypeEnum = null,
    bool? HasStaticConstructor = null);

/// <summary>
/// <c>Il2CppClass</c> 的「像」：类型的形状定下来之后，libil2cpp 初始化这个类时写进结构体的那些布局量是确定的
/// （<c>vm/Class.cpp</c>：值类型 <c>stack_slot_size = instance_size - sizeof(Il2CppObject)</c>，引用类型是指针宽；
/// <c>metadata/ArrayMetadata.cpp</c>：数组类的 <c>element_size</c> 是元素在数组里的字节数；<c>byval_arg.valuetype</c> 即是否值类型）。
/// 这里按「结构成员表 + 形状」回答某个位移上那几个字节里哪些位已知、值是多少；形状定不了的量（指针、计数、标志位）不在其内。
/// 成员位移与位域位置全部来自 <see cref="RuntimeStructureModel"/>，没有写死的数。
/// </summary>
public sealed class RuntimeClassImage
{
    private readonly RuntimeStructure _klass;
    private readonly RuntimeStructure? _type;
    private readonly RuntimeStructure? _field;
    private readonly long _pointerSize;
    private readonly long _objectHeader;
    private readonly bool _isLittleEndian;

    private RuntimeClassImage(
        RuntimeStructure klass,
        RuntimeStructure? type,
        RuntimeStructure? field,
        long pointerSize,
        long objectHeader,
        bool isLittleEndian)
    {
        _klass = klass;
        _type = type;
        _field = field;
        _pointerSize = pointerSize;
        _objectHeader = objectHeader;
        _isLittleEndian = isLittleEndian;
    }

    public static RuntimeClassImage? Create(Il2CppRuntimeLayout? layout) =>
        Create(layout, isLittleEndian: true);

    public static RuntimeClassImage? Create(Il2CppRuntimeLayout? layout, bool isLittleEndian)
    {
        if (layout?.Structures is not { } model
            || model.Find("Il2CppClass") is not { } klass
            || layout.ObjectHeaderSize is not { } header)
        {
            return null;
        }

        return new RuntimeClassImage(klass, model.Find("Il2CppType"), model.Find("FieldInfo"), layout.PointerSize, header, isLittleEndian);
    }

    /// <summary><c>Il2CppClass.fields</c> 的位移（这个类的 <c>FieldInfo</c> 表）。</summary>
    public long? ClassFields => _klass.Member("fields") is { IsBitField: false } fields ? fields.Offset : null;

    /// <summary><c>FieldInfo</c> 的大小与它的 <c>offset</c> 成员（字段在对象里的位移）。</summary>
    public (long Size, RuntimeStructureMember Offset)? FieldInfo =>
        _field is { Size: > 0 } info && info.Member("offset") is { IsBitField: false, Size: > 0 and <= 8 } offset
            ? (info.Size, offset)
            : null;

    /// <summary>
    /// 形状为 <paramref name="shape"/> 的类，它的 <c>Il2CppClass</c> 在 <c>[offset, offset + size)</c> 上的已知位（按目标端序拼成一个整数）。
    /// <paramref name="exact"/> 为假表示这个类只知道是「静态类型为它的某个对象的运行期类」：只有不随派生变化的量（数组元素宽、静态已知的 sealed 标志）才算已知。
    /// 一位都不知道时为空。
    /// </summary>
    public KnownBits? Member(ClassShape shape, bool exact, long offset, int size)
    {
        if (size is <= 0 or > 8)
        {
            return null;
        }

        ulong value = 0;
        ulong mask = 0;
        foreach (var (unitOffset, unitSize, unitValue, unitMask) in Units(shape, exact))
        {
            for (var index = 0; index < size; index++)
            {
                var at = offset + index - unitOffset;
                if (at < 0 || at >= unitSize)
                {
                    continue;
                }

                var unitShift = _isLittleEndian ? (int)at * 8 : (unitSize - 1 - (int)at) * 8;
                var destShift = _isLittleEndian ? index * 8 : (size - 1 - index) * 8;
                value |= ((unitValue >> unitShift) & 0xFF) << destShift;
                mask |= ((unitMask >> unitShift) & 0xFF) << destShift;
            }
        }

        if (mask != 0)
        {
            return new KnownBits(value & mask, mask);
        }

        if (exact
            && size == _pointerSize
            && ((_klass.Member("element_class") is { IsBitField: false } elem && elem.Offset == offset && elem.Size == size)
                || (_klass.Member("castClass") is { IsBitField: false } cast && cast.Offset == offset && cast.Size == size)))
        {
            return new KnownBits(0, 0, NonZero: true);
        }

        return null;
    }

    private ulong UnitMaskOf(RuntimeStructureMember member)
    {
        if (!member.IsBitField || _isLittleEndian)
        {
            return member.UnitMask;
        }

        var unitBits = member.Size * 8;
        var beOffset = Math.Max(0, unitBits - member.BitOffset - member.BitWidth);
        return member.BitWidth >= 64 ? ulong.MaxValue : ((1UL << member.BitWidth) - 1) << beOffset;
    }

    private int BitShiftOf(RuntimeStructureMember member) =>
        _isLittleEndian
            ? member.BitOffset
            : Math.Max(0, (member.Size * 8) - member.BitOffset - member.BitWidth);

    private IEnumerable<(long Offset, int Size, ulong Value, ulong Mask)> Units(ClassShape shape, bool exact)
    {
        const ulong TypeAttributeInterface = 0x20;
        const ulong TypeAttributeAbstract = 0x80;
        const ulong TypeAttributeSealed = 0x100;

        if (shape is { IsArray: true, ElementSize: { } element } && Scalar("element_size") is { } elementSize)
        {
            yield return (elementSize.Offset, elementSize.Size, (ulong)element, elementSize.UnitMask);
        }

        if (!exact)
        {
            // 对静态 sealed 类型（值类型、数组、string、sealed 类），即使实际运行时类型是子类也必然保持 TYPE_ATTRIBUTE_SEALED。
            var sealedKnown = shape.IsSealed ?? (shape.IsValueType || shape.IsArray ? true : null);
            if (sealedKnown == true && Scalar("flags") is { } nonExactFlags)
            {
                yield return (nonExactFlags.Offset, nonExactFlags.Size, TypeAttributeSealed & nonExactFlags.UnitMask, TypeAttributeSealed & nonExactFlags.UnitMask);
            }

            yield break;
        }

        var valueSize = shape.IsValueType ? shape.ValueSize : (int)_pointerSize;
        if (valueSize is { } slot && Scalar("stack_slot_size") is { } stackSlot)
        {
            yield return (stackSlot.Offset, stackSlot.Size, (ulong)slot, stackSlot.UnitMask);
        }

        if (shape is { IsValueType: true, ValueSize: { } unboxed } && Scalar("instance_size") is { } instance)
        {
            yield return (instance.Offset, instance.Size, (ulong)(unboxed + _objectHeader), instance.UnitMask);
        }

        // Il2CppClass.rank：数组类是维数（一维为 1），非数组类恒为 0（libil2cpp vm/Class.cpp）。
        if (Scalar("rank") is { } rankMember)
        {
            if (shape is { IsArray: true, ArrayRank: { } arrayRank and > 0 })
            {
                yield return (rankMember.Offset, rankMember.Size, (ulong)arrayRank, rankMember.UnitMask);
            }
            else if (!shape.IsArray)
            {
                yield return (rankMember.Offset, rankMember.Size, 0UL, rankMember.UnitMask);
            }
        }

        if (Scalar("flags") is { } flagsMember)
        {
            ulong flagValue = 0;
            ulong flagMask = 0;
            if ((shape.IsSealed ?? (shape.IsValueType || shape.IsArray ? true : null)) is { } isSealed)
            {
                flagMask |= TypeAttributeSealed;
                if (isSealed) flagValue |= TypeAttributeSealed;
            }

            if ((shape.IsInterface ?? (shape.IsValueType || shape.IsArray ? false : null)) is { } isInterface)
            {
                flagMask |= TypeAttributeInterface;
                if (isInterface) flagValue |= TypeAttributeInterface;
            }

            if ((shape.IsAbstract ?? (shape.IsValueType || shape.IsArray ? false : null)) is { } isAbstract)
            {
                flagMask |= TypeAttributeAbstract;
                if (isAbstract) flagValue |= TypeAttributeAbstract;
            }

            flagMask &= flagsMember.UnitMask;
            if (flagMask != 0)
            {
                yield return (flagsMember.Offset, flagsMember.Size, flagValue & flagMask, flagMask);
            }
        }

        if (shape.HasStaticConstructor == false && Scalar("cctor_finished_or_no_cctor") is { } cctorScalar)
        {
            yield return (cctorScalar.Offset, cctorScalar.Size, 1UL, cctorScalar.UnitMask);
        }

        // Il2CppClass 自身的静态类型位域：
        // - Unity 2020.1–2020.3 将 valuetype 放在 Il2CppClass 上而非 Il2CppType 上；
        // - enumtype / nullabletype / is_byref_like / is_generic / has_inline_array；
        // - has_cctor / cctor_finished_or_no_cctor（仅当 HasStaticConstructor 明确已知时）。
        var isEnum = shape.IsValueType ? shape.IsEnum : false;
        var isNullable = shape.IsValueType ? shape.IsNullable : false;
        var isByRefLike = shape.IsValueType ? shape.IsByRefLike : false;
        var isGeneric = shape.IsGenericDefinition;
        var hasInlineArray = shape.IsValueType ? shape.HasInlineArray : false;
        foreach (var group in _klass.Members.Where(member => member.IsBitField).GroupBy(member => (member.Offset, member.Size)))
        {
            ulong value = 0;
            ulong mask = 0;
            foreach (var member in group)
            {
                bool? bit = RuntimeStructureModel.Normalize(member.Name) switch
                {
                    "valuetype" => shape.IsValueType,
                    "enumtype" => isEnum,
                    "nullabletype" => isNullable,
                    "isbyreflike" => isByRefLike,
                    "isgeneric" => isGeneric,
                    "hasinlinearray" => hasInlineArray,
                    "hascctor" => shape.HasStaticConstructor,
                    "cctorfinishedornocctor" when shape.HasStaticConstructor == false => true,
                    _ => null
                };
                if (bit is { } knownBit)
                {
                    var uMask = UnitMaskOf(member);
                    mask |= uMask;
                    if (knownBit)
                    {
                        value |= uMask;
                    }
                }
            }

            if (mask != 0)
            {
                yield return (group.Key.Offset, group.Key.Size, value, mask);
            }
        }

        // byval_arg 是这个类自己的 Il2CppType：不是 byref、不是 pinned、没有修饰符、不带字段属性；valuetype 即是否值类型。
        if (_klass.Member("byval_arg") is { } byval && _type is not null)
        {
            if (shape.TypeEnum is { } scalarTypeCode
                && _type.Member("type") is { IsBitField: false, Size: > 0 and <= 8 } typeScalar)
            {
                yield return (byval.Offset + typeScalar.Offset, typeScalar.Size, (ulong)scalarTypeCode, typeScalar.UnitMask);
            }

            foreach (var group in _type.Members.Where(member => member.IsBitField).GroupBy(member => (member.Offset, member.Size)))
            {
                ulong value = 0;
                ulong mask = 0;
                foreach (var member in group)
                {
                    var uMask = UnitMaskOf(member);
                    switch (RuntimeStructureModel.Normalize(member.Name))
                    {
                        case "valuetype":
                            mask |= uMask;
                            value |= shape.IsValueType ? uMask : 0;
                            break;
                        case "byref" or "pinned" or "nummods" or "attrs":
                            mask |= uMask;
                            break;
                        case "type" when shape.TypeEnum is { } typeEnum:
                            mask |= uMask;
                            value |= ((ulong)typeEnum << BitShiftOf(member)) & uMask;
                            break;
                    }
                }

                if (mask != 0)
                {
                    yield return (byval.Offset + group.Key.Offset, group.Key.Size, value, mask);
                }
            }
        }
    }

    private RuntimeStructureMember? Scalar(string name) =>
        _klass.Member(name) is { IsBitField: false, Size: > 0 and <= 8 } member ? member : null;
}
