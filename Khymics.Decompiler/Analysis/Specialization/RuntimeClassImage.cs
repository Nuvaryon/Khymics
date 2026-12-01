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
    bool? HasInlineArray = null);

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

    private RuntimeClassImage(RuntimeStructure klass, RuntimeStructure? type, RuntimeStructure? field, long pointerSize, long objectHeader)
    {
        _klass = klass;
        _type = type;
        _field = field;
        _pointerSize = pointerSize;
        _objectHeader = objectHeader;
    }

    public static RuntimeClassImage? Create(Il2CppRuntimeLayout? layout)
    {
        if (layout?.Structures is not { } model
            || model.Find("Il2CppClass") is not { } klass
            || layout.ObjectHeaderSize is not { } header)
        {
            return null;
        }

        return new RuntimeClassImage(klass, model.Find("Il2CppType"), model.Find("FieldInfo"), layout.PointerSize, header);
    }

    /// <summary><c>Il2CppClass.fields</c> 的位移（这个类的 <c>FieldInfo</c> 表）。</summary>
    public long? ClassFields => _klass.Member("fields") is { IsBitField: false } fields ? fields.Offset : null;

    /// <summary><c>FieldInfo</c> 的大小与它的 <c>offset</c> 成员（字段在对象里的位移）。</summary>
    public (long Size, RuntimeStructureMember Offset)? FieldInfo =>
        _field is { Size: > 0 } info && info.Member("offset") is { IsBitField: false, Size: > 0 and <= 8 } offset
            ? (info.Size, offset)
            : null;

    /// <summary>
    /// 形状为 <paramref name="shape"/> 的类，它的 <c>Il2CppClass</c> 在 <c>[offset, offset + size)</c> 上的已知位（小端拼成一个整数）。
    /// <paramref name="exact"/> 为假表示这个类只知道是「静态类型为它的某个对象的运行期类」：只有不随派生变化的量（数组元素宽）才算已知。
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

                var shift = (int)at * 8;
                value |= ((unitValue >> shift) & 0xFF) << (index * 8);
                mask |= ((unitMask >> shift) & 0xFF) << (index * 8);
            }
        }

        return mask == 0 ? null : new KnownBits(value & mask, mask);
    }

    private IEnumerable<(long Offset, int Size, ulong Value, ulong Mask)> Units(ClassShape shape, bool exact)
    {
        if (shape is { IsArray: true, ElementSize: { } element } && Scalar("element_size") is { } elementSize)
        {
            yield return (elementSize.Offset, elementSize.Size, (ulong)element, elementSize.UnitMask);
        }

        if (!exact)
        {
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

        // Il2CppClass 自身的静态类型位域（enumtype / nullabletype / is_byref_like / is_generic）：
        // 引用类型（包括 FGS 按引用实例化的 T）前三者恒为 0；具体值类型按 metadata 事实回答。
        // 运行期初始化状态位（initialized / has_cctor / size_inited……）不属静态形状，不在此列。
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
                    "enumtype" => isEnum,
                    "nullabletype" => isNullable,
                    "isbyreflike" => isByRefLike,
                    "isgeneric" => isGeneric,
                    "hasinlinearray" => hasInlineArray,
                    _ => null
                };
                if (bit is { } knownBit)
                {
                    mask |= member.UnitMask;
                    if (knownBit)
                    {
                        value |= member.UnitMask;
                    }
                }
            }

            if (mask != 0)
            {
                yield return (group.Key.Offset, group.Key.Size, value, mask);
            }
        }

        // byval_arg 是这个类自己的 Il2CppType：不是 byref、不是 pinned、没有修饰符、不带字段属性；valuetype 即是否值类型。
        // type（Il2CppTypeEnum）形状定不了，不算已知。
        if (_klass.Member("byval_arg") is { } byval && _type is not null)
        {
            foreach (var group in _type.Members.Where(member => member.IsBitField).GroupBy(member => (member.Offset, member.Size)))
            {
                ulong value = 0;
                ulong mask = 0;
                foreach (var member in group)
                {
                    switch (RuntimeStructureModel.Normalize(member.Name))
                    {
                        case "valuetype":
                            mask |= member.UnitMask;
                            value |= shape.IsValueType ? member.UnitMask : 0;
                            break;
                        case "byref" or "pinned" or "nummods" or "attrs":
                            mask |= member.UnitMask;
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
