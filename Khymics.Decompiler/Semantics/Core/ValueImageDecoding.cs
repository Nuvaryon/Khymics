using System.Buffers.Binary;
using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 值类型的一段字节像（小端，从值的起点算）按 metadata 布局解成字面量。
///
/// AAPCS64 里不超过 8 字节的复合类型按内存布局装进一个通用寄存器（§6.8.2 C.12 起按 doubleword 从内存复制），
/// 往值类型里 <c>strb</c> / <c>strh</c> / <c>str w</c> / <c>str x</c> 写的就是这颗值从起点开始的那几个字节：clang 把
/// <c>m_Settings = new Settings { excludeSkybox = true }</c> 写成 <c>mov w8, #1; strb w8, [x0, #0x11]</c>，把
/// <c>{ shutterAngle = 270f, sampleCount = 10 }</c> 的前 8 字节拼成一个 <c>movz / movk</c> 立即数再 <c>stur x8</c>，
/// 返回值、按值传的实参同样是这几个字节。
///
/// 字段按类型读：bool 只认 0 / 1，整数 / 字符 / 枚举按宽度，float / double 按 IEEE 位型（立即数的位就是源码字面量的位），
/// 引用 / 指针只认全 0（null），嵌套值类型递归。字段之间的填充字节必须是 0、字段不能重叠（显式布局的联合不解），
/// 否则说明布局没对上，返回 null。只依据 ISA / ABI 与 metadata 布局。
/// </summary>
public static class ValueImageDecoding
{
    private const int MaxDepth = 8;

    /// <summary>标量定义后宽写的字节像。高位只由指令证明，SSA 类型冲突不改变低位立即数。</summary>
    internal static SemanticExpression? ZeroExtendedValue(
        TypeKey owner, SemanticExpression low, int zeroFrom, int writeWidth,
        IInstanceFieldLookup fields, TypeKey context, EvidenceSet evidence, int pointerSize)
    {
        if (zeroFrom <= 0 || zeroFrom >= writeWidth || writeWidth > 16
            || fields.UnboxedInstanceSize(owner, context) is not int size
            || size < zeroFrom || size > writeWidth)
        {
            return null;
        }

        if (low is SemanticExpression.Constant { Type: TypeConstraint.Conflict, Value: int or uint or long or ulong } raw
            && zeroFrom is 4 or 8 && (zeroFrom == 4 || raw.Value is long or ulong))
        {
            low = raw with { Type = new TypeConstraint.Integer(zeroFrom * 8, Signedness.Unknown, raw.Evidence) };
        }

        if (TryImage(low, out var image, out var defined) && defined >= zeroFrom)
        {
            Span<byte> bytes = stackalloc byte[size];
            bytes.Clear();
            image.AsSpan(0, zeroFrom).CopyTo(bytes);
            return Whole(owner, bytes, fields, context, evidence, pointerSize);
        }

        if (low.Type is not TypeConstraint.Float { Width: var bits }
            || bits != zeroFrom * 8
            || fields.FindInstanceField(owner, 0, context) is not { Type: TypeConstraint.Float field } head
            || field.Width != bits)
        {
            return null;
        }

        return new SemanticExpression.NewObject(
            owner, [low], new TypeConstraint.ManagedValue(owner, evidence), evidence, [head.Type])
        {
            Members = [head.Key]
        };
    }

    /// <summary>落在写入那一段里的一个标量字段：沿路的字段链（外层在前）与它的字面量。</summary>
    public sealed record Leaf(ImmutableArray<ValueTypeField> Path, SemanticExpression Value);

    /// <summary>
    /// 是不是按字段组成的值类型（结构体）：不是枚举、不是 System 的基元，布局与体积都量得出；没有实例字段的空结构体也算。
    /// </summary>
    public static bool IsAggregate(TypeKey type, IInstanceFieldLookup fields, TypeKey? context = null) =>
        !IsPrimitive(type)
        && fields.IsValueType(type, context) == true
        && fields.UnboxedInstanceSize(type, context) is > 0
        && (fields.ValueTypeInstanceFields(type, context) is { Length: > 0 } layout && !IsEnumLayout(layout)
            || IsEmpty(type, fields, context));

    /// <summary>
    /// 没有实例字段的结构体（字段表完整且为空）：CLR / il2cpp 给它 1 字节，这个字节不属于任何字段，内容不可观察，
    /// 任何字节像都是 <c>default(T)</c>。
    /// </summary>
    private static bool IsEmpty(TypeKey type, IInstanceFieldLookup fields, TypeKey? context) =>
        fields.CompleteUnboxedInstanceFields(type, context) is { Count: 0 };

    /// <summary>
    /// 整颗值：<paramref name="bytes"/> 至少覆盖整个值，写成对象初始化器 <c>new T { 成员 = 字面量, … }</c>。
    /// 0 值成员省掉（初始化器从零开始）；全是 0 时是 <c>default(T)</c>（<c>Default</c> 占位）。
    /// </summary>
    public static SemanticExpression? Whole(
        TypeKey type,
        ReadOnlySpan<byte> bytes,
        IInstanceFieldLookup fields,
        TypeKey? context,
        EvidenceSet evidence,
        int pointerSize = 8) =>
        Whole(type, bytes, fields, context, evidence, 0, pointerSize);

    /// <summary>
    /// 只写了前 <paramref name="bytes"/>.Length 字节：这一段里每个标量字段各自的字面量（0 也算，那是一次真实的写）。
    /// 有字段跨出这一段、或这一段超出值的体积时返回 null。
    /// </summary>
    public static ImmutableArray<Leaf>? Prefix(
        TypeKey type,
        ReadOnlySpan<byte> bytes,
        IInstanceFieldLookup fields,
        TypeKey? context,
        EvidenceSet evidence,
        int pointerSize = 8) =>
        Window(type, 0, bytes, fields, context, evidence, pointerSize);

    /// <summary>
    /// 只写了从 <paramref name="start"/> 起的 <paramref name="bytes"/>.Length 字节（<c>stur q0, [x0, #0x14]</c> 写进对象里那颗值的
    /// 一段）：这一段里每个标量字段各自的字面量。段两端都得落在字段边界上（字段不能跨出这一段）、段里的填充得是 0、
    /// 段不能超出值的体积，否则返回 null。<see cref="Prefix"/> 是 <paramref name="start"/> 为 0 的情形。
    /// </summary>
    public static ImmutableArray<Leaf>? Window(
        TypeKey type,
        int start,
        ReadOnlySpan<byte> bytes,
        IInstanceFieldLookup fields,
        TypeKey? context,
        EvidenceSet evidence,
        int pointerSize = 8)
    {
        if (start < 0 || fields.UnboxedInstanceSize(type, context) is not int size || start + bytes.Length > size)
        {
            return null;
        }

        var leaves = ImmutableArray.CreateBuilder<Leaf>();
        var covered = new bool[bytes.Length];
        return Flatten(type, 0, [], start, bytes, covered, fields, context, evidence, leaves, 0, pointerSize)
               && Padding(bytes, covered)
            ? leaves.ToImmutable()
            : null;
    }

    /// <summary>
    /// 同 <see cref="Window(TypeKey, int, ReadOnlySpan{byte}, IInstanceFieldLookup, TypeKey?, EvidenceSet)"/>，字段表由调用方给出：
    /// 类的静态存储（<c>klass-&gt;static_fields</c>）没有值类型那样的布局入口，只有一张完整的字段表（位移从存储起点算）。
    /// 字段不能跨出这一段、段里不属于任何字段的字节得是 0，否则返回 null。
    /// </summary>
    public static ImmutableArray<Leaf>? Window(
        ImmutableArray<ValueTypeField> layout,
        int start,
        ReadOnlySpan<byte> bytes,
        IInstanceFieldLookup fields,
        TypeKey? context,
        EvidenceSet evidence)
    {
        if (start < 0)
        {
            return null;
        }

        var leaves = ImmutableArray.CreateBuilder<Leaf>();
        var covered = new bool[bytes.Length];
        return FlattenLayout(layout, 0, [], start, bytes, covered, fields, context, evidence, leaves, 0)
               && Padding(bytes, covered)
            ? leaves.ToImmutable()
            : null;
    }

    /// <summary>
    /// 对象里从 <paramref name="start"/>（与 <see cref="IInstanceFieldLookup.FindInstanceField"/> 同一口径的位移）起的一段字节像：
    /// 一个整数立即数一次写了好几个相邻实例字段（构造把 <c>pointerLoopDelay = 1f; pointerMoveEase = EaseInOutCubic</c> 的初值并成
    /// 一个 <c>str x8</c>）。从起点起按布局依次取紧挨着的字段铺满这一段，各按类型解字面量。中途有不是字段起点的字节
    /// （填充，或没登记的字段——当成填充会把它的写悄悄丢掉）、字段宽度量不出、标量跨出这一段、位型对不上字段类型都返回 null。
    /// </summary>
    public static ImmutableArray<Leaf>? Adjacent(
        TypeKey owner,
        long start,
        ReadOnlySpan<byte> bytes,
        IInstanceFieldLookup fields,
        EvidenceSet evidence)
    {
        var layout = ImmutableArray.CreateBuilder<ValueTypeField>();
        for (var covered = 0; covered < bytes.Length;)
        {
            if (fields.FindInstanceField(owner, start + covered, owner) is not { } next
                || Width(next.Type, fields, owner) is not int width)
            {
                return null;
            }

            layout.Add(new ValueTypeField(next.Key, covered, next.Type));
            covered += width;
        }

        return Window(layout.ToImmutable(), 0, bytes, fields, owner, evidence);
    }

    /// <summary>
    /// 整数立即数的字节像：64 位常量是整个寄存器；32 位常量来自 W 寄存器的写，高 32 位按 ISA 清零；
    /// 更窄的只有自己那几个字节有定义。<paramref name="defined"/> 是有定义的字节数。
    /// 常量池读出的 <c>ldr d</c> 两格字面量（<see cref="ConstantPoolFolding"/> 写成两条 32 位 lane 的 <c>insert.compound_part</c>）
    /// 也是 8 个有定义的字节：低 lane 在低地址，float 按 IEEE 位型、整数按 32 位补码。
    /// </summary>
    public static bool TryImage(SemanticExpression value, out byte[] image, out int defined)
    {
        image = [];
        defined = 0;
        if (TryInsertChainImage(value, out var inserted, out var insertedBytes))
        {
            image = inserted;
            defined = insertedBytes;
            return true;
        }

        // 一个常量广播进 d / q 寄存器的各元素（`movi v0.2s, #5` / `movi v0.4s, #0`）：元素宽是降层按排列记的（未记时按 4 字节字），
        // 铺满 8 字节（d）或 16 字节（q）的字节像。
        if (value is SemanticExpression.RuntimeIntrinsic
            {
                Name: "arm64.lane_splat",
                Arguments: [SemanticExpression.Constant element],
                AccessWidth: var rawElementBytes,
                Type: TypeConstraint.Float { Width: 64 or 128 } or TypeConstraint.Integer { Width: 64 or 128 }
            })
        {
            var totalBytes = value.Type is TypeConstraint.Float { Width: 128 } or TypeConstraint.Integer { Width: 128 } ? 16 : 8;
            var elementBytes = rawElementBytes is 1 or 2 or 4 or 8
                ? rawElementBytes
                : rawElementBytes == 0 && (element.Value is float || SemanticConstants.TryInt64(element, out var splatInt) && splatInt is >= int.MinValue and <= uint.MaxValue)
                    ? 4
                    : 0;
            if (elementBytes is 1 or 2 or 4 or 8 && SplatElementBits(element, elementBytes) is { } elementBits)
            {
                image = new byte[totalBytes];
                for (var offset = 0; offset < totalBytes; offset += elementBytes)
                {
                    for (var index = 0; index < elementBytes; index++)
                    {
                        image[offset + index] = (byte)(elementBits >> (index * 8));
                    }
                }

                defined = totalBytes;
                return true;
            }
        }

        // 浮点立即数（常量池读出的 `ldr d` 按用处定成了 double：g1 DiggerRuntimeUsageExample..ctor 的 0x3F000000_40800000
        // 是 4f 与 0.5f 两格）：IEEE 位型就是写进去的字节。只认按类型宽度写下去的那几个字节。
        if (value is SemanticExpression.Constant { Value: float or double, Type: TypeConstraint.Float { Width: 32 or 64 } floatType } floating)
        {
            var real = Convert.ToDouble(floating.Value, System.Globalization.CultureInfo.InvariantCulture);
            image = new byte[8];
            BinaryPrimitives.WriteUInt64LittleEndian(
                image,
                floatType.Width == 64 ? BitConverter.DoubleToUInt64Bits(real) : BitConverter.SingleToUInt32Bits((float)real));
            defined = floatType.Width / 8;
            return true;
        }

        if (value is SemanticExpression.Constant { Type: TypeConstraint.Unknown, Value: sbyte or byte or short or ushort or int or uint or long or ulong } untypedConstant
            && SemanticConstants.TryInt64(untypedConstant, out var untypedSigned))
        {
            defined = 8;
            image = new byte[8];
            BinaryPrimitives.WriteUInt64LittleEndian(image, unchecked((ulong)untypedSigned));
            return true;
        }

        if (value is not SemanticExpression.Constant { Type: TypeConstraint.Integer { Width: var width, IsCharacter: false } }
            || value is SemanticExpression.Constant { Value: bool or char or float or double or string or null }
            || !SemanticConstants.TryInt64(value, out var signed))
        {
            return false;
        }

        ulong bits;
        switch (width)
        {
            case 128:
                if (signed == 0)
                {
                    image = new byte[16];
                    defined = 16;
                    return true;
                }

                if (unchecked((ulong)signed) == ulong.MaxValue)
                {
                    image = new byte[16];
                    Array.Fill(image, (byte)0xFF);
                    defined = 16;
                    return true;
                }

                return false;
            case 64:
                bits = unchecked((ulong)signed);
                defined = 8;
                break;
            case 32:
                bits = unchecked((uint)signed);
                defined = 8;
                break;
            case 16:
                bits = unchecked((ushort)signed);
                defined = 2;
                break;
            case 8:
                bits = unchecked((byte)signed);
                defined = 1;
                break;
            default:
                return false;
        }

        image = new byte[8];
        BinaryPrimitives.WriteUInt64LittleEndian(image, bits);
        return true;
    }

    /// <summary>广播的那个元素的位：整数立即数取低 <paramref name="elementBytes"/> 字节；浮点立即数只认宽度对得上的（float 4、double 8）。</summary>
    internal static ulong? SplatElementBits(SemanticExpression.Constant element, int elementBytes) =>
        element.Value switch
        {
            float single when elementBytes == 4 => BitConverter.SingleToUInt32Bits(single),
            double real when elementBytes == 8 => BitConverter.DoubleToUInt64Bits(real),
            float or double or bool or char or string or null => null,
            // 整数值就是位型，约束是不是浮点或未定型都一样（`fmov v0.2s, #1.0` 降层成 lane_splat(0x3F800000)，约束定成了 float）。
            _ when element.Type is TypeConstraint.Integer or TypeConstraint.Float or TypeConstraint.Unknown && SemanticConstants.TryInt64(element, out var integer) =>
                elementBytes == 8 ? unchecked((ulong)integer) : unchecked((ulong)integer) & ((1UL << (elementBytes * 8)) - 1),
            _ => null
        };

    /// <summary>常量链 <c>insert.compound_part(…insert.compound_part(0, i0, c0)…, ik, ck)</c> 拼出的 8 字节（d）或 16 字节（q）小端字节像。</summary>
    private static bool TryInsertChainImage(SemanticExpression value, out byte[] image, out int defined)
    {
        image = [];
        defined = 0;
        if (value is not SemanticExpression.RuntimeIntrinsic { Name: "insert.compound_part" })
        {
            return false;
        }

        var lanes = new Dictionary<long, (ulong Bits, int Bytes)>();
        var current = value;
        var maxEnd = 0L;
        for (var depth = 0; depth < 16 && current is SemanticExpression.RuntimeIntrinsic { Name: "insert.compound_part", Arguments: [var host, var indexExpr, var laneExpr] } insert; depth++)
        {
            if (!SemanticConstants.TryInt64(indexExpr, out var index)
                || index is < 0 or > 3
                || LaneBits(laneExpr, insert.AccessWidth) is not var (bits, bytes)
                || (index + 1) * bytes > 16)
            {
                return false;
            }

            lanes.TryAdd(index, (bits, bytes));
            maxEnd = Math.Max(maxEnd, (index + 1) * bytes);
            current = host;
        }

        if (lanes.Count == 0
            || !SemanticConstants.TryInt64(current, out var seed)
            || seed != 0
            || lanes.Values.Select(item => item.Bytes).Distinct().Count() != 1)
        {
            return false;
        }

        var total = value.Type is TypeConstraint.Float { Width: 128 } or TypeConstraint.Integer { Width: 128 } || maxEnd > 8 ? 16 : 8;
        image = new byte[total];
        foreach (var (index, (bits, bytes)) in lanes)
        {
            var at = (int)(index * bytes);
            if (bytes == 8)
            {
                BinaryPrimitives.WriteUInt64LittleEndian(image.AsSpan(at), bits);
            }
            else
            {
                BinaryPrimitives.WriteUInt32LittleEndian(image.AsSpan(at), unchecked((uint)bits));
            }
        }

        defined = total;
        return true;

        static (ulong Bits, int Bytes)? LaneBits(SemanticExpression lane, int accessWidth) => lane switch
        {
            SemanticExpression.Constant { Value: float single } when accessWidth is 0 or 4 =>
                (BitConverter.SingleToUInt32Bits(single), 4),
            SemanticExpression.Constant { Value: double real } when accessWidth is 0 or 8 =>
                (BitConverter.DoubleToUInt64Bits(real), 8),
            SemanticExpression.Constant { Type: TypeConstraint.Integer { Width: var bitsWidth, IsCharacter: false }, Value: not (bool or char or string or null) } constant
                when SemanticConstants.TryInt64(constant, out var integer) =>
                accessWidth == 8 || (accessWidth == 0 && bitsWidth == 64 && (integer < int.MinValue || integer > uint.MaxValue))
                    ? (unchecked((ulong)integer), 8)
                    : (accessWidth is 0 or 4) && integer is >= int.MinValue and <= uint.MaxValue
                        ? (unchecked((uint)integer), 4)
                        : null,
            _ => null
        };
    }

    private static SemanticExpression? Whole(
        TypeKey type,
        ReadOnlySpan<byte> bytes,
        IInstanceFieldLookup fields,
        TypeKey? context,
        EvidenceSet evidence,
        int depth,
        int pointerSize = 8)
    {
        if (depth > MaxDepth
            || !IsAggregate(type, fields, context)
            || fields.UnboxedInstanceSize(type, context) is not int size
            || bytes.Length < size)
        {
            return null;
        }

        if (IsEmpty(type, fields, context))
        {
            return new SemanticExpression.RuntimeIntrinsic("Default", [], new TypeConstraint.ManagedValue(type, evidence), evidence);
        }

        if (fields.ValueTypeInstanceFields(type, context) is not { } layout)
        {
            return null;
        }

        var covered = new bool[size];
        var members = ImmutableArray.CreateBuilder<FieldKey>();
        var values = ImmutableArray.CreateBuilder<SemanticExpression>();
        var types = ImmutableArray.CreateBuilder<TypeConstraint>();
        foreach (var field in layout)
        {
            if (Width(field.Type, fields, context, pointerSize) is not int width
                || field.Offset < 0
                || field.Offset + width > size
                || !Cover(covered, field.Offset, width))
            {
                return null;
            }

            var slice = bytes.Slice(field.Offset, width);
            var value = Nested(field.Type, fields, context) is { } nested
                ? Whole(nested, slice, fields, context, evidence, depth + 1, pointerSize)
                : Scalar(field.Type, slice, fields, context, evidence, pointerSize);
            if (value is null)
            {
                return null;
            }

            if (slice.ContainsAnyExcept((byte)0))
            {
                members.Add(field.Key);
                values.Add(value);
                types.Add(field.Type);
            }
        }

        if (!Padding(bytes[..size], covered))
        {
            return null;
        }

        if (members.Count == 0)
        {
            return new SemanticExpression.RuntimeIntrinsic("Default", [], new TypeConstraint.ManagedValue(type, evidence), evidence);
        }

        return new SemanticExpression.NewObject(
            type,
            values.ToImmutable(),
            new TypeConstraint.ManagedValue(type, evidence),
            evidence,
            types.ToImmutable())
        {
            Members = members.ToImmutable()
        };
    }

    /// <param name="window"><paramref name="bytes"/> 在这颗最外层值里的起点；<paramref name="covered"/> 按段内下标记。</param>
    private static bool Flatten(
        TypeKey type,
        int origin,
        ImmutableArray<ValueTypeField> path,
        int window,
        ReadOnlySpan<byte> bytes,
        bool[] covered,
        IInstanceFieldLookup fields,
        TypeKey? context,
        EvidenceSet evidence,
        ImmutableArray<Leaf>.Builder leaves,
        int depth,
        int pointerSize = 8)
    {
        if (depth > MaxDepth || !IsAggregate(type, fields, context))
        {
            return false;
        }

        if (IsEmpty(type, fields, context))
        {
            return true;
        }

        return fields.ValueTypeInstanceFields(type, context) is { } layout
            && FlattenLayout(layout, origin, path, window, bytes, covered, fields, context, evidence, leaves, depth, pointerSize);
    }

    private static bool FlattenLayout(
        ImmutableArray<ValueTypeField> layout,
        int origin,
        ImmutableArray<ValueTypeField> path,
        int window,
        ReadOnlySpan<byte> bytes,
        bool[] covered,
        IInstanceFieldLookup fields,
        TypeKey? context,
        EvidenceSet evidence,
        ImmutableArray<Leaf>.Builder leaves,
        int depth,
        int pointerSize = 8)
    {
        foreach (var field in layout)
        {
            // 起点在这一段之后的字段碰不到这一段，宽度量不量得出都无所谓（静态存储里常有别的泛型字段）。
            if (field.Offset >= 0 && origin + field.Offset >= window + bytes.Length)
            {
                continue;
            }

            if (Width(field.Type, fields, context, pointerSize) is not int width || field.Offset < 0)
            {
                return false;
            }

            var start = origin + field.Offset;
            var end = start + width;
            if (end <= window)
            {
                continue;
            }

            // 嵌套值往里拆到标量；写入那一段的两端可以落在它内部（内层字段同样不许跨出去）。
            if (Nested(field.Type, fields, context) is { } nested)
            {
                if (!Flatten(nested, start, path.Add(field), window, bytes, covered, fields, context, evidence, leaves, depth + 1, pointerSize))
                {
                    return false;
                }

                continue;
            }

            if (start < window || end > window + bytes.Length || !Cover(covered, start - window, width))
            {
                return false;
            }

            if (Scalar(field.Type, bytes.Slice(start - window, width), fields, context, evidence, pointerSize) is not { } value)
            {
                return false;
            }

            leaves.Add(new Leaf(path.Add(field), value));
        }

        return true;
    }

    /// <summary>字段 [start, start + width) 还没被别的字段占过；占上。</summary>
    private static bool Cover(bool[] covered, int start, int width)
    {
        for (var index = start; index < start + width; index++)
        {
            if (index >= covered.Length || covered[index])
            {
                return false;
            }

            covered[index] = true;
        }

        return true;
    }

    /// <summary>不属于任何字段的字节（填充）必须是 0。</summary>
    private static bool Padding(ReadOnlySpan<byte> bytes, bool[] covered)
    {
        for (var index = 0; index < bytes.Length && index < covered.Length; index++)
        {
            if (!covered[index] && bytes[index] != 0)
            {
                return false;
            }
        }

        return true;
    }

    private static TypeKey? Nested(TypeConstraint type, IInstanceFieldLookup fields, TypeKey? context) =>
        type is TypeConstraint.ManagedValue { Type: { } key } && IsAggregate(key, fields, context) ? key : null;

    private static int? Width(TypeConstraint type, IInstanceFieldLookup fields, TypeKey? context, int pointerSize = 8) =>
        type switch
        {
            TypeConstraint.Integer { Width: 1 } => 1,
            TypeConstraint.Integer { Width: 8 or 16 or 32 or 64 } integer => integer.Width / 8,
            TypeConstraint.Float { Width: 32 or 64 } floating => floating.Width / 8,
            TypeConstraint.Enum { Underlying.Width: 8 or 16 or 32 or 64 } enumeration => enumeration.Underlying.Width / 8,
            TypeConstraint.ManagedReference or TypeConstraint.ManagedByRef or TypeConstraint.NativePointer => pointerSize,
            TypeConstraint.ManagedValue { Type: { } key } => PrimitiveWidth(key, pointerSize) ?? fields.UnboxedInstanceSize(key, context),
            _ => null
        };

    private static SemanticExpression? Scalar(
        TypeConstraint type,
        ReadOnlySpan<byte> bytes,
        IInstanceFieldLookup fields,
        TypeKey? context,
        EvidenceSet evidence,
        int pointerSize = 8)
    {
        switch (type)
        {
            case TypeConstraint.Integer { Width: 1 }:
            case TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Boolean" } }:
                return bytes[0] <= 1 ? new SemanticExpression.Constant(bytes[0] != 0, type, evidence) : null;
            case TypeConstraint.Integer { Width: var width, Signedness: var signedness }:
                return new SemanticExpression.Constant(Integer(bytes, width / 8, signedness != Signedness.Unsigned), type, evidence);
            case TypeConstraint.Float { Width: 32 }:
                return new SemanticExpression.Constant(
                    BitConverter.Int32BitsToSingle(BinaryPrimitives.ReadInt32LittleEndian(bytes)), type, evidence);
            case TypeConstraint.Float { Width: 64 }:
                return new SemanticExpression.Constant(
                    BitConverter.Int64BitsToDouble(BinaryPrimitives.ReadInt64LittleEndian(bytes)), type, evidence);
            case TypeConstraint.Enum { Underlying: var underlying }:
                return new SemanticExpression.Constant(
                    Integer(bytes, underlying.Width / 8, underlying.Signedness != Signedness.Unsigned), type, evidence);
            case TypeConstraint.ManagedReference or TypeConstraint.ManagedByRef or TypeConstraint.NativePointer:
                return bytes.ContainsAnyExcept((byte)0) ? null : new SemanticExpression.Constant(null, type, evidence);
            case TypeConstraint.ManagedValue { Type: { } key } when PrimitiveScalar(key, evidence, pointerSize) is { } primitive:
                return Scalar(primitive, bytes, fields, context, evidence, pointerSize) is SemanticExpression.Constant constant
                    ? constant with { Type = type }
                    : null;
            case TypeConstraint.ManagedValue { Type: { } key }
                when fields.ValueTypeInstanceFields(key, context) is { Length: 1 } layout && IsEnumLayout(layout):
                return Scalar(layout[0].Type, bytes, fields, context, evidence, pointerSize) is SemanticExpression.Constant value
                    ? value with { Type = type }
                    : null;
            default:
                return null;
        }
    }

    /// <summary>一个标量 / 枚举槽按它的类型读 <paramref name="bytes"/> 得到的字面量；类型不在此列、位型对不上（bool 不是 0 / 1、引用不是全 0）时为 null。</summary>
    internal static SemanticExpression? Literal(
        TypeConstraint type,
        ReadOnlySpan<byte> bytes,
        IInstanceFieldLookup fields,
        TypeKey? context,
        EvidenceSet evidence,
        int pointerSize = 8) =>
        Scalar(type, bytes, fields, context, evidence, pointerSize);

    private static long Integer(ReadOnlySpan<byte> bytes, int width, bool signed) =>
        (width, signed) switch
        {
            (1, true) => (sbyte)bytes[0],
            (1, false) => bytes[0],
            (2, true) => BinaryPrimitives.ReadInt16LittleEndian(bytes),
            (2, false) => BinaryPrimitives.ReadUInt16LittleEndian(bytes),
            (4, true) => BinaryPrimitives.ReadInt32LittleEndian(bytes),
            (4, false) => BinaryPrimitives.ReadUInt32LittleEndian(bytes),
            _ => BinaryPrimitives.ReadInt64LittleEndian(bytes)
        };

    /// <summary>枚举的实例布局只有一个 <c>value__</c>。</summary>
    internal static bool IsEnumLayout(ImmutableArray<ValueTypeField> layout) =>
        layout is [{ Key.Name: "value__" }];

    private static bool IsPrimitive(TypeKey type) => PrimitiveWidth(type) is not null;

    private static int? PrimitiveWidth(TypeKey type, int pointerSize = 8) =>
        type is { Namespace: "System", GenericArguments.IsDefaultOrEmpty: true }
            ? type.Name switch
            {
                "Boolean" or "Byte" or "SByte" => 1,
                "Char" or "Int16" or "UInt16" => 2,
                "Int32" or "UInt32" or "Single" => 4,
                "IntPtr" or "UIntPtr" => pointerSize,
                "Int64" or "UInt64" or "Double" => 8,
                _ => null
            }
            : null;

    private static TypeConstraint? PrimitiveScalar(TypeKey type, EvidenceSet evidence, int pointerSize = 8) =>
        type is { Namespace: "System", GenericArguments.IsDefaultOrEmpty: true }
            ? type.Name switch
            {
                "Byte" => new TypeConstraint.Integer(8, Signedness.Unsigned, evidence),
                "SByte" => new TypeConstraint.Integer(8, Signedness.Signed, evidence),
                "Char" => new TypeConstraint.Integer(16, Signedness.Unsigned, evidence, IsCharacter: true),
                "Int16" => new TypeConstraint.Integer(16, Signedness.Signed, evidence),
                "UInt16" => new TypeConstraint.Integer(16, Signedness.Unsigned, evidence),
                "Int32" => new TypeConstraint.Integer(32, Signedness.Signed, evidence),
                "UInt32" => new TypeConstraint.Integer(32, Signedness.Unsigned, evidence),
                "IntPtr" => new TypeConstraint.Integer(pointerSize * 8, Signedness.Signed, evidence),
                "UIntPtr" => new TypeConstraint.Integer(pointerSize * 8, Signedness.Unsigned, evidence),
                "Int64" => new TypeConstraint.Integer(64, Signedness.Signed, evidence),
                "UInt64" => new TypeConstraint.Integer(64, Signedness.Unsigned, evidence),
                "Single" => new TypeConstraint.Float(32, evidence),
                "Double" => new TypeConstraint.Float(64, evidence),
                _ => null
            }
            : null;
}
