using System.Collections.Immutable;
using System.Globalization;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics.Analyst;

/// <summary>一次访存：地址的线性形与字节数。</summary>
internal sealed record MemoryAccess(AddressForm Address, int Width, string Text);

/// <summary>
/// 核对模型的改写和残留在机器语义上是同一回事。
/// 残留一侧：地址 = 实参（值之后的那几个）之和，宽度来自指令本身（<see cref="ResidueShape"/>）。
/// 提案一侧：字段 = 接收者 + 元数据位移，数组元素 = 数组 + 元素区起点 + 下标×元素大小，Length = 数组 + 长度位移。
/// 两边化成 <see cref="AddressForm"/> 逐项相等、宽度相等、写进去的每个字节来自同一颗值，才算对上。
/// 不认任何访问形状；对不上时返回给模型看的原因。
/// </summary>
internal sealed class ProposalVerifier
{
    private readonly IReadOnlyDictionary<int, SemanticExpression> _definitions;
    private readonly IAnalystCatalog _catalog;
    private readonly IInstanceFieldLookup _lookup;
    private readonly TypeKey _context;
    private readonly Func<SemanticExpression, string> _render;
    private readonly int _pointerSize;

    public ProposalVerifier(
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IAnalystCatalog catalog,
        IInstanceFieldLookup lookup,
        TypeKey context,
        Func<SemanticExpression, string> render,
        int pointerSize = 0)
    {
        _definitions = definitions;
        _catalog = catalog;
        _lookup = lookup;
        _context = context;
        _render = render;
        _pointerSize = pointerSize > 0
            ? pointerSize
            : lookup is IAbiLayoutClassifier abi && abi.PointerSize > 0
                ? abi.PointerSize
                : 8;
    }

    /// <summary>读：提案必须是一次读（字段 / 数组元素 / Length），外层只允许不改位模式的转换。</summary>
    public string? VerifyLoad(MemoryAccess residue, TypeConstraint residueType, SemanticExpression proposal)
    {
        var read = StripBitPreservingConversion(proposal, residue.Width);
        if (Access(read, out var error) is not { } access)
        {
            return error ?? "答案 " + Describe(read) + " 不是一次内存读（字段、数组元素或 Length），或外层包含了会改变位模式的转换。";
        }

        if (!access.Address.SameAs(residue.Address))
        {
            return Mismatch(residue, access);
        }

        var isArrayLength = read is SemanticExpression.Field { Key.Name: "Length", Receiver: { } arr }
            && ManagedArrayType.IsArray(arr.Type);
        if (residue.Width > 0
            && (access.Width <= 0
                || (residue.Width != access.Width
                    && !(isArrayLength && residue.Width == _pointerSize))))
        {
            return "地址对上了，但宽度不对：残留读 " + residue.Width + " 字节，" + access.Text + " 占 " + access.Width + " 字节。";
        }

        if (Category(residueType) is { } wanted
            && Category(read.Type) is { } given
            && wanted != given)
        {
            return "地址和宽度对上了，但类型不对：残留的值按" + wanted + "用，" + access.Text + " 是" + given + "。";
        }

        return null;
    }

    /// <summary>
    /// 写：提案的每条赋值写一段字节，合起来必须恰好盖住残留写的那一段，不重不漏；
    /// 每段写进去的值必须就是残留在那几个字节上写的值。
    /// </summary>
    public string? VerifyStore(
        MemoryAccess residue,
        IReadOnlyList<(int Offset, int Width, SemanticExpression Value)> lanes,
        ImmutableArray<SemanticStatement> proposal)
    {
        var covered = new List<(long From, long To)>();
        foreach (var statement in proposal)
        {
            if (statement is not SemanticStatement.Assign assign)
            {
                return "写的残留只能改写成赋值语句。";
            }

            if (Access(assign.Target, out var error) is not { } target)
            {
                return error ?? "赋值目标 " + Describe(assign.Target) + " 不是字段、数组元素。";
            }

            if (!target.Address.TryDistance(residue.Address, out var start))
            {
                return Mismatch(residue, target);
            }

            if (target.Width <= 0)
            {
                return "量不出 " + target.Text + " 占几个字节。";
            }

            if (start < 0 || start + target.Width > residue.Width)
            {
                return target.Text + " 落在残留写的 [" + Hex(0) + "," + Hex(residue.Width) + ") 之外（相对位移 " + Hex(start) + "，宽 " + target.Width + "）。";
            }

            if (covered.Any(range => range.From < start + target.Width && start < range.To))
            {
                return target.Text + " 和前面的赋值写了同一段字节。";
            }

            covered.Add((start, start + target.Width));
            if (StoredAt(lanes, (int)start, target.Width) is not { } stored)
            {
                return "残留在相对位移 " + Hex(start) + " 起的 " + target.Width + " 个字节上写的不是一颗完整的值（跨了两个寄存器），这样拆不对。";
            }

            if (!SameValue(stored, assign.Value, target.Width))
            {
                return target.Text + " 那几个字节上，残留写的是 " + Describe(stored) + "，答案写的是 " + Describe(assign.Value) + "。";
            }
        }

        var total = covered.Sum(range => range.To - range.From);
        if (total != residue.Width)
        {
            return "残留一共写 " + residue.Width + " 字节，答案只写了 " + total + " 字节，还漏了一部分。";
        }

        return null;
    }

    /// <summary>残留在 [offset, offset+width) 上写的那颗值：恰好是某条 lane，或某条 128 位值里的一段。</summary>
    private SemanticExpression? StoredAt(
        IReadOnlyList<(int Offset, int Width, SemanticExpression Value)> lanes,
        int offset,
        int width)
    {
        foreach (var lane in lanes)
        {
            if (lane.Offset == offset && lane.Width == width)
            {
                return lane.Value;
            }

            if (offset >= lane.Offset && offset + width <= lane.Offset + lane.Width)
            {
                return Part(lane.Value, offset - lane.Offset, width);
            }
        }

        return null;
    }

    /// <summary>宽值（q 寄存器）里一段的值：整颗零、insert 进去的那条、整颗读回来的那一段内存。</summary>
    private SemanticExpression? Part(SemanticExpression value, int offset, int width)
    {
        for (var depth = 0; depth < 16; depth++)
        {
            if (SemanticConstants.TryInt64(value, out var constant) && constant == 0)
            {
                return value;
            }

            switch (value)
            {
                case SemanticExpression.Local local when _definitions.TryGetValue(local.Id, out var defined):
                    value = defined;
                    continue;
                case SemanticExpression.RuntimeIntrinsic { Name: "insert.compound_part", Arguments: [var whole, var index, var inserted] }
                    when SemanticConstants.TryInt64(index, out var lane):
                {
                    var laneWidth = InstanceWidthOf(inserted.Type);
                    if (laneWidth <= 0)
                    {
                        return null;
                    }

                    if (offset == lane * laneWidth && width == laneWidth)
                    {
                        return inserted;
                    }

                    if (offset < (lane + 1) * laneWidth && lane * laneWidth < offset + width)
                    {
                        return null;
                    }

                    value = whole;
                    continue;
                }

                // 每条 lane 都是同一个标量（dup / lane_splat）：任何一条 lane 都是它。
                case SemanticExpression.RuntimeIntrinsic { Name: "arm64.dup" or "arm64.lane_splat", Arguments: [var scalar, ..] }
                    when InstanceWidthOf(scalar.Type) is var scalarWidth && scalarWidth > 0:
                    return width == scalarWidth && offset % scalarWidth == 0 ? scalar : null;

                case SemanticExpression.RuntimeIntrinsic { Name: "load.compound" or "load.unknown" } load:
                {
                    if (TryLoadAddress(load) is not { } address)
                    {
                        return null;
                    }

                    return new SemanticExpression.RuntimeIntrinsic(
                        "analyst.read",
                        [new SemanticExpression.Constant(address.Offset(offset).ToString(), new TypeConstraint.Unknown(load.Evidence), load.Evidence)],
                        new TypeConstraint.Unknown(load.Evidence),
                        load.Evidence)
                    {
                        AccessWidth = width
                    };
                }
            }

            return null;
        }

        return null;
    }

    /// <summary>
    /// 两颗值在 <paramref name="width"/> 个字节上是否一样：同一颗 IR 值、按位相同的常数、同一处内存的读。
    /// 不改变这几个字节的转换（引用之间、同宽整数之间）看穿。
    /// </summary>
    private bool SameValue(SemanticExpression stored, SemanticExpression given, int width)
    {
        if (Bits(stored, width) is { } left && Bits(given, width) is { } right)
        {
            return left == right;
        }

        if (stored is SemanticExpression.RuntimeIntrinsic { Name: "analyst.read", Arguments: [SemanticExpression.Constant { Value: string key }] } read)
        {
            return Access(StripBitPreservingConversion(given, read.AccessWidth), out _) is { } access
                   && access.Width == read.AccessWidth
                   && access.Address.ToString() == key;
        }

        var a = Canonical(stored);
        var b = Canonical(StripBitPreservingConversion(given, width));
        if (Category(a.Type) is { } leftCat
            && Category(b.Type) is { } rightCat
            && leftCat != rightCat)
        {
            return false;
        }

        return AddressForm.AtomKey(a) == AddressForm.AtomKey(b)
               || (a is SemanticExpression.Local leftLocal && b is SemanticExpression.Local rightLocal && leftLocal.Id == rightLocal.Id);
    }

    private SemanticExpression Canonical(SemanticExpression value)
    {
        for (var depth = 0; depth < 8; depth++)
        {
            // 单赋值的局部拷贝看穿（v12 = v11）。
            if (value is SemanticExpression.Local local
                && _definitions.TryGetValue(local.Id, out var defined)
                && defined is SemanticExpression.Local or SemanticExpression.Parameter)
            {
                value = defined;
                continue;
            }

            if (value is SemanticExpression.Unary { Operator: "cast" or "sign_extend" or "truncate" } unary
                && WidthOf(unary.Type, _pointerSize) == WidthOf(unary.Operand.Type, _pointerSize)
                && SameBitCategory(unary.Operand.Type, unary.Type))
            {
                value = unary.Operand;
                continue;
            }

            return value;
        }

        return value;
    }

    /// <summary>常数、null、default、false 在 <paramref name="width"/> 个字节上的位模式。</summary>
    private static ulong? Bits(SemanticExpression value, int width)
    {
        var mask = width >= 8 ? ulong.MaxValue : (1UL << (width * 8)) - 1;
        switch (value)
        {
            case SemanticExpression.Unary { Operator: "cast" } cast:
                return CastBits(cast, width, mask);
            case SemanticExpression.RuntimeIntrinsic { Name: "Default", Arguments.Length: 0 }:
                return 0;
            case SemanticExpression.Constant { Value: null }:
                return 0;
            case SemanticExpression.Constant { Value: bool flag }:
                return flag ? 1UL : 0UL;
            case SemanticExpression.Constant { Value: float single }:
                return width == 8 ? BitConverter.DoubleToUInt64Bits(single) : BitConverter.SingleToUInt32Bits(single);
            case SemanticExpression.Constant { Value: double real } constant:
                return width == 4 || constant.Type is TypeConstraint.Float { Width: 32 }
                    ? BitConverter.SingleToUInt32Bits((float)real)
                    : BitConverter.DoubleToUInt64Bits(real);
            case SemanticExpression.Constant constant when SemanticConstants.TryInt64(constant, out var integer):
                return (ulong)integer & mask;
            default:
                return null;
        }
    }

    /// <summary>
    /// 显式类型转换的位模式：跨浮点和整数（如 <c>(float)1</c> = 0x3F800000 != 1UL）或窄化转换按真实 C# 数值转换语义求位型，
    /// 绝不盲目剥掉 <c>Unary("cast")</c>！
    /// </summary>
    private static ulong? CastBits(SemanticExpression.Unary cast, int width, ulong mask)
    {
        switch (cast.Type)
        {
            case TypeConstraint.Float { Width: var floatWidth }:
            {
                if (!TryConstantDouble(cast.Operand, out var numeric))
                {
                    return null;
                }

                return floatWidth == 64 || (floatWidth != 32 && width == 8)
                    ? BitConverter.DoubleToUInt64Bits(numeric) & mask
                    : BitConverter.SingleToUInt32Bits((float)numeric) & mask;
            }
            case TypeConstraint.Integer intType:
            {
                if (cast.Operand is SemanticExpression.Constant { Value: float single })
                {
                    return unchecked((ulong)(long)single) & mask;
                }

                if (cast.Operand is SemanticExpression.Constant { Value: double real })
                {
                    return unchecked((ulong)(long)real) & mask;
                }

                if (Bits(cast.Operand, width) is not { } raw)
                {
                    return null;
                }

                if (intType.Width is > 0 and < 64)
                {
                    var typeMask = (1UL << intType.Width) - 1;
                    raw &= typeMask;
                    if (intType.Signedness == Signedness.Signed && (raw & (1UL << (intType.Width - 1))) != 0)
                    {
                        raw |= ~typeMask;
                    }
                }

                return raw & mask;
            }
            default:
                return SameBitCategory(cast.Operand.Type, cast.Type) ? Bits(cast.Operand, width) : null;
        }
    }

    private static bool TryConstantDouble(SemanticExpression expression, out double value)
    {
        switch (expression)
        {
            case SemanticExpression.Constant { Value: float f }:
                value = f;
                return true;
            case SemanticExpression.Constant { Value: double d }:
                value = d;
                return true;
            case SemanticExpression.Constant constant when SemanticConstants.TryInt64(constant, out var n):
                value = n;
                return true;
            default:
                value = 0;
                return false;
        }
    }

    /// <summary>提案里一个读写位置在内存里的地址与宽度。不是内存位置时返回空（附原因）。</summary>
    public MemoryAccess? Access(SemanticExpression expression, out string? error)
    {
        error = null;
        switch (expression)
        {
            case SemanticExpression.Field { Key.Name: "Length", Receiver: { } array } length
                when ManagedArrayType.IsArray(array.Type):
                return new MemoryAccess(Value(array).Offset(ManagedArrayType.LengthOffsetFor(_pointerSize)), 4, Describe(length));

            case SemanticExpression.Field { IsStatic: true } field:
                error = "静态字段 " + field.Key.DeclaringType.Name + "." + field.Key.Name + " 的存储块要经类的 static_fields 取到；这一类改写还不能核对。";
                return null;

            case SemanticExpression.Field { Receiver: { } receiver } field:
            {
                var owner = receiver.Type switch
                {
                    TypeConstraint.ManagedReference { Type: { } r } => r,
                    TypeConstraint.ManagedValue { Type: var v } => v,
                    TypeConstraint.ManagedByRef { Type: { } b } => b,
                    _ => field.Key.DeclaringType
                };
                var layout = _catalog.InstanceFields(owner, _context)
                    .FirstOrDefault(item => item.Key.Name == field.Key.Name
                                            && TypeKey.SameDefinition(item.Key.DeclaringType, field.Key.DeclaringType))
                    ?? _catalog.InstanceFields(owner, _context).FirstOrDefault(item => item.Key.Name == field.Key.Name);
                if (layout is null)
                {
                    error = "量不到字段 " + owner.FullName + "::" + field.Key.Name + " 的位移。";
                    return null;
                }

                if (_catalog.IsValueType(owner, _context) == true)
                {
                    // 结构体字段：接收者本身得是一块内存（字段、数组元素、按地址传进来的结构体形参）。
                    if (Location(receiver, out error) is not { } container)
                    {
                        return null;
                    }

                    return new MemoryAccess(container.Address.Offset(layout.Offset), layout.Width, Describe(field));
                }

                return new MemoryAccess(Value(receiver).Offset(layout.Offset), layout.Width, Describe(field));
            }

            case SemanticExpression.ArrayElement element:
            {
                if (element.Second is not null)
                {
                    // T[,] 的元素地址要用各维的长度算，不是「数组 + 下标 × 步长」。
                    error = "多维数组的元素 " + Describe(element) + " 没有按一个下标算的地址。";
                    return null;
                }

                if (!ArrayAddressing.TryElementStride(element.Type, _lookup, _context, out var stride, _pointerSize) || stride <= 0)
                {
                    error = "量不出 " + Describe(element.Array) + " 的元素大小。";
                    return null;
                }

                var indexBytes = AddressForm.Of(element.Index, _definitions, _pointerSize).Times(stride);
                if (element.Array.Type is TypeConstraint.ManagedValue { Type: var fixedKey }
                    && fixedKey.Name.Contains("e__FixedBuffer", StringComparison.Ordinal))
                {
                    if (Location(element.Array, out error) is not { } fixedBuffer)
                    {
                        return null;
                    }

                    return new MemoryAccess(fixedBuffer.Address.Plus(indexBytes), stride, Describe(element));
                }

                var isHeaderlessBuffer = element.Array.Type is TypeConstraint.NativePointer
                    || ArrayAddressing.IsNativeArrayValue(element.Array.Type)
                    || (element.Array.Type is TypeConstraint.ManagedValue { Type: var spanLike }
                        && ArrayAddressing.IsSpanType(spanLike));
                var headerOffset = isHeaderlessBuffer ? 0 : ManagedArrayType.VectorOffsetFor(_pointerSize);
                var address = Value(element.Array)
                    .Plus(indexBytes)
                    .Offset(headerOffset);
                return new MemoryAccess(address, stride, Describe(element));
            }
        }

        return null;
    }

    /// <summary>值类型的「这块内存」：字段 / 数组元素按 <see cref="Access"/>；值类型形参按地址传进来，地址是原子。</summary>
    private MemoryAccess? Location(SemanticExpression expression, out string? error)
    {
        error = null;
        if (expression is SemanticExpression.Parameter or SemanticExpression.Local
            && expression.Type is TypeConstraint.ManagedValue { Type: var type })
        {
            var size = _catalog.InstanceSize(type, _context) ?? 0;
            return new MemoryAccess(AddressForm.Atom("&" + AddressForm.AtomKey(expression), expression), size, Describe(expression));
        }

        // 结构体的实例方法里 this 是指向结构体的指针（x0），ref / out 形参同理：地址就是这颗指针值。
        if (expression is SemanticExpression.Parameter or SemanticExpression.Local
            && expression.Type switch
            {
                TypeConstraint.ManagedByRef { Type: { } byRef } => byRef,
                TypeConstraint.ManagedReference { Type: { } reference } => reference,
                _ => (TypeKey?)null
            } is { } pointee
            && _catalog.IsValueType(pointee, _context) == true)
        {
            var size = _catalog.InstanceSize(pointee, _context) ?? 0;
            return new MemoryAccess(AddressForm.Of(expression, _definitions, _pointerSize), size, Describe(expression));
        }

        return Access(expression, out error);
    }

    /// <summary>指针值的线性形：引用类型之间的转换不改指针本身。</summary>
    private AddressForm Value(SemanticExpression expression) =>
        AddressForm.Of(StripReferenceCast(expression), _definitions, _pointerSize);

    private static SemanticExpression StripReferenceCast(SemanticExpression expression)
    {
        while (expression is SemanticExpression.Unary { Operator: "cast" or "as" } cast
               && cast.Type is TypeConstraint.ManagedReference)
        {
            expression = cast.Operand;
        }

        return expression;
    }

    /// <summary>
    /// 只剥掉严格保持位模式的转换（引用↔引用、同类别且不缩窄宽度的整数/枚举转换）；
    /// 绝不剥掉会修改位模式的浮点↔整数转换或会截断高字节的窄化转换（防静默语义破坏）。
    /// </summary>
    private SemanticExpression StripBitPreservingConversion(SemanticExpression expression, int requiredWidth)
    {
        while (expression is SemanticExpression.Unary { Operator: "cast" } cast)
        {
            var fromCat = Category(cast.Operand.Type);
            var toCat = Category(cast.Type);
            if (fromCat is not null && toCat is not null && fromCat != toCat)
            {
                break;
            }

            var fromWidth = WidthOf(cast.Operand.Type, _pointerSize);
            var toWidth = WidthOf(cast.Type, _pointerSize);
            if (fromWidth > 0 && toWidth > 0 && toWidth < fromWidth)
            {
                break;
            }

            if (requiredWidth > 0 && toWidth > 0 && toWidth < requiredWidth)
            {
                break;
            }

            expression = cast.Operand;
        }

        return expression;
    }

    private AddressForm? TryLoadAddress(SemanticExpression.RuntimeIntrinsic load) =>
        load.Arguments.Length switch
        {
            1 => AddressForm.Of(load.Arguments[0], _definitions, _pointerSize),
            2 => AddressForm.Of(load.Arguments[0], _definitions, _pointerSize).Plus(AddressForm.Of(load.Arguments[1], _definitions, _pointerSize)),
            _ => null
        };

    private int InstanceWidthOf(TypeConstraint type) => type switch
    {
        TypeConstraint.ManagedValue value => _catalog.InstanceSize(value.Type, _context) ?? 0,
        _ => WidthOf(type, _pointerSize)
    };

    public AddressForm Sum(ImmutableArray<SemanticExpression> parts, int skip)
    {
        var address = AddressForm.Zero;
        for (var index = skip; index < parts.Length; index++)
        {
            address = address.Plus(AddressForm.Of(parts[index], _definitions, _pointerSize));
        }

        return address;
    }

    private static string Mismatch(MemoryAccess residue, MemoryAccess given)
    {
        var text = "地址对不上：残留访问的是 " + residue.Address + "，" + given.Text + " 是 " + given.Address + "。";
        if (given.Address.TryDistance(residue.Address, out var distance))
        {
            text += "两者差 " + (distance < 0 ? "-" : "+") + "0x" + SafeNumerics.UnsignedAbs(distance).ToString("X") + " 字节。";
        }

        return text;
    }

    private static bool SameBitCategory(TypeConstraint from, TypeConstraint to)
    {
        var fromCat = Category(from);
        var toCat = Category(to);
        return fromCat is null || toCat is null || fromCat == toCat;
    }

    private static string? Category(TypeConstraint type) => type switch
    {
        TypeConstraint.Float => "浮点",
        TypeConstraint.ManagedReference or TypeConstraint.NativePointer => "引用",
        TypeConstraint.Integer or TypeConstraint.Enum => "整数",
        _ => null
    };

    public static int WidthOf(TypeConstraint type, int pointerSize = 8) => type switch
    {
        TypeConstraint.Integer { Width: 1 } => 1,
        TypeConstraint.Integer integer => Math.Max(1, integer.Width / 8),
        TypeConstraint.Float floating => Math.Max(1, floating.Width / 8),
        TypeConstraint.Enum enumeration => Math.Max(1, enumeration.Underlying.Width / 8),
        TypeConstraint.ManagedReference or TypeConstraint.NativePointer or TypeConstraint.ManagedByRef => pointerSize > 0 ? pointerSize : 8,
        _ => 0
    };

    private static string Hex(long value) => "0x" + value.ToString("X", CultureInfo.InvariantCulture);

    private string Describe(SemanticExpression expression) => _render(expression);
}
