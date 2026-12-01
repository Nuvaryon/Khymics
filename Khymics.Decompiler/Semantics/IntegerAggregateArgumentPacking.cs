using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 非 HFA、9–16 字节的值类型实参按 AAPCS64 放进两个通用寄存器。
/// 低寄存器是前 8 字节，高寄存器是剩下的字段。字段都是整数、枚举或引用时，
/// 收成 <c>new T(字段…)</c>。引用 / 指针字段在 8 字节对齐处正好占一个寄存器的整格，那个寄存器就是它
/// （<c>struct TextState { TMP_FontAsset font; Material material; }</c> 走 x2:x3）。
/// 有对不上的字段（浮点在通用寄存器里要重解释位型）就放弃，留给原来的整数。
/// 与 Unity / metadata 版本无关。
/// </summary>
public static class IntegerAggregateArgumentPacking
{
    /// <summary>
    /// 1–8 字节单寄存器值类型（如 <c>struct Bubble { int a; int b; }</c>、<c>Nullable&lt;int&gt;</c>、<c>Vector2Int</c>、<c>Color32</c>）：
    /// 按与双寄存器聚合相同的字段切分逻辑把单个 64 位打包值（如 <c>bg | (text &lt;&lt; 32)</c>）拆回 <c>new T(字段…)</c>。
    /// </summary>
    public static SemanticExpression? TryPackSingleRegister(
        TypeConstraint.ManagedValue declared,
        int size,
        SemanticExpression word,
        IInstanceFieldLookup fields,
        EvidenceSet evidence)
    {
        if (size is < 1 or > 8)
        {
            return null;
        }

        var owner = declared.Type;
        if (PrintedGenericTypeKeys.Normalize(owner) is { Namespace: "System", Arguments: [_] } nullable
            && PrintedGenericTypeKeys.StripArity(nullable.Name) == "Nullable")
        {
            var valueFields = fields.ValueTypeInstanceFields(owner);
            if (valueFields is [var f0, var f1])
            {
                var f0IsHas = IsNullableHasValueField(new InstanceFieldBinding(f0.Key, f0.Type));
                var f1IsHas = !f0IsHas && IsNullableHasValueField(new InstanceFieldBinding(f1.Key, f1.Type));
                if (f0IsHas || f1IsHas)
                {
                    var hasField = f0IsHas ? f0 : f1;
                    var valField = f0IsHas ? f1 : f0;
                    if (FieldBytes(valField.Type) is int valBytes
                        && Slice(word, hasField.Offset * 8, 1, hasField.Type, evidence) is { } present
                        && Slice(word, valField.Offset * 8, valBytes, valField.Type, evidence) is { } carried)
                    {
                        if (SemanticConstants.TryInt64(word, out var known))
                        {
                            var hasByte = (known >> (hasField.Offset * 8)) & 0xFF;
                            return hasByte == 0
                                ? new SemanticExpression.RuntimeIntrinsic("Default", [], declared, evidence)
                                : new SemanticExpression.NewObject(owner, [carried], declared, evidence);
                        }

                        return new SemanticExpression.RuntimeIntrinsic(
                            "cselect",
                            [
                                new SemanticExpression.Binary("!=", present, Constant(0, evidence), new TypeConstraint.Integer(1, Signedness.Unsigned, evidence), evidence),
                                new SemanticExpression.NewObject(owner, [carried], declared, evidence),
                                new SemanticExpression.RuntimeIntrinsic("Default", [], declared, evidence)
                            ],
                            declared,
                            evidence);
                    }
                }
            }
        }

        var arguments = ImmutableArray.CreateBuilder<SemanticExpression>();
        var memberKeys = ImmutableArray.CreateBuilder<FieldKey>();
        var sawPadding = false;
        var cursor = 0;
        while (cursor < size)
        {
            if (fields.FindInstanceField(owner, cursor) is not { } field)
            {
                sawPadding = true;
                cursor++;
                continue;
            }

            if (field.Type is TypeConstraint.ManagedReference or TypeConstraint.NativePointer)
            {
                if (cursor != 0 || size != RegisterLanes.LaneBytes)
                {
                    return null;
                }

                arguments.Add(word);
                memberKeys.Add(field.Key);
                cursor += RegisterLanes.LaneBytes;
                continue;
            }

            if (FieldBytes(field.Type) is not int width || cursor + width > size)
            {
                return null;
            }

            if (Slice(word, cursor * 8, width, field.Type, evidence) is not { } piece)
            {
                return null;
            }

            arguments.Add(piece);
            memberKeys.Add(field.Key);
            cursor += width;
        }

        if (arguments.Count == 0)
        {
            return null;
        }

        var useInitializer = sawPadding
            && !(fields is ITrivialConstructorLookup trivial
                && trivial.TrivialConstructorFields(owner, arguments.Count) is not null);
        return new SemanticExpression.NewObject(
            owner,
            arguments.ToImmutable(),
            declared,
            evidence)
        {
            Members = useInitializer ? memberKeys.ToImmutable() : default
        };
    }

    public static SemanticExpression? TryPack(
        TypeConstraint.ManagedValue declared,
        int size,
        SemanticExpression low,
        SemanticExpression high,
        IInstanceFieldLookup fields,
        EvidenceSet evidence)
    {
        if (size is <= 8 or > 16)
        {
            return null;
        }

        var owner = declared.Type;

        // Nullable<T>（16 字节的那种：long? / DateTime? / double?）：
        // Unity 2021.2+ (NET Core BCL) 是 { bool hasValue @0; T value @8 }，
        // Unity 2020–2021.1 (Mono BCL) 则是 { T value @0; bool has_value @8 }！必须按字段名/类型识别哪一格是 hasValue，绝不能硬编码 0/8。
        if (PrintedGenericTypeKeys.Normalize(owner) is { Namespace: "System", Arguments: [_] } nullable
            && PrintedGenericTypeKeys.StripArity(nullable.Name) == "Nullable"
            && fields.FindInstanceField(owner, 0) is { } field0
            && fields.FindInstanceField(owner, RegisterLanes.LaneBytes) is { } field8)
        {
            var hasAt0 = IsNullableHasValueField(field0);
            var hasAt8 = !hasAt0 && IsNullableHasValueField(field8);
            if (hasAt0 || hasAt8)
            {
                var hasField = hasAt0 ? field0 : field8;
                var valField = hasAt0 ? field8 : field0;
                var hasReg = hasAt0 ? low : high;
                var valReg = hasAt0 ? high : low;
                if (Slice(hasReg, 0, 1, hasField.Type, evidence) is { } present
                    && Slice(valReg, 0, RegisterLanes.LaneBytes, valField.Type, evidence) is { } carried)
                {
                    if (SemanticConstants.TryInt64(hasReg, out var known))
                    {
                        return (known & 0xFF) == 0
                            ? new SemanticExpression.RuntimeIntrinsic("Default", [], declared, evidence)
                            : new SemanticExpression.NewObject(owner, [carried], declared, evidence);
                    }

                    return new SemanticExpression.RuntimeIntrinsic(
                        "cselect",
                        [
                            new SemanticExpression.Binary("!=", present, Constant(0, evidence), new TypeConstraint.Integer(1, Signedness.Unsigned, evidence), evidence),
                            new SemanticExpression.NewObject(owner, [carried], declared, evidence),
                            new SemanticExpression.RuntimeIntrinsic("Default", [], declared, evidence)
                        ],
                        declared,
                        evidence);
                }
            }
        }

        var arguments = ImmutableArray.CreateBuilder<SemanticExpression>();
        var memberKeys = ImmutableArray.CreateBuilder<FieldKey>();
        var sawPadding = false;
        var cursor = 0;
        while (cursor < size)
        {
            if (fields.FindInstanceField(owner, cursor) is not { } field)
            {
                // 结构体内部对齐填充或尾部填充（如 `{ byte tag; int a; int b; }`、`{ string name; bool active; }`）：跳过填充字节。
                sawPadding = true;
                cursor++;
                continue;
            }

            if (field.Type is TypeConstraint.ManagedReference or TypeConstraint.NativePointer)
            {
                if (cursor % RegisterLanes.LaneBytes != 0 || cursor + RegisterLanes.LaneBytes > size)
                {
                    return null;
                }

                arguments.Add(cursor < RegisterLanes.LaneBytes ? low : high);
                memberKeys.Add(field.Key);
                cursor += RegisterLanes.LaneBytes;
                continue;
            }

            if (FieldBytes(field.Type) is not int width
                || cursor + width > size)
            {
                return null;
            }

            var lane = cursor < RegisterLanes.LaneBytes ? low : high;
            var bitOffset = (cursor % RegisterLanes.LaneBytes) * 8;
            if (Slice(lane, bitOffset, width, field.Type, evidence) is not { } piece)
            {
                return null;
            }

            arguments.Add(piece);
            memberKeys.Add(field.Key);
            cursor += width;
        }

        if (arguments.Count == 0)
        {
            return null;
        }

        var useInitializer = sawPadding
            && !(fields is ITrivialConstructorLookup trivial
                && trivial.TrivialConstructorFields(owner, arguments.Count) is not null);
        return new SemanticExpression.NewObject(
            owner,
            arguments.ToImmutable(),
            declared,
            evidence)
        {
            Members = useInitializer ? memberKeys.ToImmutable() : default
        };
    }

    private static bool IsNullableHasValueField(InstanceFieldBinding field) =>
        field.Type is TypeConstraint.Integer { Width: 1 }
        || field.Type is TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Boolean" } }
        || field.Key.Name.Contains("has", StringComparison.OrdinalIgnoreCase);

    private static SemanticExpression? Slice(
        SemanticExpression lane,
        int bitOffset,
        int byteCount,
        TypeConstraint fieldType,
        EvidenceSet evidence)
    {
        if (byteCount is not (1 or 2 or 4 or 8))
        {
            return null;
        }

        if (TryMaskedZero(lane, bitOffset, byteCount, fieldType, evidence) is { } zero)
        {
            return zero;
        }

        if (byteCount == 4 && TryOrHighShift(lane, out var low, out var high))
        {
            return Narrow(bitOffset == 0 ? low : high, fieldType, evidence);
        }

        // 寄存器里的值只标着 W 位，要的却是 W 位以外的那段：W 寄存器写零扩展时那段是 0，
        // 类型若是按别处的用途反推的（8 字节 ldr 读进来、又按 int 字段用），那段是另一个字段。两种说法对不上，不猜。
        // 非负立即数不在此列：它的位是确定的，类型宽度以外那段零扩展、符号扩展都是 0（mov w1, #99 → 99 与 0）。
        if (lane.Type is TypeConstraint.Integer { Width: > 0 and var known }
            && bitOffset + byteCount * 8 > known
            && !(SemanticConstants.TryInt64(lane, out var immediate) && immediate >= 0))
        {
            return null;
        }

        var shifted = bitOffset == 0
            ? lane
            : new SemanticExpression.Binary(
                ">>",
                lane,
                Constant(bitOffset, evidence),
                IntegerType(64, evidence),
                evidence);
        return Narrow(shifted, fieldType, evidence);
    }

    /// <summary>
    /// <c>a | (b &lt;&lt; 32)</c> 是两个 32 位字段拼进一个寄存器。
    /// </summary>
    private static bool TryOrHighShift(
        SemanticExpression expression,
        out SemanticExpression low,
        out SemanticExpression high)
    {
        low = high = null!;
        if (expression is not SemanticExpression.Binary { Operator: "|" } or)
        {
            return false;
        }

        if (ShiftedBy32(or.Right) is { } right)
        {
            low = or.Left;
            high = right;
            return true;
        }

        if (ShiftedBy32(or.Left) is { } left)
        {
            low = or.Right;
            high = left;
            return true;
        }

        return false;
    }

    private static SemanticExpression? ShiftedBy32(SemanticExpression expression)
    {
        if (expression is SemanticExpression.Binary { Operator: "<<" or "<<u", Right: var amount } shift
            && SemanticConstants.TryInt64(amount, out var bits)
            && bits == 32)
        {
            return shift.Left;
        }

        return null;
    }

    /// <summary>
    /// <c>reg &amp; mask</c> 在这一段位上是 0，字段就是 0。
    /// Vector3Int 的 z 常被清成这样。
    /// </summary>
    private static SemanticExpression? TryMaskedZero(
        SemanticExpression lane,
        int bitOffset,
        int byteCount,
        TypeConstraint fieldType,
        EvidenceSet evidence)
    {
        if (lane is not SemanticExpression.Binary { Operator: "&" } masked)
        {
            return null;
        }

        ulong? mask = TryConstantBits(masked.Right) ?? TryConstantBits(masked.Left);
        if (mask is not { } bits)
        {
            return null;
        }

        var sliceMask = byteCount >= 8 ? ulong.MaxValue : (1UL << (byteCount * 8)) - 1;
        if (((bits >> bitOffset) & sliceMask) != 0)
        {
            return null;
        }

        return Constant(0, fieldType, evidence);
    }

    private static ulong? TryConstantBits(SemanticExpression expression)
    {
        if (expression is not SemanticExpression.Constant constant)
        {
            return null;
        }

        return constant.Value switch
        {
            byte value => value,
            sbyte value => unchecked((byte)value),
            short value => unchecked((ushort)value),
            ushort value => value,
            int value => unchecked((uint)value),
            uint value => value,
            long value => unchecked((ulong)value),
            ulong value => value,
            _ => null
        };
    }

    private static SemanticExpression Narrow(
        SemanticExpression value,
        TypeConstraint fieldType,
        EvidenceSet evidence)
    {
        if (fieldType is TypeConstraint.Float { Width: (32 or 64) and var fBits })
        {
            if (value.Type is TypeConstraint.Float { Width: var existingFloat } && existingFloat == fBits)
            {
                return value;
            }

            if (TryConstantBits(value) is { } constBits)
            {
                if (fBits == 32)
                {
                    var f = BitConverter.Int32BitsToSingle(unchecked((int)(uint)constBits));
                    if (!float.IsNaN(f))
                    {
                        return new SemanticExpression.Constant(f, fieldType, evidence);
                    }
                }
                else
                {
                    var d = BitConverter.Int64BitsToDouble(unchecked((long)constBits));
                    if (!double.IsNaN(d))
                    {
                        return new SemanticExpression.Constant(d, fieldType, evidence);
                    }
                }
            }

            var bitConverter = new TypeKey("mscorlib.dll", "System", "BitConverter");
            var methodName = fBits == 64 ? "Int64BitsToDouble" : "Int32BitsToSingle";
            var intParam = new TypeConstraint.Integer(fBits, Signedness.Signed, evidence);
            var intVal = value.Type is TypeConstraint.Integer { Width: var vw } && vw == fBits
                ? value
                : new SemanticExpression.Unary("truncate", value, intParam, evidence);
            return new SemanticExpression.Call(
                new MethodKey(bitConverter, methodName),
                methodName,
                null,
                [intVal],
                CallDispatch.Direct,
                fieldType,
                evidence,
                [intParam]);
        }

        if (value.Type is TypeConstraint.Integer integer
            && FieldBytes(fieldType) is int width
            && integer.Width == width * 8)
        {
            return value;
        }

        return new SemanticExpression.Unary("truncate", value, fieldType, evidence);
    }

    private static int? FieldBytes(TypeConstraint type) => type switch
    {
        TypeConstraint.Integer { Width: 1 } => 1,
        TypeConstraint.Integer { Width: > 0 and <= 64 } integer when integer.Width % 8 == 0 =>
            integer.Width / 8,
        TypeConstraint.Float { Width: 32 or 64 } f => f.Width / 8,
        TypeConstraint.Enum { Underlying: { } underlying } => FieldBytes(underlying),
        _ => null
    };

    private static TypeConstraint IntegerType(int width, EvidenceSet evidence) =>
        new TypeConstraint.Integer(width, Signedness.Signed, evidence);

    private static SemanticExpression Constant(long value, EvidenceSet evidence) =>
        Constant(value, IntegerType(32, evidence), evidence);

    private static SemanticExpression Constant(long value, TypeConstraint type, EvidenceSet evidence) =>
        new SemanticExpression.Constant(value, type, evidence);
}
