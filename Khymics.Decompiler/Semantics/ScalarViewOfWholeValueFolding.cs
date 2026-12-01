using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 寄存器里的整颗值当标量运算的操作数：HFA 按约定用首个 lane 的寄存器代表整颗值，小结构体在通用寄存器里也是一颗；可标量指令（<c>fmul s0, s0, s1</c>、<c>cmp w8, w9</c>）读的只是低位那个成员。
/// 留着整颗写出来就是 <c>safeArea / w</c>（Rect 没有这种运算，类型也不对）、<c>curLanguage != pair</c>。
/// <list type="bullet">
/// <item>结果是浮点的 <c>+f -f *f /f</c>、浮点比较：操作数是结构体、另一边是浮点或同一种结构体时，读首个叶子字段。</item>
/// <item>结果上再取字段（<c>(v *f s).y</c>，按分量算的那条 lane）：写成分量上的运算。</item>
/// <item>整数比较：操作数是结构体、另一边是整数 / 枚举时，读首个叶子字段（同样是整数 / 枚举才算）。</item>
/// <item>float 自己的方法（<c>Single.GetHashCode</c>）的接收者是结构体：读首个叶子字段。</item>
/// <item>bool 和含最低位的掩码按位与（<c>ldrb w8; and w8, w8, #0xff</c>）：还是这个 bool。</item>
/// </list>
/// 判据只看运算的类型与 metadata 的字段布局。
/// </summary>
public static class ScalarViewOfWholeValueFolding
{
    public static SemanticMethod Apply(SemanticMethod method, IInstanceFieldLookup? lookup)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (lookup is null)
        {
            return method;
        }

        var context = method.Method.DeclaringType;
        var definitions = SemanticDefinitions.Collect(method);
        return SemanticExpressionMap.Map(method, expression => expression switch
        {
            SemanticExpression.Binary { Operator: "+f" or "-f" or "*f" or "/f", Type: TypeConstraint.Float } scalar => OnFloat(scalar, lookup, context),
            // 标量取整（`frintm s0, s0`）及标量浮点转整数（`fcvtms w10, s10`）的操作数上的运算：
            // 运算结果类型跟着首 lane 寄存器定成了整颗值（`Floor(v /f 360)`、`FloorToInt(localScale /f m_Diameter)`，
            // 含经单定义局部传入的 `v10 = localScale /f m_Diameter; arm64.fcvtms(v10)`），实际硬件指令只消费第 0 条标量浮点 lane。
            SemanticExpression.RuntimeIntrinsic { Name: var rounding, Arguments: [var arg] } rounded
                when IsScalarFloatRoundingOrConvert(rounding)
                     && RewriteScalarFloatOperand(arg, definitions, lookup, context) is { } scalarOperand =>
                rounded with { Arguments = [scalarOperand] },
            SemanticExpression.Binary { Operator: "<" or "<=" or ">" or ">=" or "==" or "!=" or "compare.f" } compared => OnCompare(compared, lookup, context),
            SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.Binary { Operator: "+f" or "-f" or "*f" or "/f" } lanes } field => OnLane(field, lanes),
            SemanticExpression.Call { Method.DeclaringType: { Namespace: "System" } primitive, Receiver: { Type: TypeConstraint.ManagedValue { Type: var owner } } whole } onValue
                when IsFloatPrimitive(primitive) && !TypeKey.SameDefinition(owner, primitive) && FirstLeaf(whole, lookup, context) is var leaf && !ReferenceEquals(leaf, whole) =>
                onValue with { Receiver = leaf },
            SemanticExpression.Binary { Operator: "&", Left: { } flag, Right: SemanticExpression.Constant mask }
                when IsBoolean(flag.Type) && SemanticConstants.TryInt64(mask, out var bits) && (bits & 1) != 0 && bits != 1 => flag,
            _ => expression
        });
    }

    private static bool IsScalarFloatRoundingOrConvert(string name) =>
        name.StartsWith("arm64.frint", StringComparison.Ordinal)
        || name is "arm64.fcvtms" or "arm64.fcvtps" or "arm64.fcvtns" or "arm64.fcvtzs" or "arm64.fcvtas"
            or "arm64.fcvtmu" or "arm64.fcvtpu" or "arm64.fcvtnu" or "arm64.fcvtzu" or "arm64.fcvtau";

    private static SemanticExpression? RewriteScalarFloatOperand(
        SemanticExpression arg,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup lookup,
        TypeKey context)
    {
        var resolved = arg is SemanticExpression.Local { Id: var id } && definitions.TryGetValue(id, out var def)
            ? def
            : arg;
        if (resolved is SemanticExpression.Binary { Operator: "+f" or "-f" or "*f" or "/f", Type: TypeConstraint.ManagedValue } operand
            && OnFloat(operand, lookup, context) is SemanticExpression.Binary { Left: var left, Right: var right } lane
            && !ReferenceEquals(lane, operand)
            && (left.Type is TypeConstraint.Float || right.Type is TypeConstraint.Float))
        {
            var resultType = left.Type is TypeConstraint.Float ? left.Type : right.Type;
            return lane with { Type = resultType };
        }

        if (arg.Type is TypeConstraint.ManagedValue
            && FirstLeaf(arg, lookup, context) is var leaf
            && !ReferenceEquals(leaf, arg))
        {
            return leaf;
        }

        return null;
    }

    private static SemanticExpression OnFloat(SemanticExpression.Binary scalar, IInstanceFieldLookup lookup, TypeKey context)
    {
        var left = FirstLeaf(scalar.Left, lookup, context);
        var right = FirstLeaf(scalar.Right, lookup, context);
        return ReferenceEquals(left, scalar.Left) && ReferenceEquals(right, scalar.Right) ? scalar : scalar with { Left = left, Right = right };
    }

    private static SemanticExpression OnCompare(SemanticExpression.Binary compared, IInstanceFieldLookup lookup, TypeKey context)
    {
        // 两边都是整颗 HFA 的大小比较（`fcmp s0, s3` 比的是首个 lane：Vector3.Min 的 x 路）也一样，这些类型根本没有大小比较运算符。== / != 是整颗值的运算符，不在此列。
        if (compared.Left.Type is TypeConstraint.Float
            || compared.Right.Type is TypeConstraint.Float
            || compared.Operator is not ("==" or "!=") && compared.Left.Type is TypeConstraint.ManagedValue && TypeConstraintShape.Same(compared.Left.Type, compared.Right.Type))
        {
            var left = FirstLeaf(compared.Left, lookup, context);
            var right = FirstLeaf(compared.Right, lookup, context);
            return ReferenceEquals(left, compared.Left) && ReferenceEquals(right, compared.Right) ? compared : compared with { Left = left, Right = right };
        }

        if (compared.Left is not SemanticExpression.Constant && FirstLeafOf(compared.Right, compared.Left.Type, lookup, context) is { } rightLeaf)
        {
            return compared with { Right = rightLeaf };
        }

        return compared.Right is not SemanticExpression.Constant && FirstLeafOf(compared.Left, compared.Right.Type, lookup, context) is { } leftLeaf
            ? compared with { Left = leftLeaf }
            : compared;
    }

    /// <summary>结构体值沿首个字段往下，第一个和另一侧同型的成员（另一侧是枚举：<c>pair.key</c>）或整数叶子；另一侧不是整数视图、这一侧不是结构体时为 null。</summary>
    private static SemanticExpression? FirstLeafOf(SemanticExpression value, TypeConstraint other, IInstanceFieldLookup lookup, TypeKey context)
    {
        if (value is SemanticExpression.Constant
            || value.Type is not TypeConstraint.ManagedValue { Type: var owner } whole
            || IndirectResultAbi.IsPrimitive(whole)
            || lookup.IsValueType(owner) != true
            || other is not (TypeConstraint.Integer or TypeConstraint.Enum or TypeConstraint.ManagedValue)
            || TypeConstraintShape.Same(whole, other))
        {
            return null;
        }

        var current = value;
        for (var depth = 0; depth < 4; depth++)
        {
            if (current.Type is not TypeConstraint.ManagedValue { Type: var type }
                || lookup.ValueTypeInstanceFields(type, context) is not { Length: > 0 } fields)
            {
                break;
            }

            // 若另一侧整数宽度已覆盖整个多字段结构体（如 64 位 long 与两个 32 位 int 组成的结构体比较），
            // 绝不能投影成首字段（会静默丢弃高 32 位字段的比较语义！）。
            if (other is TypeConstraint.Integer { Width: var otherWidth }
                && fields.Length > 1
                && lookup.UnboxedInstanceSize(type, context) is { } structBytes
                && structBytes > 0
                && otherWidth >= structBytes * 8)
            {
                return null;
            }

            var first = fields.OrderBy(item => item.Offset).First();
            current = new SemanticExpression.Field(first.Key, current, false, first.Type, value.Evidence);
            if (TypeConstraintShape.Same(current.Type, other))
            {
                return current;
            }
        }

        return current.Type is TypeConstraint.Integer or TypeConstraint.Enum && other is TypeConstraint.Integer or TypeConstraint.Enum ? current : null;
    }

    private static SemanticExpression OnLane(SemanticExpression.Field field, SemanticExpression.Binary lanes)
    {
        var left = lanes.Left.Type is TypeConstraint.ManagedValue { Type: var lt } && TypeKey.SameDefinition(lt, field.Key.DeclaringType)
            ? field with { Receiver = lanes.Left }
            : lanes.Left;
        var right = lanes.Right.Type is TypeConstraint.ManagedValue { Type: var rt } && TypeKey.SameDefinition(rt, field.Key.DeclaringType)
            ? field with { Receiver = lanes.Right }
            : lanes.Right;
        return lanes with { Left = left, Right = right, Type = field.Type };
    }

    /// <summary>结构体值沿首个字段一路往下的浮点叶子；不是结构体、叶子不是浮点时原样返回。</summary>
    private static SemanticExpression FirstLeaf(SemanticExpression value, IInstanceFieldLookup lookup, TypeKey context)
    {
        if (value is SemanticExpression.Constant
            || value.Type is not TypeConstraint.ManagedValue { Type: var owner }
            || IndirectResultAbi.IsPrimitive((TypeConstraint.ManagedValue)value.Type)
            || lookup.IsValueType(owner) != true)
        {
            return value;
        }

        var current = value;
        for (var depth = 0; depth < 4; depth++)
        {
            if (current.Type is not TypeConstraint.ManagedValue { Type: var type }
                || lookup.ValueTypeInstanceFields(type, context) is not { Length: > 0 } fields)
            {
                break;
            }

            var first = fields.OrderBy(item => item.Offset).First();
            current = new SemanticExpression.Field(first.Key, current, false, first.Type, value.Evidence);
        }

        return current.Type is TypeConstraint.Float ? current : value;
    }

    /// <summary>接收者是 float 的方法（<c>Single.GetHashCode(&amp;v.x)</c>）交过来的是首个成员的地址：`Vector3.GetHashCode` 内联之后就是逐分量这样调。</summary>
    private static bool IsFloatPrimitive(TypeKey type) => type.Name is "Single" or "Double";

    private static bool IsBoolean(TypeConstraint type) =>
        type is TypeConstraint.Integer { Width: 1 }
        || type is TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Boolean" } };
}
