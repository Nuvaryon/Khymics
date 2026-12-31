using System.Collections.Generic;
using System.Collections.Immutable;
using System.Linq;
using Khymics.Decompiler.Disassembly;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public static partial class HfaValuePacking
{

    private static SemanticExpression NarrowConstant(
        SemanticExpression.Constant constant,
        TypeConstraint? expected)
    {
        if (expected is not TypeConstraint.Float { Width: <= 32 })
        {
            return constant;
        }

        if (constant.Type is TypeConstraint.Float { Width: <= 32 } && constant.Value is float)
        {
            return constant;
        }

        if (constant.Value is 0 or 0L or 0UL or 0U or 0f or 0d)
        {
            return Float32(constant, 0f);
        }

        return NarrowExactFloatConstant(constant);
    }

    private static SemanticExpression NarrowExactFloatConstant(SemanticExpression expression)
    {
        if (expression is SemanticExpression.Constant { Value: float })
        {
            return expression;
        }

        if (expression is SemanticExpression.Constant { Value: double value } asDouble
            && CanNarrowToFloat(value))
        {
            return Float32(asDouble, (float)value);
        }

        if (expression is not SemanticExpression.Constant constant
            || constant.Type is TypeConstraint.Float { Width: > 64 }
            || !SemanticConstants.TryInt64(constant.Value, out var bits))
        {
            return expression;
        }

        // GPR 里搬的常常是 float32 位型（0.75f → 0x3F400000），或 double 位型
        // （0.75 → 0x3FE8…）。先按 IEEE 解，解不出再把小整数当成 5f 这种字面量。
        if (bits is >= int.MinValue and <= uint.MaxValue
            && ConstantPoolFolding.TryNiceFloat(unchecked((uint)bits)) is { } fromBits)
        {
            return Float32(constant, fromBits);
        }

        var decoded = BitConverter.Int64BitsToDouble(bits);
        if (double.IsFinite(decoded)
            && CanNarrowToFloat(decoded)
            && ConstantPoolFolding.TryNiceFloat(
                BitConverter.SingleToUInt32Bits((float)decoded)) is { } fromDoubleBits)
        {
            return Float32(constant, fromDoubleBits);
        }

        // long.MinValue 的绝对值在 long 里放不下，Math.Abs 会抛。
        // JSON 的 AsLong、数字格式化里这个哨兵很常见，不能因此整方法失败。
        if (bits is >= -(1L << 24) and <= 1L << 24 and not 0)
        {
            return Float32(constant, (float)bits);
        }

        return expression;
    }

    private static bool CanNarrowToFloat(double value) =>
        double.IsFinite(value) && (float)value == value;

    private static SemanticExpression.Constant Float32(
        SemanticExpression.Constant original,
        float value) =>
        original with
        {
            Value = value,
            Type = new TypeConstraint.Float(32, original.Evidence)
        };

    /// <summary>
    /// 构造调用的声明签名第一个形参就是这个类型本身（拷贝构造 <c>T(T source)</c>）：实参是一颗 T 是源码如此，不是拼包残渣。
    /// 收成那颗实参就把一次真实的构造调用删了（g3 SplineParser.CreateClosingPoint 的 <c>new SplinePoint(points[0])</c> 成了 <c>points[0]</c>）。
    /// </summary>
    private static bool DeclaresOwnTypeFirst(SemanticExpression.NewObject created) =>
        created.Members.IsDefault
        && !created.ParameterTypes.IsDefaultOrEmpty
        && TypeKeyOf(created.ParameterTypes[0]) is { } declared
        && TypeKey.SameDefinition(declared, created.ObjectType);

    private static SemanticExpression SimplifyConstructed(
        SemanticExpression.NewObject created,
        IAbiLayoutClassifier? abi,
        IReadOnlyDictionary<int, SemanticExpression>? definitions = null,
        IValueTypePartLookup? parts = null,
        ConstructedState? state = null)
    {
        if (created.Arguments.IsDefaultOrEmpty)
        {
            return created;
        }

        var first = created.Arguments[0];
        if (DeclaresOwnTypeFirst(created))
        {
            return created;
        }

        if (created.Type is TypeConstraint.ManagedValue
            && abi is not null
            && HomogeneousCount(created.Type, abi) > 1
            && TypeKeyOf(first.Type) is { } actual
            && TypeKey.SameDefinition(actual, created.ObjectType))
        {
            // new T(alreadyT, 0, leftover) 才是 ABI 残渣。后面若是同源改过的
            // lane（center.z - extents.z），写 s0 清掉的就是这些寄存器，不能丢。
            if (!HasReplacedPackedLane(created, first, abi, definitions, parts, state?.LocalValues))
            {
                return first;
            }

            var element = ElementType(created.Type, abi, created.Evidence);
            var peeled = created.Arguments.ToArray();
            peeled[0] = CompoundPart(first, 0, element, created.Evidence);
            created = created with { Arguments = [.. peeled] };
        }

        if (abi is not null
            && IsPackedValue(first, created.Type, abi)
            && created.Arguments.Skip(1).All(IsPlaceholderComponent))
        {
            return first;
        }

        if (TryWidenFromSmallerAggregate(created, abi, definitions, parts) is { } widened)
        {
            return widened;
        }

        if (TryPackedFromScalarRegister(created, definitions) is { } packed)
        {
            return packed;
        }

        if (TryRecoverAggregateFromLeadingLane(created, abi, definitions) is { } recovered)
        {
            return recovered;
        }

        created = TryCompleteComponentwiseOperator(created, definitions) ?? created;
        if (TryComponentwiseOperator(created, definitions) is { } arithmetic && DeclaresEveryOperator(arithmetic, state?.Operators))
        {
            return arithmetic;
        }

        if (TryComponentwiseScalarOperator(created, definitions) is { } scaled && DeclaresEveryOperator(scaled, state?.Operators))
        {
            return scaled;
        }

        if (TryComponentwiseNestedOperator(created, definitions) is { } nested && DeclaresEveryOperator(nested, state?.Operators))
        {
            return nested;
        }

        return created;
    }

    /// <summary>
    /// <c>new Vector2(a.x - b.x, a.y - b.y)</c> 就是 <c>a - b</c>。少一个分量
    /// （常见是 Vector3 的 z 没减到）就不要折，否则会把平面差当成整向量差。
    /// AAPCS64 的 Vector3 减法是 NEON xy 打包再加标量 z；z 那路 HFA 丢了时，
    /// 另外两路已经是同一对向量的分量运算，先补上同号运算再走向量算符。
    /// </summary>
    private static SemanticExpression.NewObject? TryCompleteComponentwiseOperator(
        SemanticExpression.NewObject created,
        IReadOnlyDictionary<int, SemanticExpression>? definitions)
    {
        if (created.Arguments.Length is not (3 or 4))
        {
            return null;
        }

        string? op = null;
        SemanticExpression? left = null;
        SemanticExpression? right = null;
        var missing = -1;
        SemanticExpression? leftover = null;
        for (var index = 0; index < created.Arguments.Length; index++)
        {
            var argument = LaneArgument(created.Arguments[index], definitions);
            if (argument is SemanticExpression.Binary binary
                && IsAddOrSub(binary.Operator, out var normalized)
                && TryLaneAggregate(binary.Left, index, definitions, out var laneLeft)
                && TryLaneAggregate(binary.Right, index, definitions, out var laneRight))
            {
                if (op is null)
                {
                    op = normalized;
                    left = laneLeft;
                    right = laneRight;
                }
                else if (op != normalized
                    || !SameAggregate(left!, laneLeft, definitions)
                    || !SameAggregate(right!, laneRight, definitions))
                {
                    return null;
                }

                continue;
            }

            if (missing >= 0
                || !TryLaneAggregate(argument, index, definitions, out var plain))
            {
                return null;
            }

            missing = index;
            leftover = plain;
        }

        if (missing < 0
            || op is null
            || left is null
            || right is null
            || leftover is null
            || LaneArgument(created.Arguments[missing], definitions)
                is not SemanticExpression.Field { Receiver: not null } missingField)
        {
            return null;
        }

        SemanticExpression other;
        if (SameAggregate(leftover, left, definitions))
        {
            other = right;
        }
        else if (SameAggregate(leftover, right, definitions))
        {
            other = left;
        }
        else
        {
            return null;
        }

        var otherLane = missingField with { Receiver = other };
        var leftLane = SameAggregate(leftover, left, definitions) ? missingField : otherLane;
        var rightLane = SameAggregate(leftover, right, definitions) ? missingField : otherLane;
        var arguments = created.Arguments.ToBuilder();
        arguments[missing] = new SemanticExpression.Binary(
            op,
            leftLane,
            rightLane,
            created.Arguments[missing].Type is TypeConstraint.Float floatType
                ? floatType
                : new TypeConstraint.Float(32, created.Evidence),
            created.Evidence);
        return created with { Arguments = arguments.ToImmutable() };
    }

    private static SemanticExpression? TryComponentwiseOperator(
        SemanticExpression.NewObject created,
        IReadOnlyDictionary<int, SemanticExpression>? definitions)
    {
        if (created.Type is not TypeConstraint.ManagedValue
            || created.Arguments.Length is not (2 or 3 or 4))
        {
            return null;
        }

        string? op = null;
        SemanticExpression? left = null;
        SemanticExpression? right = null;
        for (var index = 0; index < created.Arguments.Length; index++)
        {
            var argument = LaneArgument(created.Arguments[index], definitions);
            if (argument is not SemanticExpression.Binary binary
                || !IsAddOrSub(binary.Operator, out var normalized))
            {
                return null;
            }

            if (op is null)
            {
                op = normalized;
            }
            else if (op != normalized)
            {
                return null;
            }

            if (!TryLaneAggregate(binary.Left, index, definitions, out var laneLeft)
                || !TryLaneAggregate(binary.Right, index, definitions, out var laneRight))
            {
                return null;
            }

            if (left is null)
            {
                left = laneLeft;
                right = laneRight;
                continue;
            }

            if (!SameAggregate(left, laneLeft, definitions)
                || !SameAggregate(right!, laneRight, definitions))
            {
                return null;
            }
        }

        // 两侧都得是结果那颗值类型。分量来自另一种值类型（8 字节只读了 position 的 xy，却定成整颗 Vector3）时，
        // `vector2 + position` 在 C# 里两个 operator+ 都适用、编译不过，语义上也只用了前几条 lane：留着逐分量构造。
        if (!OfValueType(left!, created.Type) || !OfValueType(right!, created.Type))
        {
            return null;
        }

        return new SemanticExpression.Binary(
            op!,
            left!,
            right!,
            created.Type,
            created.Evidence);
    }

    /// <summary>操作数是结果那颗值类型（或尚未定型的浮点/未知向量寄存器）；引用类型/指针绝不可当作值类型操作数。</summary>
    private static bool OfValueType(SemanticExpression operand, TypeConstraint result) =>
        operand.Type switch
        {
            TypeConstraint.ManagedReference or TypeConstraint.NativePointer => false,
            TypeConstraint.ManagedValue { Type: { } actual } =>
                result is TypeConstraint.ManagedValue { Type: { } expected } && TypeKey.SameDefinition(actual, expected),
            _ => true
        };

    /// <summary>
    /// <c>new Vector2(v.x, nextField)</c>：第二路不是 float 分量，而是邻接字段
    /// （整颗 Vector2、引用、Material）。AAPCS64 把 2×float 打进 d 寄存器后，
    /// lane 1 用了 8 字节步长就会落到下一个字段。源码是整颗 <c>v</c>。
    /// 真的 <c>new Vector2(v.x, 0)</c> / <c>new Vector2(a.x, b.y)</c> 不要收。
    /// </summary>
    private static SemanticExpression? TryRecoverAggregateFromLeadingLane(
        SemanticExpression.NewObject created,
        IAbiLayoutClassifier? abi,
        IReadOnlyDictionary<int, SemanticExpression>? definitions)
    {
        if (created.Type is not TypeConstraint.ManagedValue
            || created.Arguments.Length < 2
            || HomogeneousCount(created.Type, abi) != created.Arguments.Length)
        {
            return null;
        }

        var first = LaneArgument(created.Arguments[0], definitions);
        if (!TryLaneAggregate(first, 0, definitions, out var aggregate)
            || !IsPackedValue(aggregate, created.Type, abi))
        {
            return null;
        }

        var junk = false;
        for (var index = 1; index < created.Arguments.Length; index++)
        {
            var argument = LaneArgument(created.Arguments[index], definitions);
            if (TryLaneAggregate(argument, index, definitions, out var lane)
                && SameAggregate(lane, aggregate, definitions))
            {
                continue;
            }

            if (IsPlaceholderComponent(argument) || IsFloatLaneExpression(argument))
            {
                return null;
            }

            junk = true;
        }

        return junk ? aggregate : null;
    }

    /// <summary>
    /// clang 把 caller-saved 的 4-lane HFA 按 <c>str q, [sp, #N]</c> 溅出去，
    /// 再拼 <c>new T(残 lane, load.compound(sp, N), 残 lane…)</c>。源码是那颗
    /// 被溅的值，不是这次构造。只认帧上的 compound，不把已命名的另一颗 HFA
    /// 当成源。
    /// </summary>
    private static SemanticExpression? TryRecoverSpilledHomogeneous(
        SemanticExpression.NewObject created,
        IAbiLayoutClassifier? abi,
        IReadOnlyDictionary<int, SemanticExpression>? definitions)
    {
        if (HomogeneousCount(created.Type, abi) <= 1
            || created.Arguments.IsDefaultOrEmpty)
        {
            return null;
        }

        SemanticExpression? found = null;
        foreach (var argument in created.Arguments)
        {
            if (AsFrameHomogeneousSpill(argument, created.Type, definitions) is not { } spill)
            {
                continue;
            }

            if (found is not null)
            {
                return null;
            }

            found = spill;
        }

        return found;
    }

    private static SemanticExpression? AsFrameHomogeneousSpill(
        SemanticExpression expression,
        TypeConstraint homogeneous,
        IReadOnlyDictionary<int, SemanticExpression>? definitions)
    {
        if (!IsFrameCompoundLoad(expression, definitions))
        {
            return null;
        }

        return expression switch
        {
            SemanticExpression.Local local => local with { Type = homogeneous },
            SemanticExpression.RuntimeIntrinsic load => load with { Type = homogeneous },
            _ => expression with { Type = homogeneous }
        };
    }

    private static bool IsFrameCompoundLoad(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression>? definitions,
        TargetAbiDescriptor? targetAbi = null)
    {
        var current = definitions is null
            ? expression
            : SemanticDefinitions.Deref(expression, definitions);
        if (current is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.compound",
                Arguments.Length: >= 1
            } load)
        {
            return false;
        }

        var basis = definitions is null
            ? load.Arguments[0]
            : SemanticDefinitions.Deref(load.Arguments[0], definitions);
        if (basis.Type is TypeConstraint.ManagedValue or TypeConstraint.ManagedReference)
        {
            return false;
        }

        var abiDescriptor = targetAbi ?? TargetAbiDescriptor.For(null);
        return FramePointerAddressFolding.IsLostStackAllocation(basis)
            || FramePointerAddressFolding.IsFrameAddress(basis)
            || basis is SemanticExpression.Local { PreferredName: var regName }
                && (abiDescriptor.IsStackPointerRegister(regName)
                    || string.Equals(regName, abiDescriptor.FramePointerRegister, StringComparison.OrdinalIgnoreCase)
                    || (abiDescriptor.Architecture == TargetArchitecture.Arm64 && regName is "fp" or "x29"));
    }

    /// <summary>
    /// <c>new Vector2(a.x / s, a.y / s)</c> 就是 <c>a / s</c>。第二路除数若是
    /// 引用字段，那是标量被 dup 进 NEON 之后误绑的邻接字段，仍用第一路的标量。
    /// </summary>
    private static SemanticExpression? TryComponentwiseScalarOperator(
        SemanticExpression.NewObject created,
        IReadOnlyDictionary<int, SemanticExpression>? definitions)
    {
        if (created.Type is not TypeConstraint.ManagedValue
            || created.Arguments.Length is not (2 or 3 or 4))
        {
            return null;
        }

        string? op = null;
        SemanticExpression? aggregate = null;
        SemanticExpression? scalar = null;
        SemanticExpression? scalarSource = null;
        for (var index = 0; index < created.Arguments.Length; index++)
        {
            var argument = LaneArgument(created.Arguments[index], definitions);
            if (argument is not SemanticExpression.Binary binary
                || !IsMulOrDiv(binary.Operator, out var normalized))
            {
                return null;
            }

            if (op is null)
            {
                op = normalized;
            }
            else if (op != normalized)
            {
                return null;
            }

            SemanticExpression? lane;
            SemanticExpression other;
            if (TryVectorOperand(binary.Left, index, definitions, created.Type, out lane))
            {
                other = binary.Right;
            }
            else if (normalized == "*f"
                && TryVectorOperand(binary.Right, index, definitions, created.Type, out lane))
            {
                other = binary.Left;
            }
            else
            {
                return null;
            }

            if (aggregate is null)
            {
                aggregate = lane;
            }
            else if (!SameAggregate(aggregate, lane, definitions))
            {
                return null;
            }

            var factor = LaneArgument(other, definitions);
            if (IsFloatLaneExpression(factor))
            {
                if (scalar is null)
                {
                    scalar = factor;
                    scalarSource = other;
                    continue;
                }

                if (!SameAggregate(scalar, factor, definitions) && !scalar.Equals(factor))
                {
                    return null;
                }

                continue;
            }

            if (IsPlaceholderComponent(factor))
            {
                return null;
            }
        }

        // 聚合也得是结果那颗值类型（同 TryComponentwiseOperator）：只读了 NextPos 的 xy（`ldr d8` 后 `fsub v8.2s`）、却定成整颗 Vector3 的差，
        // 收成 `(NextPos - pos) / d` 就是 Vector3；之后按它把局部定成 Vector3，就多出一条从没算过的 z（bdg TranslateMoveAction.OnUpdate 的
        // 方向向量 z 写成了 `(NextPos.x - pos.x) / distance`，机器码是 `fdiv s10, s0, s3`、s0 = 0）。
        if (aggregate is not null && !OfValueType(aggregate, created.Type))
        {
            return null;
        }

        // 比较各 lane 时看穿局部；写回时公共因子若是调用（`s = Random.Range(…)`），写回 s，不能再抄一次调用。
        return aggregate is null || scalar is null
            ? null
            : new SemanticExpression.Binary(
                op!,
                aggregate,
                definitions is not null && scalarSource is not null
                    ? SemanticForwarding.Forwardable(scalarSource, scalar, definitions)
                    : scalar,
                created.Type,
                created.Evidence);
    }

    /// <summary>
    /// 剥成首 lane 的算术抬回整颗聚合：<c>(a.x-b.x)/s*k</c> 就是 <c>(a-b)/s*k</c>。
    /// 两边都是同一聚合的分量（<c>dx*dx</c>）不要抬——那是标量平方，不是 splat 缩放。
    /// </summary>
    private static SemanticExpression? TryLiftFirstLane(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression>? definitions,
        TypeConstraint? expected,
        IAbiLayoutClassifier? abi)
    {
        if (expected is not null && HomogeneousCount(expected, abi) <= 1)
        {
            return null;
        }

        if (expected is not null && IsPackedValue(expression, expected, abi))
        {
            return expression;
        }

        var current = LaneArgument(expression, definitions);
        if (expected is not null && IsPackedValue(current, expected, abi))
        {
            return current;
        }

        if (expected is null
            && current.Type is TypeConstraint.ManagedValue
            && HomogeneousCount(current.Type, abi) > 1)
        {
            return current;
        }

        if (current is SemanticExpression.Binary binary
            && IsMulOrDiv(binary.Operator, out var op)
            && TrySplitLaneAndScalar(
                binary,
                op,
                0,
                definitions,
                out var inner,
                out var scalar)
            // 成对读的令牌不是向量：`ldp s3, s4, [sp, #0x14]` 读的是两颗相邻的标量，第 0 路乘上 Quaternion 的首 lane 也只是一次标量乘。
            // （直接赋给一颗值类型局部的第 0 路不同：`ldp s0, s1; ldr s2` 把一颗 Vector3 读进寄存器，令牌代表的就是这颗值。）
            && TryLiftFirstLane(inner, definitions, expected, abi) is { Type: not TypeConstraint.ManagedReference } scaled)
        {
            if (!IsScaleFactor(scalar, scaled, definitions, abi))
            {
                return null;
            }

            var type = expected ?? scaled.Type;
            var factor = LaneArgument(scalar, definitions);
            return new SemanticExpression.Binary(
                op,
                scaled,
                definitions is null ? factor : SemanticForwarding.Forwardable(scalar, factor, definitions),
                type,
                binary.Evidence);
        }

        var vectorType = expected;
        if (vectorType is null
            && !TryInferFirstLaneType(current, definitions, out vectorType))
        {
            return null;
        }

        if (vectorType is null || HomogeneousCount(vectorType, abi) <= 1)
        {
            return null;
        }

        if (!TryVectorOperand(current, 0, definitions, vectorType, out var vector))
        {
            return null;
        }

        if (expected is not null
            && TypeKeyOf(expected) is { } expectedKey
            && TypeKeyOf(vector.Type) is { } actualKey
            && !TypeKey.SameDefinition(expectedKey, actualKey))
        {
            return null;
        }

        return vector;
    }

    private static bool TryInferFirstLaneType(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression>? definitions,
        out TypeConstraint type)
    {
        type = null!;
        if (TryLaneAggregate(expression, 0, definitions, out var aggregate)
            && aggregate.Type is TypeConstraint.ManagedValue)
        {
            type = aggregate.Type;
            return true;
        }

        if (expression is SemanticExpression.Binary nested
            && IsAddOrSub(nested.Operator, out _)
            && TryLaneAggregate(nested.Left, 0, definitions, out var left)
            && left.Type is TypeConstraint.ManagedValue)
        {
            type = left.Type;
            return true;
        }

        return false;
    }

    private static bool IsScaleFactor(
        SemanticExpression scalar,
        SemanticExpression lifted,
        IReadOnlyDictionary<int, SemanticExpression>? definitions,
        IAbiLayoutClassifier? abi)
    {
        var factor = LaneArgument(scalar, definitions);
        if (TryLiftFirstLane(factor, definitions, lifted.Type, abi) is { } other
            && SameAggregate(other, lifted, definitions))
        {
            return false;
        }

        return IsFloatLaneExpression(factor);
    }

    /// <summary>
    /// 这一 lane 要么是 <c>v.x</c>，要么是 <c>a.x - b.x</c>（整颗向量差的分量）。
    /// </summary>
    private static bool TryVectorOperand(
        SemanticExpression expression,
        int index,
        IReadOnlyDictionary<int, SemanticExpression>? definitions,
        TypeConstraint vectorType,
        out SemanticExpression vector)
    {
        if (TryLaneAggregate(expression, index, definitions, out vector))
        {
            return true;
        }

        var current = LaneArgument(expression, definitions);
        if (current is SemanticExpression.Binary binary
            && IsAddOrSub(binary.Operator, out var normalized)
            && TryLaneAggregate(binary.Left, index, definitions, out var left)
            && TryLaneAggregate(binary.Right, index, definitions, out var right))
        {
            vector = new SemanticExpression.Binary(
                normalized,
                left,
                right,
                vectorType,
                binary.Evidence);
            return true;
        }

        vector = null!;
        return false;
    }

    /// <summary>
    /// 嵌套的分量乘除：<c>new T((a.x/s)*k, (a.y/s)*k)</c> 就是 <c>(a/s)*k</c>。
    /// 公共因子若是 <c>第一路 * k</c>，那是 SIMD 把已缩放的 x 当 splat，还原成 k。
    /// </summary>
    private static SemanticExpression? TryComponentwiseNestedOperator(
        SemanticExpression.NewObject created,
        IReadOnlyDictionary<int, SemanticExpression>? definitions)
    {
        if (created.Type is not TypeConstraint.ManagedValue
            || created.Arguments.Length is not (2 or 3 or 4))
        {
            return null;
        }

        string? op = null;
        SemanticExpression? scalar = null;
        var inners = new SemanticExpression[created.Arguments.Length];
        for (var index = 0; index < created.Arguments.Length; index++)
        {
            var argument = LaneArgument(created.Arguments[index], definitions);
            if (argument is not SemanticExpression.Binary binary
                || !IsMulOrDiv(binary.Operator, out var normalized)
                || !TrySplitLaneAndScalar(
                    binary,
                    normalized,
                    index,
                    definitions,
                    out var innerLane,
                    out var other))
            {
                return null;
            }

            if (op is null)
            {
                op = normalized;
            }
            else if (op != normalized)
            {
                return null;
            }

            inners[index] = innerLane;
            var factor = LaneArgument(other, definitions);
            if (scalar is null)
            {
                scalar = factor;
                continue;
            }

            if (!SamePeeled(scalar, factor, definitions))
            {
                return null;
            }
        }

        if (op is null || scalar is null)
        {
            return null;
        }

        scalar = ReduceSplatScale(op, scalar, inners[0], definitions);
        var inner = created with { Arguments = [.. inners] };
        inner = TryCompleteComponentwiseOperator(inner, definitions) ?? inner;
        SemanticExpression packed = TryComponentwiseOperator(inner, definitions)
            ?? TryComponentwiseScalarOperator(inner, definitions)
            ?? inner;
        return new SemanticExpression.Binary(
            op,
            packed,
            scalar,
            created.Type,
            created.Evidence);
    }

    private static bool TrySplitLaneAndScalar(
        SemanticExpression.Binary binary,
        string normalized,
        int index,
        IReadOnlyDictionary<int, SemanticExpression>? definitions,
        out SemanticExpression innerLane,
        out SemanticExpression other)
    {
        innerLane = null!;
        other = null!;
        if (IsLaneOrNestedLane(binary.Left, index, definitions))
        {
            innerLane = binary.Left;
            other = binary.Right;
            return true;
        }

        if (normalized == "*f" && IsLaneOrNestedLane(binary.Right, index, definitions))
        {
            innerLane = binary.Right;
            other = binary.Left;
            return true;
        }

        return false;
    }

    private static bool IsLaneOrNestedLane(
        SemanticExpression expression,
        int index,
        IReadOnlyDictionary<int, SemanticExpression>? definitions,
        HashSet<int>? visiting = null,
        int depth = 0)
    {
        if (depth > 64)
        {
            return false;
        }

        visiting ??= [];
        if (expression is SemanticExpression.Local local && !visiting.Add(local.Id))
        {
            return false;
        }

        var current = LaneArgument(expression, definitions);
        if (TryVectorOperand(
                current,
                index,
                definitions,
                current.Type,
                out _))
        {
            return true;
        }

        if (current is SemanticExpression.Binary binary
            && IsMulOrDiv(binary.Operator, out var normalized))
        {
            return IsLaneOrNestedLane(binary.Left, index, definitions, visiting, depth + 1)
                || normalized == "*f"
                    && IsLaneOrNestedLane(binary.Right, index, definitions, visiting, depth + 1);
        }

        return false;
    }

    private static SemanticExpression ReduceSplatScale(
        string op,
        SemanticExpression scalar,
        SemanticExpression firstInner,
        IReadOnlyDictionary<int, SemanticExpression>? definitions)
    {
        if (op != "*f"
            || LaneArgument(scalar, definitions) is not SemanticExpression.Binary splat
            || !IsMulOrDiv(splat.Operator, out var splatOp)
            || splatOp != "*f")
        {
            return scalar;
        }

        if (SamePeeled(splat.Left, firstInner, definitions)
            && IsFloatLaneExpression(LaneArgument(splat.Right, definitions)))
        {
            return splat.Right;
        }

        if (SamePeeled(splat.Right, firstInner, definitions)
            && IsFloatLaneExpression(LaneArgument(splat.Left, definitions)))
        {
            return splat.Left;
        }

        return scalar;
    }

    private static bool SamePeeled(
        SemanticExpression left,
        SemanticExpression right,
        IReadOnlyDictionary<int, SemanticExpression>? definitions) =>
        SameAggregate(left, right, definitions)
        || LaneArgument(left, definitions).Equals(LaneArgument(right, definitions));

    /// <summary>
    /// AAPCS64 把同一标量 splat 进 HFA 的每个 lane。字段已经是值类型时，
    /// <c>color = 1f</c> 就是 <c>new T(1, 1, …)</c>，不是把 float 硬塞进结构体。
    /// 显式的广播寄存器（<c>fmov v1.2s, #5.0; str d1, [this, #paddingOffset]</c> 的 <c>lane_splat(5f)</c>）也一样：
    /// 它的 lane 数盖得住这颗 HFA 时，每个分量都是被广播的那个标量（以前发射成 <c>FromPointer&lt;Vector2&gt;((long)5f)</c>）。
    /// </summary>
    private static SemanticExpression? TrySplatScalarStore(
        SemanticExpression target,
        SemanticExpression value,
        IAbiLayoutClassifier? abi,
        EvidenceSet evidence,
        IReadOnlyDictionary<int, TypeConstraint>? locals = null,
        IReadOnlySet<int>? doubledSplatLocals = null)
    {
        if (target.Type is not TypeConstraint.ManagedValue managed)
        {
            return null;
        }

        var count = HomogeneousCount(managed, abi);
        var doubledHalf = target is SemanticExpression.Local targetLocal
            && doubledSplatLocals is not null
            && doubledSplatLocals.Contains(targetLocal.Id);
        if (count > 1
            && locals is not null
            && value is SemanticExpression.RuntimeIntrinsic
            {
                Name: "arm64.lane_splat" or "arm64.dup",
                Type: TypeConstraint.Float { Width: var registerBits }
            }
            && registerBits is 64 or 128
            && (registerBits / 32 >= count || doubledHalf && registerBits == 64 && count == 4)
            && TryLaneSplat(value, locals, evidence) is { Type: TypeConstraint.Float { Width: <= 32 } } broadcast)
        {
            var copies = new SemanticExpression[count];
            Array.Fill(copies, broadcast);
            return Create(managed, copies, evidence);
        }

        if (count <= 1
            || IsPackedValue(value, managed, abi)
            || !IsSplatImmediate(value))
        {
            return null;
        }

        var element = ElementType(managed, abi, evidence);
        var lane = value is SemanticExpression.Constant { Value: double number }
            ? element is TypeConstraint.Float { Width: 64 }
                ? value
                : new SemanticExpression.Constant((float)number, element, evidence)
            : value;
        var lanes = new SemanticExpression[count];
        Array.Fill(lanes, lane);
        return Create(managed, lanes, evidence);
    }

    private static bool IsSplatImmediate(SemanticExpression value) =>
        value is SemanticExpression.Constant { Value: float or double };

    /// <summary>
    /// 赋进 HFA 落点的是另一种同形 HFA 的逐 lane 构造（<c>fmov v0.4s, #1.0; str q0, [this, #endValueColor]</c> 的广播寄存器
    /// 先按 4 条 float lane 认成 <c>new Vector4(1f, 1f, 1f, 1f)</c>，落点却是 Color）：AAPCS64 下两者元素种类、个数相同，
    /// 内存里逐 lane 一样，按落点类型构造同样的 lane（<c>new Color(1f, 1f, 1f, 1f)</c>），不靠两种类型之间的转换
    /// （没有转换运算符的同形结构体之间根本编不过）。对象初始化器、lane 数或元素种类对不上都不动。
    /// </summary>
    private static SemanticExpression? TryRetypeHomogeneousConstruction(
        SemanticExpression target,
        SemanticExpression value,
        IAbiLayoutClassifier? abi,
        EvidenceSet evidence)
    {
        if (abi is null
            || target.Type is not TypeConstraint.ManagedValue { Type: { } wanted } managed
            || value is not SemanticExpression.NewObject
            {
                Members.IsDefaultOrEmpty: true,
                Type: TypeConstraint.ManagedValue { Type: { } built }
            } created
            || TypeKey.SameDefinition(wanted, built)
            || HomogeneousCount(managed, abi) is var count && count <= 1
            || created.Arguments.Length != count
            || abi.Classify(managed) != abi.Classify(created.Type))
        {
            return null;
        }

        return Create(managed, created.Arguments, evidence);
    }

    /// <summary>
    /// 标量 float 写进 HFA：AAPCS64 只占 lane 0，其余是 0，后面的
    /// <c>.y =</c> / <c>stur</c> 再补。不能收成 FromPointer——C# 没有
    /// <c>Vector3 v = x</c>。常量广播仍走 <see cref="TrySplatScalarStore"/>。
    /// </summary>
    private static SemanticExpression? TryFirstLaneScalarStore(
        SemanticExpression target,
        SemanticExpression value,
        IAbiLayoutClassifier? abi,
        IReadOnlyDictionary<int, TypeConstraint> locals,
        EvidenceSet evidence)
    {
        if (target.Type is not TypeConstraint.ManagedValue managed)
        {
            return null;
        }

        var count = HomogeneousCount(managed, abi);
        if (count <= 1
            || IsPackedValue(value, managed, abi)
            || !IsFirstLaneScalar(value, locals))
        {
            return null;
        }

        var element = ElementType(managed, abi, evidence);
        var lanes = new SemanticExpression[count];
        lanes[0] = value.Type is TypeConstraint.Float { Width: <= 32 }
            ? value
            : value with { Type = element };
        var zero = Zero(element, evidence);
        for (var index = 1; index < count; index++)
        {
            lanes[index] = zero;
        }

        return Create(managed, lanes, evidence);
    }

    private static bool IsFirstLaneScalar(
        SemanticExpression value,
        IReadOnlyDictionary<int, TypeConstraint> locals) =>
        IsScalarFloat32(value, locals)
        || value is SemanticExpression.Binary
        {
            Operator: "+" or "+f" or "-" or "-f" or "*" or "*f" or "/" or "/f"
        } binary
        && IsScalarFloat32(binary.Left, locals)
        && IsScalarFloat32(binary.Right, locals);

    /// <summary>
    /// 同块里把 HFA 的每个分量都写完：收成一次构造。分量名走布局
    /// （x/y/z/w 或 r/g/b/a），不钉某个脚本的字段。
    /// </summary>
    private static ImmutableArray<SemanticStatement> PackComponentFieldStores(
        ImmutableArray<SemanticStatement> statements,
        IAbiLayoutClassifier? abi,
        IReadOnlyDictionary<int, SemanticExpression>? definitions)
    {
        ImmutableArray<SemanticStatement>.Builder? builder = null;
        var dropped = new HashSet<int>();
        for (var index = 0; index < statements.Length; index++)
        {
            if (dropped.Contains(index)
                || statements[index] is not SemanticStatement.Assign
                {
                    Target: SemanticExpression.Field component
                }
                || !TryComponentParent(component, out var parent, out _)
                || HomogeneousCount(parent.Type, abi) is var count
                && count <= 1
                || !TryCollectComponentLanes(
                    statements,
                    parent,
                    count,
                    definitions,
                    out var lanes,
                    out var written,
                    out var cleared))
            {
                continue;
            }

            if (Create(parent.Type, lanes, statements[index].Evidence) is not { } packed)
            {
                continue;
            }

            // 每个分量写的都是零：这颗值就是 default。`.locals init` 把整颗结构体清零、清零又按字段切开时，内嵌的 HFA 字段是逐分量的零写；
            // 拼成 `new Quaternion(0f, 0f, 0f, 0f)` 的话下游认「写的是零」的各处要先知道那个构造是平凡的才认得出，
            // 清零就混进了初始化器（sa BoneInfo.Create 的 `Rotation = new Quaternion(0f, 0f, 0f, 0f)`）。
            if (lanes.All(lane => lane is SemanticExpression.Constant { Value: 0f or 0d or 0 or 0L }))
            {
                packed = new SemanticExpression.RuntimeIntrinsic("Default", [], parent.Type, statements[index].Evidence);
            }

            // 构造放在哪一次写的位置，各路的值在那里都得算出同一个值：先试最早一次（后面各路的值那时已经定了），不成再试最后一次
            // （前面各路的值到那时没被改）。g2 UIButtonImage.OnPopulateMesh 的 uv1：z、w 先写 0，x、y 是之后才算出的
            // `(位置 − min) * 系数`，放在最早一次就读成了上一圈的值（错码）。
            var at = written.Min();
            if (!written.All(lane => EvaluableAt(statements, lane, at, written, parent)))
            {
                at = written.Max();
                if (!written.All(lane => EvaluableAt(statements, lane, at, written, parent)))
                {
                    continue;
                }
            }

            builder ??= statements.ToBuilder();
            builder[at] = new SemanticStatement.Assign(
                parent,
                packed,
                ((SemanticStatement.Assign)statements[at]).Evidence);
            foreach (var other in written)
            {
                if (other != at)
                {
                    dropped.Add(other);
                }
            }

            // 分量写齐之前那次整颗清零再也读不到（它到各分量写之间没有别的语句提这颗值）。
            if (cleared is { } zeroed)
            {
                dropped.Add(zeroed);
            }
        }

        if (builder is null)
        {
            return statements;
        }

        for (var index = builder.Count - 1; index >= 0; index--)
        {
            if (dropped.Contains(index))
            {
                builder.RemoveAt(index);
            }
        }

        return builder.ToImmutable();
    }

    /// <summary>
    /// 第 <paramref name="from"/> 句写进分量的值挪到第 <paramref name="to"/> 句处求值还是同一个值：中间没有改它读到的局部；
    /// 它读内存（字段、元素、运行时读）时，中间除了这一组分量写，不许有别的写内存或调用。它自己不能是调用，也不能读这颗聚合。
    /// </summary>
    private static bool EvaluableAt(
        ImmutableArray<SemanticStatement> statements,
        int from,
        int to,
        IReadOnlyCollection<int> written,
        SemanticExpression.Field parent)
    {
        if (from == to)
        {
            return true;
        }

        var nodes = SemanticExpressionWalk.All(((SemanticStatement.Assign)statements[from]).Value).ToList();
        if (nodes.Any(node => IsEffect(node)
                || node is SemanticExpression.Field field
                && (SameSource(field, parent) || field.Receiver is { } receiver && SameSource(receiver, parent))))
        {
            return false;
        }

        var locals = nodes.OfType<SemanticExpression.Local>().Select(local => local.Id).ToHashSet();
        // 按值的局部 / 形参里的分量（`carPos.x`，carPos 是按值传入的 Vector3）不是读内存：别处的写改不到它，
        // 只有对那颗值本身的写、或把它整颗交给调用才改得到，下面逐条看。以前一律算读内存，中间夹一条
        // `this._nextTrackCheckTime = …` 就放弃打包，`_lastTrackQueryCarPos = carPos` 拆成了逐分量写。
        var roots = nodes.OfType<SemanticExpression.Field>().Select(ValueRoot).OfType<SemanticExpression>().ToList();
        var readsMemory = nodes.Any(node => node is SemanticExpression.ArrayElement or SemanticExpression.RuntimeIntrinsic
            || node is SemanticExpression.Field field && ValueRoot(field) is null);
        for (var index = Math.Min(from, to) + 1; index < Math.Max(from, to); index++)
        {
            if (written.Contains(index))
            {
                continue;
            }

            if (statements[index] is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value })
            {
                if (locals.Contains(target.Id) || readsMemory && SemanticExpressionWalk.All(value).Any(IsEffect))
                {
                    return false;
                }

                continue;
            }

            if (readsMemory || Touches(statements[index], roots))
            {
                return false;
            }
        }

        return true;

        // 一路字段链只经过值类型、根是按值的局部 / 形参（不是 this，结构体方法的 this 是引用）：这颗值本身的分量。
        static SemanticExpression? ValueRoot(SemanticExpression.Field field)
        {
            SemanticExpression current = field;
            while (current is SemanticExpression.Field { IsStatic: false, Receiver: { Type: TypeConstraint.ManagedValue } receiver })
            {
                current = receiver;
            }

            return current is SemanticExpression.Local { Type: TypeConstraint.ManagedValue }
                or SemanticExpression.Parameter { Type: TypeConstraint.ManagedValue, Name: not "this" }
                ? current
                : null;
        }

        static bool SameRoot(SemanticExpression left, SemanticExpression right) => (left, right) switch
        {
            (SemanticExpression.Local l, SemanticExpression.Local r) => l.Id == r.Id,
            (SemanticExpression.Parameter l, SemanticExpression.Parameter r) => l.Index == r.Index,
            _ => false
        };

        // 写进根（形参重新赋值、往它的字段里写），或把根整颗交给调用（可能按引用改它）。
        static bool Touches(SemanticStatement statement, List<SemanticExpression> roots)
        {
            if (roots.Count == 0)
            {
                return false;
            }

            if (statement is SemanticStatement.Assign { Target: var target })
            {
                var written = target;
                while (written is SemanticExpression.Field { IsStatic: false, Receiver: { } receiver })
                {
                    written = receiver;
                }

                if (roots.Any(root => SameRoot(root, written)))
                {
                    return true;
                }
            }

            return SemanticExpressionWalk.All(statement).Any(node => node switch
            {
                SemanticExpression.AddressOf { Target: var target } => MatchesRoot(target, roots),
                SemanticExpression.Call call => (call.Receiver is { } receiver && MatchesRoot(receiver, roots))
                    || call.Arguments.Any(argument => MatchesRoot(argument, roots)),
                SemanticExpression.RuntimeIntrinsic intrinsic => intrinsic.Arguments.Any(argument => MatchesRoot(argument, roots)),
                _ => false
            });

            static bool MatchesRoot(SemanticExpression expression, List<SemanticExpression> roots)
            {
                var current = expression;
                if (current is SemanticExpression.AddressOf { Target: var target })
                {
                    current = target;
                }

                while (current is SemanticExpression.Field { IsStatic: false, Receiver: { } receiver })
                {
                    current = receiver;
                }

                return roots.Any(root => SameRoot(root, current));
            }
        }

        static bool IsEffect(SemanticExpression expression) =>
            expression is SemanticExpression.Call or SemanticExpression.NewObject { Type: TypeConstraint.ManagedReference }
                or SemanticExpression.NewArray or SemanticExpression.Await
            || expression is SemanticExpression.RuntimeIntrinsic intrinsic && intrinsic.Name.StartsWith("call.", StringComparison.Ordinal);
    }

    private static bool TryComponentParent(
        SemanticExpression.Field field,
        out SemanticExpression.Field parent,
        out int lane)
    {
        parent = field;
        lane = -1;
        if (field.Receiver is not SemanticExpression.Field owner)
        {
            return false;
        }

        for (var index = 0; index < InstanceOffsetFields.MaxHfaComponents; index++)
        {
            if (!IsLaneName(field.Key.Name, index))
            {
                continue;
            }

            parent = owner;
            lane = index;
            return true;
        }

        return false;
    }

    private static bool TryCollectComponentLanes(
        ImmutableArray<SemanticStatement> statements,
        SemanticExpression.Field parent,
        int count,
        IReadOnlyDictionary<int, SemanticExpression>? definitions,
        out SemanticExpression[] lanes,
        out List<int> written,
        out int? cleared)
    {
        lanes = new SemanticExpression[count];
        written = [];
        cleared = null;
        var seen = new int[count];
        Array.Fill(seen, -1);
        for (var index = 0; index < statements.Length; index++)
        {
            // 整颗清零（<c>t.a = default</c>：16 字节的清零正好盖住这颗字段）之后再逐分量写齐：清零盖掉它之前写的分量，
            // 之后的分量写又把它整颗盖掉——这颗值就是那几个分量。清零不读任何东西，夹在中间不算「别处提到了这颗值」。
            if (statements[index] is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Field whole,
                    Value: SemanticExpression.RuntimeIntrinsic { Name: "Default", Arguments.IsEmpty: true }
                }
                && SameSource(whole, parent))
            {
                Array.Fill(seen, -1);
                Array.Clear(lanes);
                cleared = index;
                continue;
            }

            if (statements[index] is not SemanticStatement.Assign
                {
                    Target: SemanticExpression.Field component,
                    Value: var value
                }
                || !TryComponentParent(component, out var owner, out var lane)
                || lane < 0
                || lane >= count
                || !SameSource(owner, parent))
            {
                if (MentionsAggregate(statements[index], parent, definitions))
                {
                    return false;
                }

                continue;
            }

            lanes[lane] = value;
            seen[lane] = index;
        }

        for (var lane = 0; lane < count; lane++)
        {
            if (seen[lane] < 0 || lanes[lane] is null)
            {
                return false;
            }

            written.Add(seen[lane]);
        }

        return true;
    }

    private static bool MentionsAggregate(
        SemanticStatement statement,
        SemanticExpression.Field parent,
        IReadOnlyDictionary<int, SemanticExpression>? definitions)
    {
        if (statement is SemanticStatement.Assign { Target: SemanticExpression.Field target }
            && TryComponentParent(target, out var owner, out _)
            && SameSource(owner, parent))
        {
            return false;
        }

        foreach (var expression in SemanticExpressionWalk.All(statement))
        {
            if (expression is SemanticExpression.Field field
                && (SameSource(field, parent)
                    || field.Receiver is { } receiver && SameSource(receiver, parent)))
            {
                return true;
            }
        }

        _ = definitions;
        return false;
    }

    /// <summary>
    /// <c>inputDelta = dx</c> 这种把 float 写进 Vector2 字段：同块里若有配对的
    /// <c>dy = a.y - b.y</c>，收成 <c>a - b</c>。
    /// </summary>
    private static ImmutableArray<SemanticStatement> CompletePartialHfaStores(
        ImmutableArray<SemanticStatement> statements,
        IAbiLayoutClassifier? abi,
        IReadOnlyDictionary<int, SemanticExpression>? definitions,
        ConstructedState state)
    {
        ImmutableArray<SemanticStatement>.Builder? builder = null;
        for (var index = 0; index < statements.Length; index++)
        {
            if (statements[index] is not SemanticStatement.Assign
                {
                    Target: SemanticExpression.Field { Type: TypeConstraint.ManagedValue } field
                } assign
                || HomogeneousCount(field.Type, abi) != 2
                || IsPackedValue(assign.Value, field.Type, abi)
                || FindMatchingLane(assign.Value, 0, 1, statements, definitions) is not { } sibling
                || Create(field.Type, [assign.Value, sibling], assign.Evidence)
                    is not SemanticExpression.NewObject packed)
            {
                continue;
            }

            builder ??= statements.ToBuilder();
            builder[index] = assign with
            {
                Value = SimplifyConstructed(packed, abi, definitions, state: state)
            };
        }

        return builder?.ToImmutable() ?? statements;
    }

    private static SemanticExpression? FindMatchingLane(
        SemanticExpression lane,
        int fromIndex,
        int toIndex,
        ImmutableArray<SemanticStatement> statements,
        IReadOnlyDictionary<int, SemanticExpression>? definitions)
    {
        if (!TryDescribeLane(lane, fromIndex, definitions, out var op, out var left, out var right))
        {
            return null;
        }

        foreach (var statement in statements)
        {
            if (statement is not SemanticStatement.Assign assign
                || ReferenceEquals(assign.Value, lane)
                || !MatchesDescribedLane(assign.Value, toIndex, op, left, right, definitions))
            {
                continue;
            }

            return assign.Value;
        }

        return null;
    }

    private static bool TryDescribeLane(
        SemanticExpression expression,
        int index,
        IReadOnlyDictionary<int, SemanticExpression>? definitions,
        out string? op,
        out SemanticExpression left,
        out SemanticExpression? right)
    {
        op = null;
        left = null!;
        right = null;
        var current = LaneArgument(expression, definitions);
        if (current is SemanticExpression.Binary binary
            && IsAddOrSub(binary.Operator, out var normalized)
            && TryLaneAggregate(binary.Left, index, definitions, out left)
            && TryLaneAggregate(binary.Right, index, definitions, out var other))
        {
            op = normalized;
            right = other;
            return true;
        }

        return TryLaneAggregate(current, index, definitions, out left);
    }

    private static bool MatchesDescribedLane(
        SemanticExpression expression,
        int index,
        string? op,
        SemanticExpression left,
        SemanticExpression? right,
        IReadOnlyDictionary<int, SemanticExpression>? definitions)
    {
        var current = LaneArgument(expression, definitions);
        if (op is not null
            && right is not null
            && current is SemanticExpression.Binary binary
            && IsAddOrSub(binary.Operator, out var got)
            && got == op
            && TryLaneAggregate(binary.Left, index, definitions, out var laneLeft)
            && TryLaneAggregate(binary.Right, index, definitions, out var laneRight)
            && SameAggregate(laneLeft, left, definitions)
            && SameAggregate(laneRight, right, definitions))
        {
            return true;
        }

        return op is null
            && TryLaneAggregate(current, index, definitions, out var aggregate)
            && SameAggregate(aggregate, left, definitions);
    }

    private static bool IsFloatLaneExpression(SemanticExpression expression) =>
        expression.Type is TypeConstraint.Float
        || expression is SemanticExpression.Field { Type: TypeConstraint.Float }
        || expression is SemanticExpression.Call { Type: TypeConstraint.Float }
        || expression is SemanticExpression.RuntimeIntrinsic { Type: TypeConstraint.Float }
        || expression is SemanticExpression.Binary { Operator: "+f" or "-f" or "*f" or "/f" }
        || expression is SemanticExpression.Constant { Value: float or double };

    private static bool IsAddOrSub(string op, out string normalized)
    {
        normalized = op switch
        {
            "+" or "+f" or "add" or "fadd" => "+f",
            "-" or "-f" or "sub" or "fsub" => "-f",
            _ => string.Empty
        };
        return normalized.Length > 0;
    }

    private static bool IsMulOrDiv(string op, out string normalized)
    {
        normalized = op switch
        {
            "*" or "*f" or "mul" or "fmul" => "*f",
            "/" or "/f" or "div" or "fdiv" => "/f",
            _ => string.Empty
        };
        return normalized.Length > 0;
    }

    private static bool IsLaneName(string name, int index) => index switch
    {
        0 => name is "x" or "r",
        1 => name is "y" or "g",
        2 => name is "z" or "b",
        3 => name is "w" or "a",
        _ => false
    };

    private static bool TryLaneAggregate(
        SemanticExpression expression,
        int index,
        IReadOnlyDictionary<int, SemanticExpression>? definitions,
        out SemanticExpression aggregate)
    {
        aggregate = null!;
        var current = LaneArgument(expression, definitions);
        if (current is SemanticExpression.Field { Receiver: { } fieldReceiver } field
            && fieldReceiver.Type is not TypeConstraint.ManagedReference
            && IsLaneName(field.Key.Name, index))
        {
            aggregate = fieldReceiver;
            return true;
        }

        if (current is SemanticExpression.Call { Receiver: { } callReceiver } call
            && callReceiver.Type is not TypeConstraint.ManagedReference
            && IsLaneGetter(call, index))
        {
            aggregate = callReceiver;
            return true;
        }

        return TryPartSource(current, index, out aggregate, definitions);
    }

    private static bool IsLaneGetter(SemanticExpression.Call call, int index)
    {
        var name = call.DisplayName ?? call.Method?.Name;
        if (string.IsNullOrWhiteSpace(name))
        {
            return false;
        }

        var lane = name.StartsWith("get_", StringComparison.Ordinal)
            ? name["get_".Length..]
            : name;
        return IsLaneName(lane, index);
    }

    /// <summary>
    /// SIMD 寄存器里已经是整颗 HFA，但类型还停在 float：
    /// <c>new Quaternion(v, v[1], v[2], v[3])</c> 就是那颗寄存器。
    /// </summary>
    private static SemanticExpression? TryPackedFromScalarRegister(
        SemanticExpression.NewObject created,
        IReadOnlyDictionary<int, SemanticExpression>? definitions)
    {
        if (created.Arguments.Length < 2
            || created.Type is not TypeConstraint.ManagedValue)
        {
            return null;
        }

        var first = created.Arguments[0];
        for (var index = 1; index < created.Arguments.Length; index++)
        {
            if (!TryPartSource(created.Arguments[index], index, out var source, definitions)
                || !SameAggregate(source, first, definitions))
            {
                return null;
            }
        }

        if (first.Type is TypeConstraint.ManagedValue)
        {
            return first;
        }

        return TryLiftFirstLane(first, definitions, created.Type, null)
            ?? (first with { Type = created.Type });
    }

    private static bool SameAggregate(
        SemanticExpression left,
        SemanticExpression right,
        IReadOnlyDictionary<int, SemanticExpression>? definitions)
    {
        var a = definitions is null ? left : SemanticDefinitions.Deref(left, definitions);
        var b = definitions is null ? right : SemanticDefinitions.Deref(right, definitions);
        if (SameSource(a, b) || a.Equals(b))
        {
            return true;
        }

        if (a is SemanticExpression.Binary leftOp
            && b is SemanticExpression.Binary rightOp
            && OperatorsMatch(leftOp.Operator, rightOp.Operator)
            && SameAggregate(leftOp.Left, rightOp.Left, definitions)
            && SameAggregate(leftOp.Right, rightOp.Right, definitions))
        {
            return true;
        }

        if (a is SemanticExpression.NewObject leftCreated
            && b is SemanticExpression.NewObject rightCreated
            && TypeKey.SameDefinition(leftCreated.ObjectType, rightCreated.ObjectType)
            && leftCreated.Arguments.Length == rightCreated.Arguments.Length)
        {
            for (var index = 0; index < leftCreated.Arguments.Length; index++)
            {
                if (!SameAggregate(
                        leftCreated.Arguments[index],
                        rightCreated.Arguments[index],
                        definitions))
                {
                    return false;
                }
            }

            return true;
        }

        if (a is SemanticExpression.Call leftCall
            && b is SemanticExpression.Call rightCall
            && leftCall.DisplayName == rightCall.DisplayName
            && leftCall.Arguments.Length == rightCall.Arguments.Length
            && SameOptional(leftCall.Receiver, rightCall.Receiver, definitions))
        {
            for (var index = 0; index < leftCall.Arguments.Length; index++)
            {
                if (!SameAggregate(
                        leftCall.Arguments[index],
                        rightCall.Arguments[index],
                        definitions))
                {
                    return false;
                }
            }

            return true;
        }

        return false;
    }

    private static bool SameOptional(
        SemanticExpression? left,
        SemanticExpression? right,
        IReadOnlyDictionary<int, SemanticExpression>? definitions) =>
        (left, right) switch
        {
            (null, null) => true,
            (null, _) or (_, null) => false,
            ({ } a, { } b) => SameAggregate(a, b, definitions)
        };

    private static bool OperatorsMatch(string left, string right) =>
        left == right
        || IsAddOrSub(left, out var leftAdd) && IsAddOrSub(right, out var rightAdd) && leftAdd == rightAdd
        || IsMulOrDiv(left, out var leftMul) && IsMulOrDiv(right, out var rightMul) && leftMul == rightMul;

    /// <summary>
    /// 较小 HFA 的全部 lane 再加上末尾 0，就是较大 HFA 的隐式转换。
    /// <c>new T(s.lane0, s.lane1, 0)</c> 和 <c>new T(s, 0)</c> 都是这个形状。
    /// </summary>
    private static SemanticExpression? TryWidenFromSmallerAggregate(
        SemanticExpression.NewObject created,
        IAbiLayoutClassifier? abi,
        IReadOnlyDictionary<int, SemanticExpression>? definitions,
        IValueTypePartLookup? parts)
    {
        var destination = HomogeneousCount(created.Type, abi);
        if (destination <= 1)
        {
            return null;
        }

        if (TryPackedSource(created.Arguments[0], abi, destination) is { } packed
            && TrailingArgsArePlaceholdersOrLanesOf(created.Arguments, packed))
        {
            return packed;
        }

        if (TryPartSource(created.Arguments[0], 0, out var source, definitions)
            && HomogeneousCount(source.Type, abi) is var count
            && count > 1
            && count <= destination
            && count <= created.Arguments.Length)
        {
            for (var index = 1; index < count; index++)
            {
                if (!TryPartSource(created.Arguments[index], index, out var next, definitions)
                    || !SameSource(source, next))
                {
                    return null;
                }
            }

            if (created.Arguments.Skip(count).All(IsPlaceholderComponent))
            {
                return source;
            }
        }

        if (TryFieldSource(created.Arguments, abi, destination, definitions, parts) is { } fields)
        {
            return fields;
        }

        return null;
    }

    private static SemanticExpression? TryPackedSource(
        SemanticExpression expression,
        IAbiLayoutClassifier? abi,
        int destination)
    {
        var source = HomogeneousCount(expression.Type, abi);
        return source > 1
            && source < destination
            && TypeKeyOf(expression.Type) is not null
            && expression is not SemanticExpression.Constant
            && expression is not SemanticExpression.Unknown
                ? expression
                : null;
    }

    /// <summary>
    /// 较小 HFA 后面既可能是占位 0，也可能再写一遍自己的 .y。
    /// <c>new Vector3(p, p.y, 0)</c> 和 <c>new Vector3(p, 0)</c> 是同一次拓宽。
    /// </summary>
    private static bool TrailingArgsArePlaceholdersOrLanesOf(
        ImmutableArray<SemanticExpression> arguments,
        SemanticExpression packed)
    {
        for (var index = 1; index < arguments.Length; index++)
        {
            if (IsPlaceholderComponent(arguments[index])
                || IsLaneOf(arguments[index], packed, index))
            {
                continue;
            }

            return false;
        }

        return true;
    }

    /// <summary>
    /// 这一路是不是 <paramref name="source"/> 自己的第 <paramref name="index"/> 路：按这个 lane 号读出来的，或布局上排在这一位的字段。
    /// 同一颗值的别的字段不算——<c>new Vector3(v, v.z, v.y)</c> 的后两路是调换过的，不是 v 原样带着的那两路。
    /// </summary>
    private static bool IsLaneOf(
        SemanticExpression expression,
        SemanticExpression source,
        int index,
        IValueTypePartLookup? parts = null)
    {
        if (TryPartSource(expression, index, out var from) && SameSource(from, source))
        {
            return true;
        }

        return index > 0
            && expression is SemanticExpression.Field { Receiver: { } receiver } field
            && IsLaneField(field, index, parts)
            && SameSource(receiver, source);
    }

    /// <summary>
    /// 字段是不是所属值类型布局上的第 <paramref name="index"/> 个：查得到布局按布局认，查不到（没给查找、类型不在元数据里）才按分量名的约定。
    /// </summary>
    private static bool IsLaneField(SemanticExpression.Field field, int index, IValueTypePartLookup? parts) =>
        parts?.FindInstanceFieldByLayoutIndex(field.Key.DeclaringType, 0) is null
            ? IsLaneName(field.Key.Name, index)
            : parts.FindInstanceFieldByLayoutIndex(field.Key.DeclaringType, index) is { } placed
                && string.Equals(placed.Key.Name, field.Key.Name, StringComparison.Ordinal);

    private static bool TryPartSource(
        SemanticExpression expression,
        int expectedIndex,
        out SemanticExpression source,
        IReadOnlyDictionary<int, SemanticExpression>? definitions = null)
    {
        source = null!;
        var current = definitions is null
            ? expression
            : SemanticDefinitions.Deref(expression, definitions);
        if (current is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.compound_part",
                Arguments.Length: 2
            } part
            || !SemanticConstants.TryInt64(part.Arguments[1], out var index)
            || index != expectedIndex)
        {
            return false;
        }

        source = part.Arguments[0];
        return true;
    }

    private static SemanticExpression? TryFieldSource(
        ImmutableArray<SemanticExpression> arguments,
        IAbiLayoutClassifier? abi,
        int destination,
        IReadOnlyDictionary<int, SemanticExpression>? definitions,
        IValueTypePartLookup? parts)
    {
        var first = LaneArgument(arguments[0], definitions);
        if (first is not SemanticExpression.Field { Receiver: { } receiver })
        {
            return null;
        }

        var count = HomogeneousCount(receiver.Type, abi);
        if (count <= 1 || count > destination || count > arguments.Length)
        {
            return null;
        }

        // 第 k 个实参得是它的第 k 路：同一颗值的字段换了次序、重复了的（`new Vector3(v.x, v.z, v.z)`）是另一颗值。
        for (var index = 0; index < count; index++)
        {
            if (LaneArgument(arguments[index], definitions) is not SemanticExpression.Field field
                || field.Receiver is null
                || !IsLaneField(field, index, parts)
                || !SameSource(receiver, field.Receiver))
            {
                return null;
            }
        }

        return arguments.Skip(count).All(IsPlaceholderComponent) ? receiver : null;
    }

    private static SemanticExpression LaneArgument(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression>? definitions) =>
        definitions is null
            ? expression
            : SemanticDefinitions.Deref(expression, definitions);

    private static bool SameSource(SemanticExpression left, SemanticExpression right) =>
        (left, right) switch
        {
            (SemanticExpression.Local a, SemanticExpression.Local b) => a.Id == b.Id,
            (SemanticExpression.Parameter a, SemanticExpression.Parameter b) =>
                a.Index == b.Index,
            (SemanticExpression.Field a, SemanticExpression.Field b) =>
                string.Equals(a.Key.Name, b.Key.Name, StringComparison.Ordinal)
                && a.IsStatic == b.IsStatic
                && (a.Receiver is null && b.Receiver is null
                    || a.Receiver is { } leftReceiver
                    && b.Receiver is { } rightReceiver
                    && SameSource(leftReceiver, rightReceiver)),
            _ => false
        };

    public static SemanticExpression? Create(
        TypeConstraint declared,
        IReadOnlyList<SemanticExpression> components,
        EvidenceSet evidence)
    {
        if (TypeKeyOf(declared) is not { } key)
        {
            return null;
        }

        return new SemanticExpression.NewObject(
            key,
            [.. components],
            declared,
            evidence);
    }

    /// <summary>
    /// 按形参把连续浮点分量收成 HFA 构造。无需打包（没有 count&gt;1 的形参）时返回
    /// <c>null</c>，调用方继续用原实参。对不上（缺第一个分量、多出来的不是占位）也返回
    /// <c>null</c>。缺的后续分量按 0 补——源码里的 <c>new T(x, y, 0)</c> 就是这种形状。
    /// </summary>
    /// <param name="isLane">调用方认得出的「标注是整颗、其实只装一条 lane」的寄存器（多处赋值、有一处只给第 0 条 lane 赋值）：不当已打包的整颗收。</param>
    /// <summary>
    /// 识别紧跟在已打包 HFA（例如 <c>position : Vector3</c>）之后的其余 SIMD 分量实参：
    /// 可能是 <c>load.compound_part(position, k)</c>、<c>load.register_lane(position, k)</c>，
    /// 或访问路径折叠后已落成成员读的 <c>position.y</c> / <c>position.z</c>（<see cref="SemanticExpression.Field"/>），
    /// 也可能是装在单次赋值局部（例如 <c>ldp s14, s12, [this, #112]</c> 产生的 <c>v14</c>/<c>v12</c>）里的同类表达式。
    /// </summary>
    internal static bool IsTrailingLaneOf(
        SemanticExpression candidate,
        SemanticExpression whole,
        IReadOnlyDictionary<int, SemanticExpression>? definitions = null)
    {
        if (MatchesDirect(candidate, whole))
        {
            return true;
        }

        if (definitions is null)
        {
            return false;
        }

        var resolvedCandidate = SemanticDefinitions.Deref(candidate, definitions);
        var resolvedWhole = SemanticDefinitions.Deref(whole, definitions);
        return MatchesDirect(resolvedCandidate, whole)
            || MatchesDirect(candidate, resolvedWhole)
            || MatchesDirect(resolvedCandidate, resolvedWhole);

        static bool MatchesDirect(SemanticExpression item, SemanticExpression containerWhole) =>
            item switch
            {
                SemanticExpression.RuntimeIntrinsic { Name: "load.compound_part" or "load.register_lane", Arguments: [var container, ..] } =>
                    SemanticDefinitions.StructurallyEqual(container, containerWhole),
                SemanticExpression.Field { IsStatic: false, Receiver: { } receiver } =>
                    SemanticDefinitions.StructurallyEqual(receiver, containerWhole),
                _ => false
            };
    }

    public static ImmutableArray<SemanticExpression>? TryPackArguments(
        ImmutableArray<SemanticExpression> arguments,
        ImmutableArray<TypeConstraint> parameterTypes,
        IAbiLayoutClassifier? abi,
        EvidenceSet evidence,
        Func<SemanticExpression, bool>? isLane = null,
        IReadOnlyDictionary<int, SemanticExpression>? definitions = null)
    {
        if (abi is null
            || parameterTypes.IsDefaultOrEmpty
            || arguments.IsDefault)
        {
            return null;
        }

        var needsPack = false;
        foreach (var type in parameterTypes)
        {
            if (HomogeneousCount(type, abi) > 1)
            {
                needsPack = true;
                break;
            }
        }

        if (!needsPack)
        {
            return null;
        }

        var used = new bool[arguments.Length];
        var builder = ImmutableArray.CreateBuilder<SemanticExpression>(parameterTypes.Length);
        for (var index = 0; index < parameterTypes.Length; index++)
        {
            var type = parameterTypes[index];
            var count = HomogeneousCount(type, abi);
            var offset = NextUnused(used);
            if (offset < 0)
            {
                return null;
            }

            if (count <= 1)
            {
                builder.Add(arguments[offset]);
                used[offset] = true;
                continue;
            }

            if (TryTakePacked(arguments, used, type, abi, isLane) is { } already)
            {
                builder.Add(already);
                // 形参原样转发：v0 是整颗值，v1、v2 是它的后几条 lane（`load.compound_part(value, k)` 或已折成字段的 `value.y` / `value.z`），
                // 都已经算在这一颗里了（Mirror 的 `GeneratedSyncVarSetter<Vector3>(value, ...)`、Unity `Object.Instantiate<T>(prefab, pos, rot, parent)`）。
                // 按剩余形参至少需要的实参数兜底，避免把源码里显式传出的 `Foo(pos, pos.y)` 误吞掉。
                var remainingParams = parameterTypes.Length - index - 1;
                var remainingUnused = 0;
                for (var u = 0; u < used.Length; u++)
                {
                    if (!used[u])
                    {
                        remainingUnused++;
                    }
                }

                var maxTrailing = Math.Max(0, count - 1);
                var skippedFieldLanes = 0;
                for (var lane = 0; lane < arguments.Length; lane++)
                {
                    if (used[lane])
                    {
                        continue;
                    }

                    var resolvedLane = definitions is null ? arguments[lane] : SemanticDefinitions.Deref(arguments[lane], definitions);
                    var resolvedAlready = definitions is null ? already : SemanticDefinitions.Deref(already, definitions);
                    if (resolvedLane is SemanticExpression.RuntimeIntrinsic { Name: "load.compound_part" or "load.register_lane", Arguments: [var whole, ..] }
                        && (SemanticDefinitions.StructurallyEqual(whole, already)
                            || SemanticDefinitions.StructurallyEqual(whole, resolvedAlready)))
                    {
                        used[lane] = true;
                        remainingUnused--;
                    }
                    else if (skippedFieldLanes < maxTrailing
                        && remainingUnused > remainingParams
                        && IsTrailingLaneOf(arguments[lane], already, definitions))
                    {
                        used[lane] = true;
                        skippedFieldLanes++;
                        remainingUnused--;
                    }
                }

                var extra = Math.Max(0, HomogeneousCount(already.Type, abi) - count);
                for (var skipped = 0; skipped < extra; skipped++)
                {
                    var leftover = NextUnused(used);
                    if (leftover < 0 || !IsPlaceholderComponent(arguments[leftover]))
                    {
                        break;
                    }

                    used[leftover] = true;
                }

                continue;
            }

            var element = ElementType(type, abi, evidence);
            var parts = new SemanticExpression[count];
            for (var component = 0; component < count; component++)
            {
                var next = NextUnused(used);
                if (next >= 0)
                {
                    parts[component] = ReplacePlaceholder(arguments[next], element, evidence);
                    used[next] = true;
                }
                else
                {
                    parts[component] = Zero(element, evidence);
                }
            }

            if (Create(type, parts, evidence) is not { } packed)
            {
                return null;
            }

            builder.Add(packed);
        }

        for (var index = 0; index < arguments.Length; index++)
        {
            if (!used[index] && !IsDroppable(arguments[index]))
            {
                return null;
            }
        }

        return builder.ToImmutable();
    }

    /// <summary>
    /// 已是整颗 HFA 的实参（形参转发）优先于前面的 GPR。静态方法
    /// <c>Foo(Vector3, Vector3, bool, bool, bool)</c> 的调用列表常常是
    /// <c>x0,x1,x2,v0…</c>，从前往后收会把 <c>true/false</c> 收成 <c>1E-45f</c>。
    /// </summary>
    private static SemanticExpression? TryTakePacked(
        ImmutableArray<SemanticExpression> arguments,
        bool[] used,
        TypeConstraint type,
        IAbiLayoutClassifier? abi,
        Func<SemanticExpression, bool>? isLane = null)
    {
        var fallbackIndex = -1;
        for (var index = 0; index < arguments.Length; index++)
        {
            if (used[index] || isLane?.Invoke(arguments[index]) == true)
            {
                continue;
            }

            if (IsPackedValue(arguments[index], type))
            {
                used[index] = true;
                return arguments[index];
            }

            if (fallbackIndex < 0 && IsPackedValue(arguments[index], type, abi))
            {
                fallbackIndex = index;
            }
        }

        if (fallbackIndex >= 0)
        {
            used[fallbackIndex] = true;
            return arguments[fallbackIndex];
        }

        return null;
    }

    private static int NextUnused(bool[] used)
    {
        for (var index = 0; index < used.Length; index++)
        {
            if (!used[index])
            {
                return index;
            }
        }

        return -1;
    }

    /// <summary>
    /// AAPCS64：HFA 返回后改其中一个 SIMD 寄存器，再传给同类型形参。
    /// 已是整颗值时，后面那些不是占位的标量是插入的分量，不是又一个聚合。
    /// 源码形状是 <c>value.lane = s; Foo(value)</c>。
    /// </summary>
    /// <param name="zeroIsValue">
    /// 这几格是按签名从 v 寄存器上取的：寄存器里的常数 0 是调用前刚写的（<c>fmov s3, wzr</c>），和别处实参表里分不清来历的 0 不一样。
    /// </param>
    public static SemanticExpression? TryInsertScalarLanes(
        SemanticExpression aggregate,
        IReadOnlyList<SemanticExpression> lanes,
        TypeConstraint declared,
        IAbiLayoutClassifier? abi,
        EvidenceSet evidence,
        bool zeroIsValue = false)
    {
        var count = HomogeneousCount(declared, abi);
        if (count <= 1 || lanes.Count == 0)
        {
            return null;
        }

        var element = ElementType(declared, abi, evidence);
        var parts = new SemanticExpression[count];
        var inserted = 0;
        for (var index = 0; index < count; index++)
        {
            var lane = index < lanes.Count ? lanes[index] : null;
            if (lane is not null && IsScalarLaneInsert(lane, aggregate, declared, abi))
            {
                parts[index] = ReplacePlaceholder(lane, element, evidence);
                inserted++;
            }
            // 这一格记着是另一次调用的返回值元素（`new Color(c1.r, c2.g, c3.b, 1f)`，c3 的 b 还在 v2 里）：不是这颗值的分量。
            else if (lane is SemanticExpression.Unknown { Reason: var reason }
                && LateHfaReturnElementFolding.Producer(reason) is { } producer
                && (aggregate as SemanticExpression.Local)?.Id != producer)
            {
                parts[index] = lane!;
                inserted++;
            }
            else if (zeroIsValue && index > 0 && lane is SemanticExpression.Constant && SemanticConstants.TryInt64(lane, out var bits) && bits == 0)
            {
                parts[index] = (SemanticExpression.Constant)Zero(element, evidence) with { WrittenToRegister = true };
                inserted++;
            }
            else
            {
                parts[index] = CompoundPart(aggregate, index, element, evidence);
            }
        }

        return inserted == 0 ? null : Create(declared, parts, evidence);
    }

    /// <summary>
    /// 按 AAPCS64 寄存器绑定的 HFA 实参：每个成员各占一个 V 寄存器。第一格已是整颗值（前面的趟收好的、HFA 返回接回的）时，后面几格是
    /// 插入的分量（<see cref="TryInsertScalarLanes"/>）；第一格本身是个浮点标量（字段读、成对读出的一条 lane）时，这几格就是各个成员，
    /// 按顺序收成一次构造——把它当整颗值去插，其余分量会读成「这条 lane 的第 k 条 lane」。与降层给直接调用收 HFA 实参是同一条规则。
    /// 哪一格没有值（Unknown）、或者后面某格就是第一格的分量时，仍按插入的旧路走。
    /// </summary>
    public static SemanticExpression? TryPackRegisterLanes(
        IReadOnlyList<SemanticExpression> lanes,
        TypeConstraint declared,
        IAbiLayoutClassifier? abi,
        EvidenceSet evidence,
        bool zeroIsValue = false)
    {
        if (lanes.Count == 0)
        {
            return null;
        }

        var first = lanes[0];
        if (first.Type is TypeConstraint.Float
            && !IsPackedValue(first, declared, abi)
            && HomogeneousCount(declared, abi) == lanes.Count
            && lanes.All(lane => lane is not SemanticExpression.Unknown && HomogeneousCount(lane.Type, abi) <= 1)
            && !lanes.Skip(1).Any(lane => lane is SemanticExpression.RuntimeIntrinsic { Name: "load.compound_part", Arguments: [var source, ..] }
                && SemanticDefinitions.StructurallyEqual(source, first)))
        {
            var element = ElementType(declared, abi, evidence);
            return Create(declared, [.. lanes.Select(lane => ReplacePlaceholder(lane, element, evidence))], evidence);
        }

        return TryInsertScalarLanes(first, lanes, declared, abi, evidence, zeroIsValue);
    }

    /// <summary>
    /// v0 已被收成整颗 HFA（<c>bounds.center</c>），但 ret 快照里的 v1/v2
    /// 仍是后来改过的标量 lane（<c>center.z - extents.z</c>）。AAPCS64 写
    /// <c>s0</c> 会清掉 q0 高半，后面那些寄存器才是真正的 y/z。
    /// 只在 lane 和这颗值同源（同一接收者上的字段算术）时插入，避免把
    /// 调用后残留的 caller-saved SIMD 写进 <c>inside / magnitude</c>。
    /// </summary>
    public static SemanticExpression? TryReplacePackedReturnLanes(
        SemanticExpression packed,
        IReadOnlyList<SemanticExpression> lanes,
        TypeConstraint declared,
        IAbiLayoutClassifier? abi,
        EvidenceSet evidence,
        IValueTypePartLookup? layout = null)
    {
        if (!IsPackedValue(packed, declared, abi))
        {
            return null;
        }

        var count = HomogeneousCount(declared, abi);
        if (count <= 1 || lanes.Count == 0)
        {
            return null;
        }

        var insert = new SemanticExpression[count];
        var any = false;
        for (var index = 0; index < count && index < lanes.Count; index++)
        {
            var lane = lanes[index];
            if (!IsReplacedPackedLane(lane, packed, index, declared, abi, parts: layout))
            {
                continue;
            }

            insert[index] = lane;
            any = true;
        }

        if (!any)
        {
            return null;
        }

        // 不再走 TryInsertScalarLanes：那里的 IsScalarLaneInsert 会把
        // Type 被 s 寄存器复用标成 HFA 的 fsub 当成非整颗标量而丢掉。
        var element = ElementType(declared, abi, evidence);
        var parts = new SemanticExpression[count];
        for (var index = 0; index < count; index++)
        {
            parts[index] = insert[index] is { } replaced
                ? AsHomogeneousLane(replaced, element)
                : CompoundPart(packed, index, element, evidence);
        }

        return Create(declared, parts, evidence);
    }

    /// <summary>
    /// AAPCS64 的 HFA 返回逐成员放在 s0…s3（d0…d3），不打包在一颗 q 寄存器里。v0 的语义值是整颗 HFA 时，只有其余各寄存器装的
    /// 正是它的那几条 lane（取自它、就是它、或已被调用冲掉无从知晓），整颗返回才成立。有一条装着与它无关的值
    /// （ScreenSpaceOutline.ComputeComposeRect 的提前返回：汇合处 v0 是 Vector4 的 φ，s2 = s3 = 1f 来自另一颗 `fmov v2.2s, #1.0`）
    /// 就按寄存器逐条拼：首条取 v0 的 lane 0，看得出是 v0 自己那条的取 v0 的，其余取寄存器里的值。都看得出时返回 null。
    /// </summary>
    public static SemanticExpression? ComponentwiseReturn(
        SemanticExpression packed,
        IReadOnlyList<SemanticExpression> lanes,
        TypeConstraint declared,
        IAbiLayoutClassifier? abi,
        EvidenceSet evidence,
        IValueTypePartLookup? layout = null)
    {
        var count = HomogeneousCount(declared, abi);
        if (count <= 1
            || lanes.Count < count
            || Enumerable.Range(1, count - 1).All(index =>
                IsPackedReturnLane(lanes[index], packed, index, layout)
                || IsReplacedPackedLane(lanes[index], packed, index, declared, abi, parts: layout)))
        {
            return null;
        }

        var element = ElementType(declared, abi, evidence);
        var parts = new SemanticExpression[count];
        parts[0] = CompoundPart(packed, 0, element, evidence);
        for (var index = 1; index < count; index++)
        {
            parts[index] = IsPackedReturnLane(lanes[index], packed, index, layout)
                ? CompoundPart(packed, index, element, evidence)
                : AsHomogeneousLane(lanes[index], element);
        }

        return Create(declared, parts, evidence);
    }

    private static bool IsPackedReturnLane(SemanticExpression lane, SemanticExpression packed, int index, IValueTypePartLookup? parts) =>
        lane is SemanticExpression.Unknown
        || SameSource(lane, packed)
        || lane.Equals(packed)
        || IsLaneOf(lane, packed, index, parts)
        || IsIdentityFloatOffset(lane, packed, index);

    private static bool HasReplacedPackedLane(
        SemanticExpression.NewObject created,
        SemanticExpression packed,
        IAbiLayoutClassifier? abi,
        IReadOnlyDictionary<int, SemanticExpression>? definitions,
        IValueTypePartLookup? parts,
        IReadOnlyDictionary<int, List<SemanticExpression>>? localValues = null)
    {
        for (var index = 1; index < created.Arguments.Length; index++)
        {
            if (IsReplacedPackedLane(
                    created.Arguments[index],
                    packed,
                    index,
                    created.Type,
                    abi,
                    definitions,
                    parts,
                    localValues))
            {
                return true;
            }
        }

        return false;
    }

    private static bool IsReplacedPackedLane(
        SemanticExpression lane,
        SemanticExpression packed,
        int index,
        TypeConstraint declared,
        IAbiLayoutClassifier? abi,
        IReadOnlyDictionary<int, SemanticExpression>? definitions = null,
        IValueTypePartLookup? parts = null,
        IReadOnlyDictionary<int, List<SemanticExpression>>? localValues = null)
    {
        // xy 在 v.2s、z 在下一颗 s 寄存器时，z 先落到局部再送进构造。
        // 不顺着定义看，会把这条标量加减当成底座 lane 2 丢掉。
        if (index >= 2 && definitions is not null)
        {
            lane = SemanticDefinitions.Deref(lane, definitions);
        }

        if (IsPlaceholderComponent(lane)
            || SameSource(lane, packed)
            || lane.Equals(packed)
            || lane is SemanticExpression.Unknown)
        {
            return false;
        }

        // s 寄存器复用会把 fsub 的 Type 标成 Vector3。算术不是整颗 HFA。
        if (lane is not (SemanticExpression.Binary or SemanticExpression.Unary)
            && IsPackedValue(lane, declared, abi))
        {
            return false;
        }

        if (IsLaneOf(lane, packed, index, parts)
            || TryPartSource(lane, index, out var from) && SameSource(from, packed))
        {
            return false;
        }

        if (IsIdentityFloatOffset(lane, packed, index))
        {
            return false;
        }

        // 汇合出来的局部（v9 一臂是 `found ? bestY : desiredPos.y`、另一臂是 `desiredPos.y`）：只要有一处赋的不是残渣
        // （占位、未定义、这颗值同号的那一路），这一路就被改过。按「首实参已是整颗值」收回会丢掉那条路上的改写
        // （GameCamera.PushOutOfColliders 的 `if (found) desiredPos.y = bestY; return desiredPos;` 只剩下 `return desiredPos`）。
        if (lane is SemanticExpression.Local local
            && localValues is not null
            && localValues.TryGetValue(local.Id, out var assigned)
            && assigned.Any(value => !IsResidueLane(value, packed, index, [local.Id], localValues)))
        {
            return true;
        }

        var arithmetic = lane is SemanticExpression.Binary or SemanticExpression.Unary;
        // xy 在 v.2s 里、z 在下一颗 s 寄存器：z 的加减和这颗 2 路值不是同一基址。
        // 丢掉它会把 Vector3 的 z 收成底座里没写过的 lane。AAPCS64，2020–6000 都这样拆。
        if (arithmetic
            && index >= 2
            && (lane.Type is TypeConstraint.Float
                || lane is SemanticExpression.Binary { Operator: "+f" or "-f" or "*f" or "/f" or "+" or "-" or "*" or "/" }))
        {
            return true;
        }

        return (arithmetic || IsScalarLaneInsert(lane, packed, declared, abi))
            && SharesPackedSource(lane, packed, definitions);
    }

    /// <summary>
    /// 这一路的赋值是不是 ABI 残渣：占位 / 未定义、这颗值本身或它同号的那一路；局部顺着它的每一处赋值看（没有赋值的局部是 live-in，也是残渣）。
    /// </summary>
    private static bool IsResidueLane(
        SemanticExpression value,
        SemanticExpression packed,
        int index,
        HashSet<int> visited,
        IReadOnlyDictionary<int, List<SemanticExpression>>? localValues) =>
        IsPlaceholderComponent(value)
        || value is SemanticExpression.Unknown
        || SameSource(value, packed)
        || value.Equals(packed)
        || TryPartSource(value, index, out var from) && SameSource(from, packed)
        || value is SemanticExpression.Field { Receiver: { } receiver, Key.Name: var name } && IsLaneName(name, index) && SameSource(receiver, packed)
        || value is SemanticExpression.Local { Id: var id }
            && (!visited.Add(id)
                || localValues?.TryGetValue(id, out var nested) != true
                || nested.All(inner => IsResidueLane(inner, packed, index, visited, localValues)));

    private static Dictionary<int, List<SemanticExpression>> CollectLocalValues(SemanticMethod method)
    {
        var values = new Dictionary<int, List<SemanticExpression>>();
        foreach (var assign in method.Blocks.SelectMany(block => block.Statements).OfType<SemanticStatement.Assign>())
        {
            if (assign.Target is SemanticExpression.Local { Id: var id })
            {
                if (!values.TryGetValue(id, out var list))
                {
                    values[id] = list = [];
                }

                list.Add(assign.Value);
            }
        }

        return values;
    }

    private static bool IsIdentityFloatOffset(
        SemanticExpression lane,
        SemanticExpression packed,
        int index)
    {
        if (lane is not SemanticExpression.Binary { Operator: "+" or "+f" or "-" or "-f" } binary
            || !IsPlaceholderComponent(binary.Right) && !IsPlaceholderComponent(binary.Left))
        {
            return false;
        }

        var kept = IsPlaceholderComponent(binary.Right) ? binary.Left : binary.Right;
        return SameSource(kept, packed)
            || TryPartSource(kept, index, out var from) && SameSource(from, packed);
    }

    private static bool SharesPackedSource(
        SemanticExpression lane,
        SemanticExpression packed,
        IReadOnlyDictionary<int, SemanticExpression>? definitions)
    {
        var root = PeelPackedRoot(packed);
        if (MentionsSource(lane, packed) || MentionsSource(lane, root))
        {
            return true;
        }

        // 降层时字段还没折好：v0 是 load.compound_part(token, 0)，
        // v2 是 load.unknown(same, 8) - load.unknown(same, 20)。比的是同一基址。
        // load.compound(bounds) 赋给局部之后，另一路字段仍写在原形参上，
        // 局部和形参是同一颗值。
        var packedBase = LoadBase(packed, definitions);
        return packedBase is not null && MentionsLoadBase(lane, packedBase, definitions);
    }

    private static SemanticExpression? LoadBase(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression>? definitions)
    {
        var current = PeelPackedRoot(expression);
        var seen = new HashSet<int>();
        for (var depth = 0; depth < 8; depth++)
        {
            if (current is SemanticExpression.Local local
                && seen.Add(local.Id)
                && definitions is not null
                && definitions.TryGetValue(local.Id, out var defined))
            {
                current = PeelPackedRoot(defined);
                continue;
            }

            if (current is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.compound" or "load.compound_part" or "load.unknown",
                    Arguments: [var address, ..]
                })
            {
                current = address;
                continue;
            }

            break;
        }

        return current is SemanticExpression.Parameter
            or SemanticExpression.Local
            or SemanticExpression.Field
            ? current
            : current is SemanticExpression.RuntimeIntrinsic ? current : null;
    }

    private static bool MentionsLoadBase(
        SemanticExpression expression,
        SemanticExpression loadBase,
        IReadOnlyDictionary<int, SemanticExpression>? definitions,
        HashSet<int>? visiting = null,
        int depth = 0)
    {
        if (depth > 64)
        {
            return false;
        }

        visiting ??= [];
        if (expression is SemanticExpression.Local local && !visiting.Add(local.Id))
        {
            return MentionsSource(expression, loadBase);
        }

        return MentionsSource(expression, loadBase)
            || (LoadBase(expression, definitions) is { } inner && SameSource(inner, loadBase))
            || expression switch
            {
                SemanticExpression.Binary binary =>
                    MentionsLoadBase(binary.Left, loadBase, definitions, visiting, depth + 1)
                    || MentionsLoadBase(binary.Right, loadBase, definitions, visiting, depth + 1),
                SemanticExpression.Unary unary =>
                    MentionsLoadBase(unary.Operand, loadBase, definitions, visiting, depth + 1),
                SemanticExpression.RuntimeIntrinsic intrinsic =>
                    intrinsic.Arguments.Any(argument =>
                        MentionsLoadBase(argument, loadBase, definitions, visiting, depth + 1)),
                SemanticExpression.Field { Receiver: { } receiver } =>
                    MentionsLoadBase(receiver, loadBase, definitions, visiting, depth + 1),
                SemanticExpression.Call { Receiver: { } receiver } =>
                    MentionsLoadBase(receiver, loadBase, definitions, visiting, depth + 1),
                _ => false
            };
    }

    private static SemanticExpression PeelPackedRoot(SemanticExpression packed) =>
        packed switch
        {
            SemanticExpression.Field { Receiver: { } receiver } => receiver,
            SemanticExpression.Call { Receiver: { } receiver } => receiver,
            SemanticExpression.Binary { Operator: "+" or "+f" or "-" or "-f", Left: var left, Right: var right }
                when IsPlaceholderComponent(right) => PeelPackedRoot(left),
            SemanticExpression.Binary { Operator: "+" or "+f" or "-" or "-f", Left: var left, Right: var right }
                when IsPlaceholderComponent(left) => PeelPackedRoot(right),
            _ => packed
        };

    private static bool MentionsSource(SemanticExpression expression, SemanticExpression source)
    {
        if (SameSource(expression, source) || expression.Equals(source))
        {
            return true;
        }

        return expression switch
        {
            SemanticExpression.Field { Receiver: { } receiver } => MentionsSource(receiver, source),
            SemanticExpression.Call { Receiver: { } receiver } call =>
                MentionsSource(receiver, source)
                || call.Arguments.Any(argument => MentionsSource(argument, source)),
            SemanticExpression.Binary binary =>
                MentionsSource(binary.Left, source) || MentionsSource(binary.Right, source),
            SemanticExpression.Unary unary => MentionsSource(unary.Operand, source),
            SemanticExpression.RuntimeIntrinsic intrinsic =>
                intrinsic.Arguments.Any(argument => MentionsSource(argument, source)),
            _ => false
        };
    }

    /// <summary>
    /// 参数/局部/非零浮点才是「改了这一 lane」。常数 0 和 Unknown 是 ABI 残渣，
    /// 不能当成 <c>position.z = 0</c>——真的写 0 会从形参来，不会是裸立即数占位。
    /// </summary>
    public static bool IsScalarLaneInsert(
        SemanticExpression lane,
        SemanticExpression aggregate,
        TypeConstraint declared,
        IAbiLayoutClassifier? abi)
    {
        if (SameSource(lane, aggregate)
            || lane is not (SemanticExpression.Binary or SemanticExpression.Unary)
                && IsPackedValue(lane, declared, abi))
        {
            return false;
        }

        if (lane is SemanticExpression.Unknown)
        {
            return false;
        }

        // s 寄存器复用会把 fadd/fsub 的 Type 标成 Vector3。算术仍是这一 lane。
        if (lane is SemanticExpression.Binary or SemanticExpression.Unary)
        {
            return true;
        }

        if (lane is SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.compound_part",
                Arguments: [var source, _]
            }
            && SameSource(source, aggregate))
        {
            return false;
        }

        if (lane is SemanticExpression.Parameter or SemanticExpression.Local or SemanticExpression.Field)
        {
            return true;
        }

        // 不是常数、不是占位、也不是这颗值自己的分量：寄存器里是读来或算来的真值。类型未定也一样（`ldp s0, s1, [x19, #0x18]` 成对读出的分量
        // 这时类型还是 Unknown），当成占位会被换成这颗值的分量（g1 ChairObject：闭包里 baseRot 的 x、y 换成了前面 Internal_ToEulerRad 的弧度结果）。
        if (lane is not SemanticExpression.Constant)
        {
            return true;
        }

        // 寄存器里按位写进去的浮点常量（`mov w8, #0x446f0000; fmov s1, w8` 是 956f）：SSA 常量带的是位串，类型是浮点。
        // 那是调用前真写过这一 lane，不是占位（ViewKKOK2 的 `sizeDelta = new Vector2(sizeDelta.x, 956f)` 曾丢了 y）。
        if (lane is SemanticExpression.Constant { Type: TypeConstraint.Float, Value: not (float or double) })
        {
            return true;
        }

        return lane is SemanticExpression.Constant { Value: float or double } constant
            && (constant.WrittenToRegister || !IsPlaceholderComponent(constant));
    }

    public static SemanticExpression ReplacePlaceholder(
        SemanticExpression expression,
        TypeConstraint elementType,
        EvidenceSet evidence) =>
        expression is SemanticExpression.Unknown
            ? Zero(elementType, evidence)
            : AsHomogeneousLane(expression, elementType);

    private static SemanticExpression AsHomogeneousLane(
        SemanticExpression expression,
        TypeConstraint elementType) =>
        expression switch
        {
            SemanticExpression.Binary binary => binary with { Type = elementType },
            SemanticExpression.Unary unary => unary with { Type = elementType },
            _ => expression
        };

    private static bool IsDroppable(SemanticExpression expression) =>
        expression is SemanticExpression.Unknown;

    private static TypeKey? TypeKeyOf(TypeConstraint type) => type switch
    {
        TypeConstraint.ManagedValue { Type: { } key } => key,
        TypeConstraint.ManagedReference { Type: { } key } => key,
        _ => null
    };
}
