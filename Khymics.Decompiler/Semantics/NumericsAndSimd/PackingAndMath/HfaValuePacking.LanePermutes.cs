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

    private static int? LaneIndex(
        SemanticExpression.Field field,
        IValueTypePartLookup? parts)
    {
        if (parts is not null)
        {
            for (var index = 0; index < 8; index++)
            {
                if (parts.FindInstanceFieldByLayoutIndex(field.Key.DeclaringType, index) is { } bound
                    && string.Equals(bound.Key.Name, field.Key.Name, StringComparison.Ordinal))
                {
                    return index;
                }
            }
        }

        return field.Key.Name switch
        {
            "x" or "r" => 0,
            "y" or "g" => 1,
            "z" or "b" => 2,
            "w" or "a" => 3,
            _ => null
        };
    }

    private static SemanticExpression RewriteCall(
        SemanticExpression.Call call,
        IAbiLayoutClassifier? abi,
        IReadOnlyDictionary<int, TypeConstraint> locals,
        IValueTypePartLookup? parts,
        IReadOnlyDictionary<int, SemanticExpression>? definitions,
        TypeConstraint? expected,
        ConstructedState state,
        int rewriteDepth)
    {
        var receiver = call.Receiver is { } value
            ? Rewrite(value, abi, locals, state, parts: parts, definitions: definitions, rewriteDepth: rewriteDepth)
            : null;
        var packed = expected ?? call.Type;
        var argumentTypes = !HasFloatMathSignature(call, abi)
            ? call.ParameterTypes
            : call.DisplayName == "Pow" && HomogeneousCount(packed, abi) > 1
            ? PowArgumentTypes(call, packed)
            : IsLaneWiseFloat(call) && HomogeneousCount(packed, abi) > 1
            ? LaneWiseArgumentTypes(call, packed)
            : IsLaneWiseFloat(call) || IsScalarMathF(call) || call.DisplayName == "Pow"
            ? ImmutableArray.CreateRange(
                Enumerable.Repeat(
                    (TypeConstraint)new TypeConstraint.Float(32, call.Evidence),
                    call.Arguments.Length))
            : call.ParameterTypes;
        var arguments = RewriteAll(
            call.Arguments,
            abi,
            locals,
            state,
            argumentTypes,
            parts,
            definitions,
            rewriteDepth);
        var next = ReferenceEquals(receiver, call.Receiver) && arguments == call.Arguments
            ? call
            : call with { Receiver = receiver, Arguments = arguments };
        if (IsLaneWiseFloat(next)
            && !next.Arguments.IsDefaultOrEmpty
            && HomogeneousCount(TypeOf(next.Arguments[0], locals), abi) > 1)
        {
            next = next with { Type = TypeOf(next.Arguments[0], locals) };
        }

        return RetypeScalarMathF(next, locals);
    }

    /// <summary>
    /// <c>MathF.Abs</c> / <c>Max</c> 的结果跟着操作数走。fabs 写进 q 寄存器会被抬成
    /// float128，源码里仍是 float。
    /// </summary>
    private static TypeConstraint? ScalarMathFType(
        SemanticExpression expression,
        IReadOnlyDictionary<int, TypeConstraint> locals) =>
        expression is SemanticExpression.Call call
        && IsScalarMathF(call)
        && !call.Arguments.IsDefaultOrEmpty
        && call.Arguments.All(argument => IsScalarFloat32(argument, locals))
            ? new TypeConstraint.Float(32, call.Evidence)
            : null;

    private static SemanticExpression RetypeScalarMathF(
        SemanticExpression.Call call,
        IReadOnlyDictionary<int, TypeConstraint> locals)
    {
        if (ScalarMathFType(call, locals) is not { } type
            || TypeConstraintShape.Same(type, call.Type))
        {
            return call;
        }

        return call with { Type = type };
    }

    /// <summary>
    /// 按名字认的逐 lane float 数学（Pow / Abs / Max …）只管没有签名、或形参都是 float32 / float 同构聚合的调用：声明了别的形参的
    /// 同名方法（<c>BigInteger.Pow(BigInteger, int)</c>）按声明走——整颗非 HFA 值类型实参当 float 改写就只剩第 0 格
    /// （g2 Extensions.ToBigInteger 写成了 <c>Pow(((BigInteger)10)._sign, exponent)</c>）。
    /// </summary>
    private static bool HasFloatMathSignature(SemanticExpression.Call call, IAbiLayoutClassifier? abi) =>
        call.ParameterTypes.IsDefaultOrEmpty
        || call.ParameterTypes.All(type => type is TypeConstraint.Float { Width: 32 } || HomogeneousCount(type, abi) > 1);

    private static bool IsScalarMathF(SemanticExpression.Call call) =>
        call.Method?.DeclaringType.Name == "MathF"
        && call.DisplayName is "Abs" or "Max" or "Min";

    private static bool IsLaneWiseFloat(SemanticExpression.Call call) =>
        call.DisplayName is "Abs" or "Max" or "Min" or "Clamp" or "Clamp01" or "Exp2"
        // smax/smin 收成的 Math.Max(int, int) 不是逐 lane 的 float。
        && call.Type is not TypeConstraint.Integer;

    /// <summary>
    /// <c>Pow(2, v)</c> 的底是标量，指数才是整颗 HFA。
    /// </summary>
    private static ImmutableArray<TypeConstraint> PowArgumentTypes(
        SemanticExpression.Call call,
        TypeConstraint packed)
    {
        if (call.Arguments.IsDefaultOrEmpty)
        {
            return [];
        }

        var types = new TypeConstraint[call.Arguments.Length];
        var scalar = new TypeConstraint.Float(32, call.Evidence);
        for (var index = 0; index < types.Length; index++)
        {
            types[index] = scalar;
        }

        if (types.Length >= 2)
        {
            types[1] = packed;
        }

        return [.. types];
    }

    /// <summary>
    /// 逐 lane 的 Min/Max/Clamp 作用在 HFA 上时，被夹的那个值仍是整颗聚合，
    /// 界才是标量。按 float 去改写会把 insert nest 的期望类型丢掉。
    /// </summary>
    private static ImmutableArray<TypeConstraint> LaneWiseArgumentTypes(
        SemanticExpression.Call call,
        TypeConstraint packed)
    {
        if (call.Arguments.IsDefaultOrEmpty)
        {
            return [];
        }

        var types = new TypeConstraint[call.Arguments.Length];
        types[0] = packed;
        var scalar = new TypeConstraint.Float(32, call.Evidence);
        for (var index = 1; index < types.Length; index++)
        {
            types[index] = scalar;
        }

        return [.. types];
    }

    private static SemanticExpression RewriteIntrinsic(
        SemanticExpression.RuntimeIntrinsic intrinsic,
        IAbiLayoutClassifier? abi,
        IReadOnlyDictionary<int, TypeConstraint> locals,
        TypeConstraint? expected,
        IValueTypePartLookup? parts,
        IReadOnlyDictionary<int, SemanticExpression>? definitions,
        ConstructedState state,
        int rewriteDepth)
    {
        if (TryPeelInsertedPart(intrinsic, abi, locals, expected, parts, definitions, state, rewriteDepth) is { } insertedPart)
        {
            return insertedPart;
        }

        if (TryPeelPermutePart(intrinsic, abi, locals, expected, parts, definitions, state, rewriteDepth) is { } permutedPart)
        {
            return permutedPart;
        }

        if (TryPeelExtPart(intrinsic, abi, locals, expected, parts, definitions) is { } extPart)
        {
            return extPart;
        }

        if (TryFoldCompleteInsertNest(intrinsic, abi, locals, parts, definitions, expected, state, rewriteDepth) is { } nest)
        {
            return nest;
        }

        if (TryPeelScalarSplatPart(intrinsic, locals, abi, definitions) is { } splat)
        {
            return Rewrite(splat, abi, locals, state, expected, parts, definitions, rewriteDepth);
        }

        var armExpected = SelectArmExpected(intrinsic, expected, abi);
        // fcsel 降成的 cselect 与 φ 选择是同一种选择：标量浮点的选择只读两臂的首 lane（bdg BrickModel.AddMonster 的 `IsMove == 0 ? vector2 : num10`）。
        var arguments = intrinsic.Name is "ssa.select" or "cselect" && intrinsic.Arguments.Length >= 3
            ? RewriteSelectArguments(intrinsic.Arguments, abi, locals, armExpected, parts, definitions, state, rewriteDepth)
            : RewriteAll(intrinsic.Arguments, abi, locals, state, parts: parts, definitions: definitions, rewriteDepth: rewriteDepth);
        var next = arguments == intrinsic.Arguments
            ? intrinsic
            : intrinsic with { Arguments = arguments };
        if (TryFoldLaneInsert(next, abi, locals, expected, definitions) is { } inserted)
        {
            return inserted;
        }

        if (TryPackedLane(next, abi, locals, expected, parts, definitions) is { } lane)
        {
            return lane;
        }

        return FloatSelectType(next, value => TypeOf(value, locals)) is { } floatType
            && !TypeConstraintShape.Same(floatType, next.Type)
            ? next with { Type = floatType }
            : next;
    }

    /// <summary>
    /// <c>mov vd.s[i], vn</c> 降成 <c>insert.compound_part</c> 之后，按 ABI 的 HFA
    /// 槽数收成一次构造：改的是那一 lane，其余仍从原聚合读。
    ///
    /// NEON 连续 <c>mov</c> 会叠成嵌套 insert，底座常是标量/f128（count=1）。
    /// 这时按各 lane <b>最后一次写入</b>收：
    /// <c>insert(insert(insert(insert(v,0,a),1,b),0,c),1,d)</c> 就是 <c>(c, d)</c>。
    /// 聚合类型从分量字段的声明类型推断，不钉类型名。
    /// </summary>
    private static SemanticExpression? TryFoldLaneInsert(
        SemanticExpression.RuntimeIntrinsic intrinsic,
        IAbiLayoutClassifier? abi,
        IReadOnlyDictionary<int, TypeConstraint> locals,
        TypeConstraint? expected,
        IReadOnlyDictionary<int, SemanticExpression>? definitions)
    {
        if (intrinsic is not
            {
                Name: "insert.compound_part",
                Arguments: [var aggregate, var lane, var value]
            }
            || !SemanticConstants.TryInt64(lane, out var index)
            || index < 0)
        {
            return null;
        }

        var declared = expected is TypeConstraint.ManagedValue
            ? expected
            : TypeOf(aggregate, locals);
        var count = HomogeneousCount(declared, abi);
        if (count <= 1 || index >= count)
        {
            return null;
        }

        var lanes = new SemanticExpression[count];
        lanes[index] = value;
        return TryInsertScalarLanes(aggregate, lanes, declared, abi, intrinsic.Evidence);
    }

    /// <summary>
    /// 先收整串嵌套 insert，再改写各 lane。否则内层 insert 会先被收成
    /// <c>new T(a/s, b/s)</c>，外层只看见半截。
    /// </summary>
    private static SemanticExpression? TryFoldCompleteInsertNest(
        SemanticExpression.RuntimeIntrinsic intrinsic,
        IAbiLayoutClassifier? abi,
        IReadOnlyDictionary<int, TypeConstraint> locals,
        IValueTypePartLookup? parts,
        IReadOnlyDictionary<int, SemanticExpression>? definitions,
        TypeConstraint? expected,
        ConstructedState state,
        int rewriteDepth)
    {
        if (intrinsic.Name != "insert.compound_part")
        {
            return null;
        }

        var written = new Dictionary<long, SemanticExpression>();
        var seed = CollectInsertedLanes(intrinsic, written);
        var integerVector = (intrinsic.Type is TypeConstraint.Integer || written.Values.Any(IsIntegerBitwiseOrShift))
            && !IsHomogeneousConstraint(expected, abi);
        if (integerVector)
        {
            return null;
        }
        var inferred = InferHomogeneousType(written, abi, definitions, intrinsic.Evidence)
            ?? InferHomogeneousFromSeed(seed, abi, locals, definitions)
            ?? (intrinsic.AccessWidth <= 4 ? InferPairFromWrittenLanes(written, locals, intrinsic.Evidence) : null);
        // Color 字段会把 4-lane HFA 推断出来，但只写了 xy 时真正的返回/赋值
        // 往往是 Vector3。两路 float 也会先被收成 Vector2。槽数对不上就听调用约定。
        if (IsHomogeneousConstraint(expected, abi)
            && (inferred is null
                || HomogeneousCount(inferred, abi) > written.Count
                || HomogeneousCount(inferred, abi) < HomogeneousCount(expected, abi)))
        {
            inferred = expected;
        }

        if (TrySplatInsertNest(written, seed) is { } splat
            && !IsHomogeneousConstraint(expected, abi))
        {
            return Rewrite(splat, abi, locals, state, expected, parts, definitions, rewriteDepth);
        }

        // 种子停在旁边那颗枚举 / 期望是标量时，嵌套 insert 的最后写入是 float
        // 分量式（常见 x²、y²）。源码是一次标量和，不是再拼一颗 HFA。
        if (TrySumInsertedFloatLanes(written, seed, inferred, expected, abi, locals) is { } summed)
        {
            return Rewrite(summed, abi, locals, state, expected, parts, definitions, rewriteDepth);
        }

        if (written.Count < 1 || inferred is null)
        {
            return null;
        }

        var count = HomogeneousCount(inferred, abi);
        if (count <= 1)
        {
            return null;
        }

        // 若插入链显式写入了超出目标 HFA 分量数的更高 lane（例如 Vector3 上写了 lane 3 承载相邻字段 lowerBoneForwardAxis.x）
        // 且方法里存在对该高 lane 的活跃 `load.compound_part(..., k)` 读，绝不能提前丢弃高 lane；留待 ResolveLeftoverLaneReads 拆分后再打包。
        if (written.Keys.Any(index => index >= count && state.LaneUses.HasLiveLane(index)))
        {
            return null;
        }

        var element = ElementType(inferred, abi, intrinsic.Evidence);
        // 插入链带着显式 lane 宽度（例如 `.2d` 64 位 lane 的 AccessWidth = 8）：元素宽与目标 HFA 的分量宽必须一致，
        // 绝不能把两条 64 位 double lane 塞进 32 位 float 的 Vector2 / Vector4。
        if (intrinsic.AccessWidth > 0
            && element is TypeConstraint.Float { Width: var elementBits }
            && elementBits != intrinsic.AccessWidth * 8)
        {
            return null;
        }
        var rewritten = new Dictionary<long, SemanticExpression>(count);
        foreach (var (index, value) in written)
        {
            if (index >= 0 && index < count)
            {
                rewritten[index] = Rewrite(value, abi, locals, state, element, parts, definitions, rewriteDepth);
            }
        }

        if (rewritten.Count == 0)
        {
            return null;
        }

        FillMissingInsertLanes(
            rewritten,
            seed,
            count,
            inferred,
            abi,
            locals,
            element,
            intrinsic.Evidence,
            definitions);
        if (CreateFromLastWrites(inferred, rewritten, count, intrinsic.Evidence)
            is not SemanticExpression.NewObject packed)
        {
            return null;
        }

        return SimplifyConstructed(packed, abi, definitions, parts, state);
    }

    /// <summary>
    /// 最后写入全是 float、又拼不成完整 HFA（种子是枚举，或槽数对不上）时，
    /// 这次 insert 在源码里是标量和：<c>x*x + y*y</c>。
    /// </summary>
    private static SemanticExpression? TrySumInsertedFloatLanes(
        IReadOnlyDictionary<long, SemanticExpression> written,
        SemanticExpression seed,
        TypeConstraint? inferred,
        TypeConstraint? expected,
        IAbiLayoutClassifier? abi,
        IReadOnlyDictionary<int, TypeConstraint> locals)
    {
        if (written.Count < 2
            || written.Values.Any(value => !IsFloatConstraint(TypeOf(value, locals))
                && value.Type is not TypeConstraint.Float
                && value is not SemanticExpression.Binary { Operator: "*" or "*f" }))
        {
            return null;
        }

        var seedIsMisbound = TypeOf(seed, locals) is TypeConstraint.Enum
            || (TypeOf(seed, locals) is TypeConstraint.ManagedValue { Type: { } key }
                && !IsNullableKey(key)
                && HomogeneousCount(TypeOf(seed, locals), abi) <= 1);
        var inferredCount = inferred is null ? 0 : HomogeneousCount(inferred, abi);
        // f128 是打包 SIMD，不是水平加。zip1 的第二操作数常是 insert(y, z)。
        // 两路平方（magnitude / faddp）无论期望宽窄都是标量和。
        var expectedScalar = AllSquaredLanes(written)
            || expected is TypeConstraint.Float { Width: <= 64 }
            || expected is TypeConstraint.Integer or TypeConstraint.Enum;
        if (!expectedScalar || (!seedIsMisbound && inferredCount == written.Count))
        {
            return null;
        }

        SemanticExpression? sum = null;
        foreach (var lane in written.OrderBy(entry => entry.Key))
        {
            sum = sum is null
                ? lane.Value
                : new SemanticExpression.Binary(
                    "+",
                    sum,
                    lane.Value,
                    lane.Value.Type is TypeConstraint.Float
                        ? lane.Value.Type
                        : new TypeConstraint.Float(32, lane.Value.Evidence),
                    lane.Value.Evidence);
        }

        return sum;
    }

    private static bool AllSquaredLanes(IReadOnlyDictionary<long, SemanticExpression> written)
    {
        if (written.Count < 2)
        {
            return false;
        }

        foreach (var value in written.Values)
        {
            if (value is not SemanticExpression.Binary
                {
                    Operator: "*" or "*f",
                    Left: var left,
                    Right: var right
                }
                || !SameLaneValue(left, right))
            {
                return false;
            }
        }

        return true;
    }

    /// <summary>
    /// 写满两个 float lane 又拼不成 Vector3 时，这是 2s 寄存器里的一对分量
    /// （<c>Vector2</c> / Vector3 的 yz / lerp 的 xy）。按 2 元 HFA 收，
    /// 不要 leftover insert，也不要收成标量和。
    /// </summary>
    private static TypeConstraint? InferPairFromWrittenLanes(
        IReadOnlyDictionary<long, SemanticExpression> written,
        IReadOnlyDictionary<int, TypeConstraint> locals,
        EvidenceSet evidence)
    {
        if (written.Count != 2
            || !written.ContainsKey(0)
            || !written.ContainsKey(1)
            || written.Values.Any(value =>
                IsIntegerBitwiseOrShift(value)
                || (!IsFloatConstraint(TypeOf(value, locals))
                    && value.Type is not TypeConstraint.Float)
                || TypeOf(value, locals) is TypeConstraint.Float { Width: > 32 }
                || value.Type is TypeConstraint.Float { Width: > 32 }))
        {
            return null;
        }

        var key = PairTypeFromLanes(written) ?? WellKnownVector2;
        return new TypeConstraint.ManagedValue(key, evidence);
    }

    private static TypeKey? PairTypeFromLanes(
        IReadOnlyDictionary<long, SemanticExpression> written)
    {
        foreach (var value in written.Values)
        {
            if (TryFieldDeclaringType(value) is { } owner
                && owner.Name is "Vector2" or "Vector3" or "Vector4")
            {
                return new TypeKey(owner.Assembly, owner.Namespace, "Vector2");
            }
        }

        return null;
    }

    private static TypeKey? TryFieldDeclaringType(SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.Field { Key.DeclaringType: { } owner } => owner,
            SemanticExpression.Binary binary =>
                TryFieldDeclaringType(binary.Left) ?? TryFieldDeclaringType(binary.Right),
            SemanticExpression.Unary unary => TryFieldDeclaringType(unary.Operand),
            SemanticExpression.RuntimeIntrinsic { Arguments: { Length: > 0 } arguments } =>
                arguments.Select(TryFieldDeclaringType).FirstOrDefault(key => key is not null),
            _ => null
        };

    /// <summary>
    /// NEON 把同一个标量 <c>dup</c> 进全部 lane 再写回：仅当从 0 起连续覆盖全部有效 lane、
    /// 且底层种子没有被保留的活 lane（种子为常量 0 或全部 4 路均已覆写）时，才收成标量；
    /// 绝不可把 <c>insert(insert(new Vector2(z, x), 2, y), 3, y)</c> 错收成标量 <c>y</c> 而抹掉 lane 0/1。
    /// </summary>
    private static SemanticExpression? TrySplatInsertNest(
        IReadOnlyDictionary<long, SemanticExpression> written,
        SemanticExpression seed)
    {
        if (written.Count < 2)
        {
            return null;
        }

        for (long lane = 0; lane < written.Count; lane++)
        {
            if (!written.ContainsKey(lane))
            {
                return null;
            }
        }

        var seedCoveredByLane0 = seed is SemanticExpression.Constant c
            && ((SemanticConstants.TryInt64(c, out var iv) && iv == 0)
                || c.Value is float
                || (c.Value is double dv && dv == 0.0))
            || seed.Type is TypeConstraint.Float { Width: <= 32 };
        if (!seedCoveredByLane0 && written.Count < 4)
        {
            return null;
        }

        SemanticExpression? first = null;
        foreach (var value in written.Values)
        {
            if (first is null)
            {
                first = value;
                continue;
            }

            if (!SameLaneValue(first, value))
            {
                return null;
            }
        }

        return first;
    }

    private static bool SameLaneValue(SemanticExpression left, SemanticExpression right) =>
        (left, right) switch
        {
            _ when left.Equals(right) => true,
            (SemanticExpression.Local first, SemanticExpression.Local second) =>
                first.Id == second.Id,
            (SemanticExpression.Parameter first, SemanticExpression.Parameter second) =>
                first.Index == second.Index,
            (SemanticExpression.Field first, SemanticExpression.Field second) =>
                first.Key.Name == second.Key.Name
                && first.IsStatic == second.IsStatic
                && ((first.Receiver is null && second.Receiver is null)
                    || (first.Receiver is { } leftReceiver
                        && second.Receiver is { } rightReceiver
                        && SameLaneValue(leftReceiver, rightReceiver))),
            (SemanticExpression.Binary first, SemanticExpression.Binary second) =>
                first.Operator == second.Operator
                && SameLaneValue(first.Left, second.Left)
                && SameLaneValue(first.Right, second.Right),
            (SemanticExpression.Unary first, SemanticExpression.Unary second) =>
                first.Operator == second.Operator
                && SameLaneValue(first.Operand, second.Operand),
            (SemanticExpression.Constant first, SemanticExpression.Constant second) =>
                Equals(first.Value, second.Value),
            (SemanticExpression.Call first, SemanticExpression.Call second) =>
                first.DisplayName == second.DisplayName
                && first.Arguments.Length == second.Arguments.Length
                && ((first.Receiver is null && second.Receiver is null)
                    || (first.Receiver is { } leftReceiver
                        && second.Receiver is { } rightReceiver
                        && SameLaneValue(leftReceiver, rightReceiver)))
                && first.Arguments.Zip(second.Arguments, SameLaneValue).All(same => same),
            _ => false
        };

    private static SemanticExpression CollectInsertedLanes(
        SemanticExpression expression,
        Dictionary<long, SemanticExpression> lanes,
        IReadOnlyDictionary<int, SemanticExpression>? definitions = null)
    {
        for (var depth = 0; depth < 8; depth++)
        {
            if (definitions is not null && expression is SemanticExpression.Local)
            {
                var next = SemanticDefinitions.Deref(expression, definitions);
                if (ReferenceEquals(next, expression))
                {
                    break;
                }

                expression = next;
                continue;
            }

            if (expression is not SemanticExpression.RuntimeIntrinsic
                {
                    Name: "insert.compound_part",
                    Arguments: [var aggregate, var lane, var value]
                }
                || !SemanticConstants.TryInt64(lane, out var part)
                || part is < 0 or > 7)
            {
                break;
            }

            lanes.TryAdd(part, value);
            expression = aggregate;
        }

        return expression;
    }

    /// <summary>
    /// 128 位 SIMD 寄存器有时被标成 <c>f128</c>，不是已经定好的 Quaternion。
    /// 缺的 lane 是寄存器里的分量，不是把整颗寄存器再广播一遍。
    /// </summary>
    private static bool IsQuadRegister(
        SemanticExpression seed,
        IReadOnlyDictionary<int, TypeConstraint> locals) =>
        TypeOf(seed, locals) is TypeConstraint.Float { Width: >= 128 };

    /// <summary>
    /// 没写到的 lane 仍是底座寄存器里的值：底座已是 HFA 就按分量读，
    /// 标量 / 广播就沿用底座。AAPCS64 的 <c>mov vd.s[i]</c> 不会清掉其余 lane。
    /// </summary>
    private static void FillMissingInsertLanes(
        Dictionary<long, SemanticExpression> lanes,
        SemanticExpression seed,
        int count,
        TypeConstraint declared,
        IAbiLayoutClassifier? abi,
        IReadOnlyDictionary<int, TypeConstraint> locals,
        TypeConstraint element,
        EvidenceSet evidence,
        IReadOnlyDictionary<int, SemanticExpression>? definitions)
    {
        // 底座是还没定型的寄存器局部、定义本身是一串 lane 插入 / 一颗 HFA 构造（内联四元数乘法里拼到一半的 q 寄存器）：
        // 没写到的 lane 是它的分量；整颗底座塞进每条 lane 就成了 `new Quaternion(v, v, v, w)`。
        var packedSeed = HomogeneousCount(TypeOf(seed, locals), abi) > 1
            || IsPackedValue(seed, declared, abi)
            || IsQuadRegister(seed, locals);
        var ext = TryExtOperands(seed, definitions, out var left, out var right, out var shift);
        for (var index = 0; index < count; index++)
        {
            if (lanes.ContainsKey(index))
            {
                continue;
            }

            if (ext)
            {
                lanes[index] = ExtLane(left, right, shift, index, element, evidence);
                continue;
            }

            // 底座是还没定型的寄存器局部、定义本身是一串 lane 插入 / 一颗 HFA 构造（内联四元数乘法里拼到一半的 q 寄存器）：
            // 它确实有的那条 lane 是它的分量；整颗底座塞进每条 lane 就成了 `new Quaternion(v, v, v, w)`。它没有的 lane 不猜。
            lanes[index] = packedSeed || SeedHasLane(seed, index, definitions, locals, abi)
                ? CompoundPart(seed, index, element, evidence)
                : seed;
        }
    }

    /// <summary>
    /// 种子（顺着定义）确实装着第 <paramref name="index"/> 条 lane：插入链写过它、HFA 构造有它，或底座是装得下它的打包寄存器（f64 两条、f128 四条）。
    /// </summary>
    private static bool SeedHasLane(
        SemanticExpression seed,
        int index,
        IReadOnlyDictionary<int, SemanticExpression>? definitions,
        IReadOnlyDictionary<int, TypeConstraint> locals,
        IAbiLayoutClassifier? abi,
        int depth = 0)
    {
        if (definitions is null || depth > 8)
        {
            return false;
        }

        var current = SemanticDefinitions.Deref(seed, definitions);
        switch (current)
        {
            case SemanticExpression.RuntimeIntrinsic { Name: "insert.compound_part", Arguments: [var host, var lane, _] }:
                return SemanticConstants.TryInt64(lane, out var written) && written == index
                    || SeedHasLane(host, index, definitions, locals, abi, depth + 1);
            case SemanticExpression.NewObject { Type: var built } when HomogeneousCount(built, abi) > 1:
                return index < HomogeneousCount(built, abi);
        }

        return depth > 0
            && (TypeOf(current, locals) is TypeConstraint.Float { Width: var bits } && index < bits / 32
                || WideAccessEvidence.Read(current.Evidence) is { Width: var wideBytes } && index < wideBytes / 4);
    }

    /// <summary>
    /// <c>EXT Vd.16B, Vn.16B, Vm.16B, #imm</c>：从 Vn∥Vm 的字节流里抽出 16
    /// 字节。imm 是 4 的倍数时就是按 float lane 滑窗。
    /// <c>ext(a, b, 12)</c> 的 lane 是 <c>(a[3], b[0], b[1], b[2])</c>。
    /// </summary>
    private static bool TryExtOperands(
        SemanticExpression seed,
        IReadOnlyDictionary<int, SemanticExpression>? definitions,
        out SemanticExpression left,
        out SemanticExpression right,
        out int shift)
    {
        left = seed;
        right = seed;
        shift = 0;
        var current = definitions is null
            ? seed
            : SemanticDefinitions.Deref(seed, definitions);
        if (current is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "arm64.ext",
                Arguments: [var first, var second, var immediate]
            }
            || !SemanticConstants.TryInt64(immediate, out var bytes)
            || bytes is not (4 or 8 or 12))
        {
            return false;
        }

        left = first;
        right = second;
        shift = (int)bytes / 4;
        return true;
    }

    private static SemanticExpression ExtLane(
        SemanticExpression left,
        SemanticExpression right,
        int shift,
        int index,
        TypeConstraint element,
        EvidenceSet evidence)
    {
        var source = index + shift;
        var host = source < 4 ? left : right;
        var lane = source < 4 ? source : source - 4;
        return CompoundPart(host, lane, element, evidence);
    }

    /// <summary>
    /// NEON 的 zip/uzp/trn 按 ARM64 手册交错 32 位 lane。结果仍是那颗
    /// 128 位寄存器；读第 k 格就是操作数上对应的分量。与 Unity 版本无关。
    /// <c>ZIP1 Vd.4S, Vn, Vm</c> = <c>(Vn0, Vm0, Vn1, Vm1)</c>。
    /// 标量占 lane 0，更高 lane 没写过就是 0。
    /// </summary>
    /// <summary>
    /// <c>load.compound_part(ext(a, b, 4*k), i)</c> 是滑窗后的第 i 个 float。
    /// 结果寄存器常常还是 <c>f64</c>/<c>f128</c>，不是已经定好的 Quaternion。
    /// </summary>
    private static SemanticExpression? TryPeelExtPart(
        SemanticExpression.RuntimeIntrinsic intrinsic,
        IAbiLayoutClassifier? abi,
        IReadOnlyDictionary<int, TypeConstraint> locals,
        TypeConstraint? expected,
        IValueTypePartLookup? parts,
        IReadOnlyDictionary<int, SemanticExpression>? definitions)
    {
        if (intrinsic is not
            {
                Name: "load.compound_part",
                Arguments: [var aggregate, var lane]
            }
            || !SemanticConstants.TryInt64(lane, out var index)
            || index is < 0 or > 7)
        {
            return null;
        }

        var host = definitions is null
            ? aggregate
            : SemanticDefinitions.Deref(aggregate, definitions);
        if (!TryExtOperands(host, definitions: null, out var left, out var right, out var shift))
        {
            return null;
        }

        var element = expected is TypeConstraint.Float
            ? expected
            : intrinsic.Type is TypeConstraint.Float { Width: <= 32 }
                ? intrinsic.Type
                : new TypeConstraint.Float(32, intrinsic.Evidence);
        var mapped = ExtLane(left, right, shift, (int)index, element, intrinsic.Evidence);
        return mapped is SemanticExpression.RuntimeIntrinsic part
            ? TryPackedLane(part, abi, locals, expected: null, parts, definitions) ?? mapped
            : mapped;
    }

    private static SemanticExpression? TryPeelPermutePart(
        SemanticExpression.RuntimeIntrinsic intrinsic,
        IAbiLayoutClassifier? abi,
        IReadOnlyDictionary<int, TypeConstraint> locals,
        TypeConstraint? expected,
        IValueTypePartLookup? parts,
        IReadOnlyDictionary<int, SemanticExpression>? definitions,
        ConstructedState state,
        int rewriteDepth)
    {
        if (intrinsic is not
            {
                Name: "load.compound_part",
                Arguments: [var aggregate, var lane]
            }
            || !SemanticConstants.TryInt64(lane, out var index)
            || index is < 0 or > 7)
        {
            return null;
        }

        var host = definitions is null
            ? aggregate
            : SemanticDefinitions.Deref(aggregate, definitions);
        if (!TryPermuteOperands(host, out var mnemonic, out var left, out var right)
            || !TryMapPermuteLane(mnemonic, (int)index, left, right, out var source, out var sourceLane))
        {
            return null;
        }

        var element = expected is TypeConstraint.Float
            ? expected
            : intrinsic.Type is TypeConstraint.Float
                ? intrinsic.Type
                : new TypeConstraint.Float(32, intrinsic.Evidence);
        return Rewrite(
            PermuteSourceLane(source, sourceLane, element, intrinsic.Evidence, locals, definitions, 0, state.WideReadLocals),
            abi,
            locals,
            state,
            expected,
            parts,
            definitions,
            rewriteDepth);
    }

    private static SemanticExpression? TryLaneOfPermute(
        SemanticExpression receiver,
        SemanticExpression.Field field,
        IReadOnlyDictionary<int, TypeConstraint> locals,
        IReadOnlyDictionary<int, SemanticExpression>? definitions,
        ConstructedState state)
    {
        if (!TryHomogeneousLaneIndex(field.Key.Name, out var index))
        {
            return null;
        }

        var host = definitions is null
            ? receiver
            : SemanticDefinitions.Deref(receiver, definitions);
        if (!TryPermuteOperands(host, out var mnemonic, out var left, out var right)
            || !TryMapPermuteLane(mnemonic, index, left, right, out var source, out var sourceLane))
        {
            return null;
        }

        return PermuteSourceLane(
            source,
            sourceLane,
            field.Type is TypeConstraint.Float
                ? field.Type
                : new TypeConstraint.Float(32, field.Evidence),
            field.Evidence,
            locals,
            definitions,
            0,
            state.WideReadLocals);
    }

    private static SemanticExpression? TryPeelPermuteArithmetic(
        SemanticExpression.Binary binary,
        TypeConstraint? expected,
        IAbiLayoutClassifier? abi,
        IReadOnlyDictionary<int, TypeConstraint> locals,
        IReadOnlyDictionary<int, SemanticExpression>? definitions,
        ConstructedState state)
    {
        if (binary.Operator is not ("+" or "+f" or "-" or "-f" or "*" or "*f" or "/" or "/f")
            || IsHomogeneousConstraint(expected, abi))
        {
            return null;
        }

        var left = PeelPermuteLaneZero(binary.Left, binary.Evidence, locals, definitions, state.WideReadLocals);
        var right = PeelPermuteLaneZero(binary.Right, binary.Evidence, locals, definitions, state.WideReadLocals);
        if (left is null && right is null)
        {
            return null;
        }

        return binary with
        {
            Left = left ?? binary.Left,
            Right = right ?? binary.Right,
            Type = binary.Type is TypeConstraint.Float { Width: > 64 }
                ? new TypeConstraint.Float(32, binary.Evidence)
                : binary.Type
        };
    }

    private static SemanticExpression? PeelPermuteLaneZero(
        SemanticExpression expression,
        EvidenceSet evidence,
        IReadOnlyDictionary<int, TypeConstraint> locals,
        IReadOnlyDictionary<int, SemanticExpression>? definitions,
        IReadOnlySet<int> wideReadLocals)
    {
        var host = definitions is null
            ? expression
            : SemanticDefinitions.Deref(expression, definitions);
        if (!TryPermuteOperands(host, out var mnemonic, out var left, out var right)
            || !TryMapPermuteLane(mnemonic, 0, left, right, out var source, out var sourceLane))
        {
            return null;
        }

        return PermuteSourceLane(
            source,
            sourceLane,
            new TypeConstraint.Float(32, evidence),
            evidence,
            locals,
            definitions,
            0,
            wideReadLocals);
    }

    private static bool TryPermuteOperands(
        SemanticExpression seed,
        out string mnemonic,
        out SemanticExpression left,
        out SemanticExpression right)
    {
        mnemonic = string.Empty;
        left = seed;
        right = seed;
        if (seed is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "arm64.zip1" or "arm64.zip2" or "arm64.uzp1" or "arm64.uzp2"
                    or "arm64.trn1" or "arm64.trn2",
                Arguments: [var first, var second, ..]
            } permute)
        {
            return false;
        }

        mnemonic = permute.Name;
        left = first;
        right = second;
        return true;
    }

    private static bool TryMapPermuteLane(
        string mnemonic,
        int index,
        SemanticExpression left,
        SemanticExpression right,
        out SemanticExpression source,
        out int sourceLane)
    {
        source = left;
        sourceLane = 0;
        if (index is < 0 or > 7)
        {
            return false;
        }

        switch (mnemonic)
        {
            case "arm64.zip1":
                source = index % 2 == 0 ? left : right;
                sourceLane = index / 2;
                return true;
            case "arm64.zip2":
                source = index % 2 == 0 ? left : right;
                sourceLane = index / 2 + 2;
                return true;
            case "arm64.uzp1":
                source = index < 2 ? left : right;
                sourceLane = (index % 2) * 2;
                return true;
            case "arm64.uzp2":
                source = index < 2 ? left : right;
                sourceLane = (index % 2) * 2 + 1;
                return true;
            case "arm64.trn1":
                source = index % 2 == 0 ? left : right;
                sourceLane = (index / 2) * 2;
                return true;
            case "arm64.trn2":
                source = index % 2 == 0 ? left : right;
                sourceLane = (index / 2) * 2 + 1;
                return true;
            default:
                return false;
        }
    }

    private static SemanticExpression PermuteSourceLane(
        SemanticExpression source,
        int sourceLane,
        TypeConstraint element,
        EvidenceSet evidence,
        IReadOnlyDictionary<int, TypeConstraint> locals,
        IReadOnlyDictionary<int, SemanticExpression>? definitions,
        int depth,
        IReadOnlySet<int> wideReadLocals)
    {
        if (depth > 6)
        {
            return CompoundPart(source, sourceLane, element, evidence);
        }

        var host = definitions is null
            ? source
            : SemanticDefinitions.Deref(source, definitions);
        if (TryPermuteOperands(host, out var mnemonic, out var left, out var right)
            && TryMapPermuteLane(mnemonic, sourceLane, left, right, out var inner, out var innerLane))
        {
            return PermuteSourceLane(
                inner,
                innerLane,
                element,
                evidence,
                locals,
                definitions,
                depth + 1,
                wideReadLocals);
        }

        if (IsScalarFloatHost(host, locals, wideReadLocals))
        {
            return sourceLane == 0
                ? host
                : new SemanticExpression.Constant(0f, element, evidence);
        }

        return CompoundPart(host, sourceLane, element, evidence);
    }

    // 降层把一次比字段宽的读（`ldr q0, [obj, #24]` 读四个相邻 float 字段）收成首字段、记下读宽：它装着好几条 lane，不是标量。
    private static bool IsScalarFloatHost(
        SemanticExpression expression,
        IReadOnlyDictionary<int, TypeConstraint> locals,
        IReadOnlySet<int> wideReadLocals) =>
        !(expression is SemanticExpression.Field { Evidence: var read } && WideAccessEvidence.Read(read) is { Width: > 4 })
        && !(expression is SemanticExpression.Local { Id: var id } && wideReadLocals.Contains(id))
        && TypeOf(expression, locals) is TypeConstraint.Float { Width: <= 32 }
        || expression is SemanticExpression.Constant { Value: float or double }
        || (expression is SemanticExpression.Binary { Operator: "+f" or "-f" or "*f" or "/f" }
            && TypeOf(expression, locals) is TypeConstraint.Float { Width: <= 64 });

    private static bool TryHomogeneousLaneIndex(string name, out int index)
    {
        index = name switch
        {
            "x" or "r" => 0,
            "y" or "g" => 1,
            "z" or "b" => 2,
            "w" or "a" => 3,
            _ => -1
        };
        return index >= 0;
    }

    /// <summary>
    /// 只写了部分 lane 的 insert，底座是 HFA 或 <c>ext</c> 滑窗时，
    /// 类型跟底座走，缺的分量随后按 ABI 补。
    /// </summary>
    private static TypeConstraint? InferHomogeneousFromSeed(
        SemanticExpression seed,
        IAbiLayoutClassifier? abi,
        IReadOnlyDictionary<int, TypeConstraint> locals,
        IReadOnlyDictionary<int, SemanticExpression>? definitions)
    {
        if (HomogeneousCount(TypeOf(seed, locals), abi) > 1)
        {
            return TypeOf(seed, locals);
        }

        if (!TryExtOperands(seed, definitions, out var left, out var right, out _))
        {
            return null;
        }

        var leftType = TypeOf(left, locals);
        if (HomogeneousCount(leftType, abi) > 1)
        {
            return leftType;
        }

        var rightType = TypeOf(right, locals);
        return HomogeneousCount(rightType, abi) > 1 ? rightType : null;
    }

    private static TypeConstraint? InferHomogeneousType(
        IReadOnlyDictionary<long, SemanticExpression> lanes,
        IAbiLayoutClassifier? abi,
        IReadOnlyDictionary<int, SemanticExpression>? definitions,
        EvidenceSet evidence)
    {
        TypeKey? owner = null;
        foreach (var (index, value) in lanes)
        {
            if (!TryDeclaringHomogeneous(value, (int)index, abi, definitions, out var type))
            {
                return null;
            }

            if (owner is null)
            {
                owner = type;
            }
            else if (!TypeKey.SameDefinition(owner.Value, type))
            {
                return null;
            }
        }

        if (owner is null)
        {
            return null;
        }

        var declared = new TypeConstraint.ManagedValue(owner.Value, evidence);
        var count = HomogeneousCount(declared, abi);
        if (count <= 1)
        {
            return null;
        }

        for (var index = 0; index < count; index++)
        {
            if (!lanes.ContainsKey(index))
            {
                return null;
            }
        }

        return declared;
    }

    private static bool TryDeclaringHomogeneous(
        SemanticExpression expression,
        int index,
        IAbiLayoutClassifier? abi,
        IReadOnlyDictionary<int, SemanticExpression>? definitions,
        out TypeKey owner) =>
        TryDeclaringHomogeneous(expression, index, abi, definitions, [], out owner);

    /// <summary>
    /// 沿定义往下找 lane 的宿主。语义 IR 不是 SSA：循环里 <c>a = b * k; b = a + d</c> 两条
    /// 单赋值定义互相引用，不记已走过的局部就会在这对定义之间无限递归（真实导出里
    /// 曾把栈打爆）。同一局部第二次出现即停。
    /// </summary>
    private static bool TryDeclaringHomogeneous(
        SemanticExpression expression,
        int index,
        IAbiLayoutClassifier? abi,
        IReadOnlyDictionary<int, SemanticExpression>? definitions,
        HashSet<int> visiting,
        out TypeKey owner)
    {
        owner = default;
        if (expression is SemanticExpression.Local local && !visiting.Add(local.Id))
        {
            return false;
        }

        var current = LaneArgument(expression, definitions);
        if (TryLaneAggregate(current, index, definitions, out var aggregate)
            && TypeKeyOf(aggregate.Type) is { } fromAggregate
            && HomogeneousCount(aggregate.Type, abi) > 1)
        {
            owner = fromAggregate;
            return true;
        }

        if (current is SemanticExpression.Field field
            && IsLaneName(field.Key.Name, index)
            && HomogeneousCount(
                new TypeConstraint.ManagedValue(field.Key.DeclaringType, field.Evidence),
                abi) > 1)
        {
            owner = field.Key.DeclaringType;
            return true;
        }

        if (current is SemanticExpression.Binary binary)
        {
            var left = TryDeclaringHomogeneous(
                binary.Left,
                index,
                abi,
                definitions,
                visiting,
                out var leftOwner);
            var right = TryDeclaringHomogeneous(
                binary.Right,
                index,
                abi,
                definitions,
                visiting,
                out var rightOwner);
            if (left && right && !TypeKey.SameDefinition(leftOwner, rightOwner))
            {
                return false;
            }

            if (left)
            {
                owner = leftOwner;
                return true;
            }

            if (right)
            {
                owner = rightOwner;
                return true;
            }
        }

        return false;
    }

    private static SemanticExpression? CreateFromLastWrites(
        TypeConstraint declared,
        IReadOnlyDictionary<long, SemanticExpression> lanes,
        int count,
        EvidenceSet evidence)
    {
        if (count <= 1)
        {
            return null;
        }

        var parts = new SemanticExpression[count];
        for (var index = 0; index < count; index++)
        {
            if (!lanes.TryGetValue(index, out var lane))
            {
                return null;
            }

            parts[index] = lane;
        }

        return Create(declared, parts, evidence);
    }

    /// <summary>
    /// 沿局部 <paramref name="local"/> 的定义取到的第 <paramref name="lane"/> 条 lane 值能不能抄到这一读上。叶子（常量、局部、形参、
    /// 它们的 lane / 字段）照抄；算出来的值只在这条 lane 全方法只被读这一次、局部也没有整颗的用途时才抄。否则局部本身就是那次运算的名字：
    /// 抄过去是在每个使用点把它重算一遍（clang 把 <c>minX = Mathf.Clamp01(minX - padding)</c> 一族并成双 lane 后，后面每用一次 minX
    /// 就展开一次 Clamp），还会把别的局部的定义改写成依赖位置的形式（拼进去的栈读跨过写回，再被栈槽转发读成新值）。
    /// </summary>
    private static bool MaySpliceLane(SemanticExpression.Local local, long lane, SemanticExpression value, LaneUses uses) =>
        IsLaneLeaf(value)
        || uses.IsOnlyRead(local.Id, lane);

    private static bool IsLaneLeaf(SemanticExpression value) =>
        value switch
        {
            SemanticExpression.Constant or SemanticExpression.Local or SemanticExpression.Parameter => true,
            SemanticExpression.RuntimeIntrinsic { Name: "load.compound_part", Arguments: [var host, SemanticExpression.Constant] } =>
                IsLaneLeaf(host),
            SemanticExpression.Field { Receiver: { } receiver } => IsLaneLeaf(receiver),
            _ => false
        };

    /// <summary>
    /// 每个局部各条 lane 被 <c>load.compound_part</c> 读了几次，以及有没有整颗地用到。作 <c>insert.compound_part</c>
    /// 底座不算整颗用途：那只是没被盖住的 lane 原样传下去，读它们的仍是外层值的 lane 读。
    /// </summary>
    private sealed class LaneUses
    {
        private readonly Dictionary<(int Local, long Lane), int> _reads = [];
        private readonly HashSet<int> _whole = [];

        public static LaneUses Collect(SemanticMethod method)
        {
            var uses = new LaneUses();
            foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
            {
                foreach (var root in SemanticExpressionWalk.Roots(statement))
                {
                    if (statement is SemanticStatement.Assign assign && ReferenceEquals(root, assign.Target))
                    {
                        // 赋值目标本身不是读；`t.x = …` 里接收者的子表达式仍按读算。
                        foreach (var child in SemanticExpressionWalk.Children(root))
                        {
                            uses.Visit(child);
                        }

                        continue;
                    }

                    uses.Visit(root);
                }
            }

            return uses;
        }

        public bool IsOnlyRead(int local, long lane) =>
            !_whole.Contains(local) && _reads.GetValueOrDefault((local, lane)) <= 1;

        public bool HasLiveLane(long lane) =>
            _reads.Keys.Any(key => key.Lane == lane);

        private void Visit(SemanticExpression expression)
        {
            switch (expression)
            {
                case SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.compound_part",
                    Arguments: [SemanticExpression.Local local, var lane, ..]
                } part when SemanticConstants.TryInt64(lane, out var index):
                    _reads[(local.Id, index)] = _reads.GetValueOrDefault((local.Id, index)) + 1;
                    foreach (var argument in part.Arguments.Skip(1))
                    {
                        Visit(argument);
                    }

                    return;
                case SemanticExpression.RuntimeIntrinsic
                {
                    Name: "insert.compound_part",
                    Arguments: [SemanticExpression.Local, var index, var value]
                }:
                    Visit(index);
                    Visit(value);
                    return;
                case SemanticExpression.Local local:
                    _whole.Add(local.Id);
                    return;
            }

            foreach (var child in SemanticExpressionWalk.Children(expression))
            {
                Visit(child);
            }
        }
    }

    /// <summary>
    /// <c>load.compound_part(insert(base, i, v), k)</c>：NEON <c>mov vd.s[i], vn</c>
    /// 只改一格。读到写入的 lane 就是 v；读到其余 lane 就穿过 insert 看底座。
    /// 底座若是标量、要的又是 lane 0，源码就是那个标量。
    /// 与 Unity / metadata 版本无关。
    /// </summary>
    private static SemanticExpression? TryPeelInsertedPart(
        SemanticExpression.RuntimeIntrinsic intrinsic,
        IAbiLayoutClassifier? abi,
        IReadOnlyDictionary<int, TypeConstraint> locals,
        TypeConstraint? expected,
        IValueTypePartLookup? parts,
        IReadOnlyDictionary<int, SemanticExpression>? definitions,
        ConstructedState state,
        int rewriteDepth)
    {
        if (intrinsic is not
            {
                Name: "load.compound_part",
                Arguments: [var aggregate, var lane]
            }
            || !SemanticConstants.TryInt64(lane, out var wanted)
            || wanted < 0
            || wanted > 7)
        {
            return null;
        }

        var current = definitions is null
            ? aggregate
            : SemanticDefinitions.Deref(aggregate, definitions);
        // 读的是哪个局部的 lane：沿它的定义取到的值要过 MaySpliceLane。
        var owner = ReferenceEquals(current, aggregate) ? null : aggregate as SemanticExpression.Local;
        var walked = false;
        for (var depth = 0; depth < 8; depth++)
        {
            if (current is not SemanticExpression.RuntimeIntrinsic
                {
                    Name: "insert.compound_part",
                    Arguments: [var host, var index, var value]
                } insert
                || !SemanticConstants.TryInt64(index, out var written)
                || written < 0)
            {
                break;
            }

            walked = true;
            // 读的下标与插入的下标各以自己的 lane 宽为单位（见 LaneInserts）：换成字节区间比。8 字节的一次插入盖住第 2k、2k+1 个 4 字节格。
            var width = LaneInserts.ReadUnitBytes(intrinsic);
            var unit = LaneInserts.UnitBytes(insert) is > 0 and var known ? known : width;
            var (offset, start) = (wanted * width, written * unit);
            if (start < offset + width && offset < start + unit)
            {
                if (start != offset || unit != width)
                {
                    if (start > offset || offset + width > start + unit || (offset - start) % width != 0)
                    {
                        return null;
                    }

                    value = LaneInserts.Part(value, unit, (offset - start) / width, width, intrinsic.Evidence);
                }

                return owner is null || MaySpliceLane(owner, wanted, value, state.LaneUses)
                    ? Rewrite(value, abi, locals, state, expected ?? intrinsic.Type, parts, definitions, rewriteDepth)
                    : null;
            }

            var next = definitions is null
                ? host
                : SemanticDefinitions.Deref(host, definitions);
            if (!ReferenceEquals(next, host) && host is SemanticExpression.Local hostLocal)
            {
                owner = hostLocal;
            }

            current = next;
        }

        if (!walked)
        {
            return null;
        }

        if (HomogeneousCount(TypeOf(current, locals), abi) <= 1)
        {
            if (wanted == 0)
            {
                return Rewrite(current, abi, locals, state, expected ?? intrinsic.Type, parts, definitions, rewriteDepth);
            }

            // movi d, #0 再 mov.s[0]：没写过的另一条 32 位 lane 是 0。
            // 更后面的 lane 不属于这颗 64 位寄存器，不能当成 0。
            if (wanted == 1 && IsZeroSeed(current))
            {
                return Zero(new TypeConstraint.Float(32, intrinsic.Evidence), intrinsic.Evidence);
            }

            // 基址不是打包值时，`insert` 只是往寄存器里塞了一条 lane：没被盖住的 lane 仍是**基址寄存器**
            // 的内容。基址本身常常是 `ext`（滑窗）/`zip1`/`uzp2` 的结果，把"第 wanted 条 lane"
            // 交给那些剥离器再解一次，整条 SIMD 洗牌图就能一路回到标量分量
            // （实测 `AsteroidBelt::TickAsteroids` 的四元数洗牌积：lane 读卡在这儿，
            // 6+8 条 invoke 全留成残留）。
            var handed = (SemanticExpression.RuntimeIntrinsic)CompoundPart(
                current, (int)wanted, intrinsic.Type, intrinsic.Evidence);
            if (TryPeelExtPart(handed, abi, locals, expected ?? intrinsic.Type, parts, definitions) is { } extLane)
            {
                return extLane;
            }

            if (TryPeelPermutePart(handed, abi, locals, expected ?? intrinsic.Type, parts, definitions, state, rewriteDepth) is { } permutedLane)
            {
                return permutedLane;
            }

            // `insert(lane_splat(X), 0, Y)` 读 lane 1：基址是广播，那条 lane 就是 X 的第 0 个分量
            // （`dup v.4s, vN.s[0]` 之后被 `mov v.s[0]` 盖掉一条，剩下的 lane 都来自这次广播）。
            if (current is SemanticExpression.RuntimeIntrinsic { Name: "arm64.lane_splat" }
                && TryLaneSplat(current, locals, intrinsic.Evidence, definitions) is { } broadcastLane)
            {
                return Rewrite(broadcastLane, abi, locals, state, expected ?? intrinsic.Type, parts, definitions, rewriteDepth);
            }

            return null;
        }

        return Rewrite(
            CompoundPart(current, (int)wanted, intrinsic.Type, intrinsic.Evidence),
            abi,
            locals,
            state,
            expected ?? intrinsic.Type,
            parts,
            definitions,
            rewriteDepth);
    }

    private static bool IsZeroSeed(SemanticExpression expression) =>
        expression is SemanticExpression.Constant { Value: 0 or 0L or 0UL or 0f or 0d or 0u };

    private static SemanticExpression RewriteLambda(
        SemanticExpression.Lambda lambda,
        IAbiLayoutClassifier? abi,
        IReadOnlyDictionary<int, TypeConstraint> locals,
        IValueTypePartLookup? parts,
        IReadOnlyDictionary<int, SemanticExpression>? definitions,
        ConstructedState state)
    {
        var changed = false;
        var body = lambda.Body;
        if (!body.IsDefaultOrEmpty)
        {
            var builder = ImmutableArray.CreateBuilder<SemanticStatement>(body.Length);
            foreach (var statement in body)
            {
                var next = RewriteStatement(
                    statement,
                    abi,
                    locals,
                    lambda.Type,
                    parts,
                    definitions,
                    state);
                changed |= !ReferenceEquals(next, statement);
                builder.Add(next);
            }

            if (changed)
            {
                body = builder.ToImmutable();
            }
        }

        var graph = lambda.Graph;
        if (graph is not null)
        {
            var rewritten = new Dictionary<int, SemanticBlock>();
            foreach (var block in graph.Blocks)
            {
                var blockChanged = false;
                var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
                foreach (var statement in block.Statements)
                {
                    var next = RewriteStatement(
                        statement,
                        abi,
                        locals,
                        graph.ReturnType,
                        parts,
                        definitions,
                        state);
                    blockChanged |= !ReferenceEquals(next, statement);
                    statements.Add(next);
                }

                if (blockChanged)
                {
                    rewritten[block.Id] = new SemanticBlock(
                        block.Id,
                        statements.ToImmutable(),
                        block.ExceptionSuccessors);
                }
            }

            if (rewritten.Count > 0)
            {
                graph = SemanticReachability.KeepReachable(graph, rewritten);
                changed = true;
            }
        }

        return changed
            ? lambda with { Body = body, Graph = graph }
            : lambda;
    }

    /// <summary>
    /// 标量广播进 q 寄存器之后，<c>load.compound_part(0.5f, i)</c> 仍是那个标量。
    /// 不要把还没定成 HFA 的局部当广播——那经常是整颗向量停在 float 类型上。
    /// </summary>
    private static SemanticExpression? TryPeelScalarSplatPart(
        SemanticExpression.RuntimeIntrinsic intrinsic,
        IReadOnlyDictionary<int, TypeConstraint> locals,
        IAbiLayoutClassifier? abi,
        IReadOnlyDictionary<int, SemanticExpression>? definitions = null)
    {
        if (intrinsic is not
            {
                Name: "load.compound_part",
                Arguments: [var aggregate, var lane]
            })
        {
            return null;
        }

        // 基址站在局部上时**要看穿定义**：`load.compound_part(num3, 0)` 里 num3 的定义
        // 往往就是那个标量表达式本身（`Math.Max(...)` / `float_convert(...)`），
        // 不看穿就全长成 invoke。
        if (definitions is not null
            && SemanticDefinitions.Deref(aggregate, definitions) is var origin
            && !ReferenceEquals(origin, aggregate)
            && IsFloatValue(origin))
        {
            aggregate = origin;
        }

        if (aggregate is SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.compound_part"
            } nested
            && TryPeelScalarSplatPart(nested, locals, abi, definitions) is { } inner
            && IsFloatValue(inner))
        {
            return inner;
        }

        if (TryFirstLaneWidenedSplat(aggregate, lane) is { } widened)
        {
            return widened;
        }

        if (aggregate is SemanticExpression.Constant constant)
        {
            // 整数 / bool 字段的 lane（sturh w8 写两个 bool）不是浮点 lane：常量按位切，交给整数切片，不按数值转成 float。
            if (intrinsic.Type is TypeConstraint.Integer or TypeConstraint.Enum || intrinsic.AccessWidth is > 0 and < 4)
            {
                return null;
            }

            // 8 字节的 double 立即数按 4 字节 lane 读（ldr d 一次装两个 float 字面量、str d 一次写两个 float 字段）：
            // lane k 是它的第 k 段位（小端），不是广播。
            if (constant is { Value: double wide, Type: TypeConstraint.Float { Width: 64 } }
                && (intrinsic.AccessWidth == 4 || intrinsic.Type is TypeConstraint.Float { Width: 32 })
                && SemanticConstants.TryInt64(lane, out var laneIndex)
                && laneIndex is 0 or 1)
            {
                var bits = BitConverter.DoubleToInt64Bits(wide);
                return new SemanticExpression.Constant(
                    BitConverter.Int32BitsToSingle((int)(bits >> (int)(32 * laneIndex))),
                    new TypeConstraint.Float(32, intrinsic.Evidence),
                    intrinsic.Evidence);
            }

            if (constant.Value is float or double)
            {
                return constant;
            }

            var narrowed = NarrowExactFloatConstant(constant);
            return narrowed is SemanticExpression.Constant { Value: float or double }
                ? narrowed
                : null;
        }

        // `float_convert(x)` / `cast` 不会把标量变成打包值：lane 0 读到的就是这个标量本身。
        // 落层会把转换结果停在 v 寄存器上按 `Float{128}` 记，读 lane 0 就成了一条 invoke
        // （实测 `DynamicShadowMap::RenderShadow` / `GetMapAspect` 等 19 处 `lane|Unary`）。
        if (aggregate is SemanticExpression.Unary { Operator: "float_convert" or "cast" } convert
            && SemanticConstants.TryInt64(lane, out var convertedLane)
            && convertedLane == 0
            && IsFloatValue(convert)
            && HomogeneousCount(TypeOf(convert, locals), abi) <= 1)
        {
            return convert;
        }

        if (aggregate is SemanticExpression.Field
            || aggregate is SemanticExpression.Binary
            || aggregate is SemanticExpression.Call)
        {
            if (aggregate.Type is TypeConstraint.ManagedValue
                || aggregate is SemanticExpression.Binary
                {
                    Left.Type: TypeConstraint.ManagedValue
                }
                or SemanticExpression.Binary
                {
                    Right.Type: TypeConstraint.ManagedValue
                })
            {
                return null;
            }

            // 标量只占第 0 条 lane（标量运算把高位清零；每条 lane 同值的是 dup 这类广播，另有表示）；
            // 比 lane 宽的值（8 字节的整数 / double 里装着两条 4 字节 lane）的 lane k 是第 k 段位。
            if ((IsFloatValue(aggregate)
                    || aggregate is SemanticExpression.Call
                    || aggregate is SemanticExpression.Binary)
                && SemanticConstants.TryInt64(lane, out var scalarLane)
                && scalarLane == 0
                && !WiderThanLane(aggregate, intrinsic))
            {
                return HomogeneousCount(TypeOf(aggregate, locals), abi) <= 1
                    ? aggregate
                    : null;
            }
        }

        return null;
    }

    /// <summary>值比读它的 lane 宽：两者宽度都量得出、值宽于 lane。</summary>
    private static bool WiderThanLane(SemanticExpression value, SemanticExpression.RuntimeIntrinsic lane) =>
        Analyst.ProposalVerifier.WidthOf(value.Type) is > 0 and var valueWidth
        && (lane.AccessWidth > 0 ? lane.AccessWidth : Analyst.ProposalVerifier.WidthOf(lane.Type)) is > 0 and var laneWidth
        && valueWidth > laneWidth;

    /// <summary>
    /// 标量被拓宽成 <c>new Vector2(s, 0)</c> 之后，再 <c>dup</c> 进两个 lane。
    /// 第一分量（构造实参 0，或它的 0 号字段）就是那个标量；后面的 0 是占位。
    /// </summary>
    private static SemanticExpression? TryFirstLaneWidenedSplat(
        SemanticExpression aggregate,
        SemanticExpression lane)
    {
        if (aggregate is SemanticExpression.Unary
            {
                Operator: "float_convert" or "cast"
            } convert)
        {
            return TryFirstLaneWidenedSplat(convert.Operand, lane)
                ?? (IsScalarWidenLane(convert.Operand) ? convert.Operand : null);
        }

        if (aggregate is SemanticExpression.NewObject created
            && created.Arguments.Length >= 2
            && created.Arguments.Skip(1).All(IsPlaceholderComponent)
            && IsScalarWidenLane(created.Arguments[0]))
        {
            return created.Arguments[0];
        }

        if (aggregate is SemanticExpression.Field { Receiver: SemanticExpression.NewObject constructed, IsStatic: false }
            && constructed.Arguments.Length >= 2
            && constructed.Arguments.Skip(1).All(IsPlaceholderComponent)
            && IsScalarWidenLane(constructed.Arguments[0]))
        {
            return constructed.Arguments[0];
        }

        _ = lane;
        return null;
    }

    private static bool IsScalarWidenLane(SemanticExpression value) =>
        value.Type is not TypeConstraint.ManagedValue
        && (IsFloatValue(value)
            || value is SemanticExpression.Binary
            || value is SemanticExpression.Call
            || value is SemanticExpression.Local { Type: TypeConstraint.Float or TypeConstraint.Unknown or TypeConstraint.Integer });

    /// <summary>
    /// 已经定成 HFA 的寄存器上，<c>load.compound_part(v, i)</c> 就是第 i 个分量字段。
    /// 期望仍是整颗聚合时不要剥，留给构造 / 算术收成 v。
    /// 聚合若是 <c>load(value, D)</c> 且 D 不是 0，下标是这条切片里的第 i 路，
    /// 不是整颗值的第 i 个字段。值类型字段表按装箱偏移存，未装箱位移交给
    /// <see cref="IInstanceFieldLookup.FindInstanceField"/> 去加对象头。
    /// </summary>
    private static SemanticExpression? TryPackedLane(
        SemanticExpression.RuntimeIntrinsic intrinsic,
        IAbiLayoutClassifier? abi,
        IReadOnlyDictionary<int, TypeConstraint> locals,
        TypeConstraint? expected,
        IValueTypePartLookup? parts,
        IReadOnlyDictionary<int, SemanticExpression>? definitions = null)
    {
        if (intrinsic is not
            {
                Name: "load.compound_part",
                Arguments: [var aggregate, var lane]
            }
            || !SemanticConstants.TryInt64(lane, out var index)
            || index < 0
            || index > 7
            || IsHomogeneousConstraint(expected, abi))
        {
            return null;
        }

        if (TryDisplacedSlice(aggregate, definitions, out var host, out var displacement))
        {
            return FieldAtUnboxedOffset(
                TypeOf(aggregate, locals),
                TypeOf(host, locals),
                host,
                displacement,
                index,
                intrinsic,
                parts);
        }

        var ownerType = TypeOf(aggregate, locals);
        if (TypeKeyOf(ownerType) is null
            && definitions is not null
            && HomogeneousSourceType(aggregate, locals, abi, definitions) is { } source)
        {
            ownerType = source;
        }

        // 非 HFA 的 compound_part 下标不是字段序号。ldp w 的两路会撞上前面的引用字段。
        // 一次取了几条 lane（帧拷贝拆段时 8 字节记成 64 位的打包 float，起点是第 i 条）就不是第 i 个分量：
        // g2 StaticShadowMap 的 `ldr d0` 抄 lightForward 的 x、y，收成 `.x` 就把 y 丢了。
        if (!IsHomogeneousLaneType(ownerType, abi)
            || TypeKeyOf(ownerType) is not { } owner)
        {
            return null;
        }

        // 第 i 条 lane 是位移 i×元素宽处的叶子：嵌套的 HFA（Plane = {Vector3 m_Normal; float m_Distance}、Bounds、Ray）里布局第 i 个字段不是它
        // （g3 RFShatterAdvanced.IsCoplanar 的 GetDistanceToPoint 内联：Plane 的第 1 条 lane 是 m_Normal.y，以前解成 m_Distance）。
        if (parts is IInstanceFieldLookup lookup
            && abi?.Classify(ownerType) is { IsHomogeneousFloatingAggregate: true } layout)
        {
            var element = layout.HomogeneousElementKind == Aapcs64TypeKind.Float64 ? 8 : 4;
            return LeafAt(aggregate, owner, index * element, element, lookup, intrinsic.Evidence) is { } leaf
                && !(intrinsic.Type is TypeConstraint.Float { Width: var laneWidth } && leaf.Type is TypeConstraint.Float { Width: var leafWidth } && laneWidth > leafWidth)
                    ? leaf
                    : null;
        }

        if (parts?.FindInstanceFieldByLayoutIndex(owner, (int)index) is not { } bound
            || intrinsic.Type is TypeConstraint.Float { Width: var partWidth } && bound.Type is TypeConstraint.Float { Width: var fieldWidth } && partWidth > fieldWidth)
        {
            return null;
        }

        return new SemanticExpression.Field(
            bound.Key,
            aggregate,
            false,
            bound.Type,
            intrinsic.Evidence);
    }

    /// <summary>
    /// 值类型 <paramref name="owner"/> 里从未装箱位移 <paramref name="offset"/> 起、恰好 <paramref name="width"/> 字节的那一格：沿布局逐层找罩住这一段的字段，
    /// 是值类型就往里接着找；正好那么宽的值类型字段本身也算（与 <see cref="LaneMatchesField"/> 一致）。跨字段、落在标量中间、量不出体积时为 null。
    /// </summary>
    private static SemanticExpression.Field? LeafAt(
        SemanticExpression host,
        TypeKey owner,
        long offset,
        int width,
        IInstanceFieldLookup lookup,
        EvidenceSet evidence)
    {
        var current = host;
        var type = owner;
        var relative = offset;
        for (var depth = 0; depth < 8; depth++)
        {
            if (relative < 0)
            {
                return null;
            }

            // 恰好从这里开始的字段；没有时找罩住这里的字段（落在嵌套值类型中间），那要量得出体积才知道没越界。
            InstanceFieldBinding? covering = lookup.FindInstanceField(type, relative);
            var start = relative;
            if (covering is null)
            {
                if (lookup.UnboxedInstanceSize(type) is not { } size || relative + width > size)
                {
                    return null;
                }

                for (var probe = relative - 1; probe >= 0; probe--)
                {
                    if (lookup.FindInstanceField(type, probe) is { } found)
                    {
                        covering = found;
                        start = probe;
                        break;
                    }
                }
            }

            if (covering is null)
            {
                return null;
            }

            var field = new SemanticExpression.Field(covering.Key, current, false, covering.Type, evidence);
            relative -= start;
            if (relative == 0 && LaneMatchesField(LaneType(width, evidence), covering.Type, lookup))
            {
                return field;
            }

            if (covering.Type is not TypeConstraint.ManagedValue { Type: { } nested })
            {
                return null;
            }

            current = field;
            type = nested;
        }

        return null;
    }

    private static TypeConstraint LaneType(int width, EvidenceSet evidence) => new TypeConstraint.Float(width * 8, evidence);

    /// <summary>
    /// <c>load.compound_part(load(value, D), i)</c>：D 是相对值类型起点的未装箱位移。
    /// </summary>
    private static bool TryDisplacedSlice(
        SemanticExpression aggregate,
        IReadOnlyDictionary<int, SemanticExpression>? definitions,
        out SemanticExpression host,
        out long displacement)
    {
        host = aggregate;
        displacement = 0;
        var current = aggregate;
        if (current is SemanticExpression.Local local
            && definitions is not null
            && definitions.TryGetValue(local.Id, out var defined))
        {
            current = defined;
        }

        if (current is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown" or "load.compound",
                Arguments: [var basis, var offset]
            }
            || !SemanticConstants.TryInt64(offset, out displacement)
            || displacement == 0)
        {
            return false;
        }

        host = basis;
        // 基址是对象内部的地址（`x8 = ptr.add(268, t)`：降层的指针算术沿用了对象的类型）：位移要从对象起点算，按 x8 的类型从 0 解
        // 就落到了基类头上的字段（DOTween Color2Plugin 的 `t.startValue.cb.r` 成了 `t.startValue.tweenType`）。剥到对象本身、位移加上去，
        // 恰好起于那里的字段照认，落在嵌套值类型字段中间的留给后面按地址链切。
        if (definitions is not null
            && host is SemanticExpression.Local
            && SemanticDefinitions.Deref(host, definitions) is var interior
            && JointSolver.UnifiedMemoryFacts.TryAddress(interior, out var owner, out var inside)
            && inside != 0
            && owner.Type is TypeConstraint.ManagedReference)
        {
            host = owner;
            displacement += inside;
        }

        return true;
    }

    private static SemanticExpression? FieldAtUnboxedOffset(
        TypeConstraint sliceType,
        TypeConstraint hostType,
        SemanticExpression host,
        long displacement,
        long index,
        SemanticExpression.RuntimeIntrinsic intrinsic,
        IValueTypePartLookup? parts)
    {
        // 位移是相对宿主算的：宿主是值类型时按宿主的布局逐层找叶子（RaycastData 从 +4 读出的 8 字节第二路是 Point.y）。
        // 按切片的类型（Vector3）去查「宿主位移 + 第几路」，偏移就错了一个参照系，成了 `minimumViewCast.z`（MMConeOfVision.FindMeshEdgePosition）。
        var ownerType = hostType is TypeConstraint.ManagedValue && TypeKeyOf(hostType) is not null
            ? hostType
            : TypeKeyOf(sliceType) is not null ? sliceType : hostType;
        if (TypeKeyOf(ownerType) is not { } owner
            || parts is not IInstanceFieldLookup lookup
            || LaneBytes(intrinsic.Type) is not { } width)
        {
            return null;
        }

        // 切片落在值类型局部的嵌套字段中间（Plane 从 +8 读出的 m_Normal.z、m_Distance）：逐层找到那个叶子。
        // 宿主是对象（`this.color` 的各条 lane）时只认恰好起于这里的字段：整颗字段的 lane 留着，后面认整颗拷贝（`item.color = color`）。
        if (ownerType is TypeConstraint.ManagedValue)
        {
            return LeafAt(host, owner, displacement + index * width, width, lookup, intrinsic.Evidence) is { } leaf
                && LaneMatchesField(intrinsic.Type, leaf.Type, lookup)
                    ? leaf
                    : null;
        }

        var binding = lookup.FindInstanceField(owner, displacement + index * width);
        return binding is not null && LaneMatchesField(intrinsic.Type, binding.Type, lookup)
            ? new SemanticExpression.Field(binding.Key, host, false, binding.Type, intrinsic.Evidence)
            : null;
    }

    private static int? LaneBytes(TypeConstraint type) => type switch
    {
        TypeConstraint.Integer { Width: 8 or 16 or 32 or 64 } integer => integer.Width / 8,
        TypeConstraint.Float { Width: 32 or 64 } real => real.Width / 8,
        TypeConstraint.Enum { Underlying.Width: 8 or 16 or 32 or 64 } enumeration =>
            enumeration.Underlying.Width / 8,
        _ => null
    };

    private static bool LaneMatchesField(
        TypeConstraint lane,
        TypeConstraint field,
        IInstanceFieldLookup lookup)
    {
        if (LaneBytes(lane) is not { } width)
        {
            return false;
        }

        if (LaneBytes(field) is { } fieldWidth)
        {
            return fieldWidth == width;
        }

        return field is TypeConstraint.ManagedValue { Type: { } key }
            && lookup.UnboxedInstanceSize(key) is { } size
            && size == width;
    }

    private static TypeConstraint? SelectArmExpected(
        SemanticExpression.RuntimeIntrinsic intrinsic,
        TypeConstraint? expected,
        IAbiLayoutClassifier? abi)
    {
        if (intrinsic is not { Name: "ssa.select" or "cselect", Arguments: [_, var whenTrue, var whenFalse] })
        {
            return expected;
        }

        if (IsFloatConstraint(expected) || IsFloatConstraint(intrinsic.Type))
        {
            return expected ?? intrinsic.Type;
        }

        if (IsHomogeneousConstraint(expected, abi))
        {
            return expected;
        }

        // `csel x, obj, xzr`：一侧是引用 / 指针 / 值类型，另一侧的 0 是 null，不是 0f。
        // 内联 isinst 的 select 形就长这样，按 float 收会把对象包成 HFA 的 0 号分量。
        if (IsReferenceArm(whenTrue) || IsReferenceArm(whenFalse))
        {
            return expected;
        }

        // `csel w9, w9, wzr`：另一臂是整数类型的值时，这是整数选择，wzr 是整数 0，不是 0f。
        // 按 float 收会把下标定成 float，后面的「下标 × 元素大小」就认不出来。
        if (IsIntegerArm(whenTrue) || IsIntegerArm(whenFalse))
        {
            return expected;
        }

        if (LooksScalarArm(whenTrue) || LooksScalarArm(whenFalse))
        {
            return new TypeConstraint.Float(32, intrinsic.Evidence);
        }

        return expected;
    }

    private static bool IsIntegerArm(SemanticExpression expression) =>
        expression is not SemanticExpression.Constant
        && expression.Type is TypeConstraint.Integer
        && !IsFloatComputation(expression);

    /// <summary>浮点运算产生的值（<c>-f</c> 这类运算符，或操作数本身是浮点）即使被定成整数也不算整数臂。</summary>
    private static bool IsFloatComputation(SemanticExpression expression) => expression switch
    {
        SemanticExpression.Binary binary =>
            binary.Operator.EndsWith('f')
            || binary.Left.Type is TypeConstraint.Float
            || binary.Right.Type is TypeConstraint.Float,
        SemanticExpression.Unary unary =>
            unary.Operand.Type is TypeConstraint.Float
            || unary.Operator.Contains("float", StringComparison.Ordinal),
        SemanticExpression.Field { Type: TypeConstraint.Float } => true,
        _ => false
    };

    private static bool IsReferenceArm(SemanticExpression expression) =>
        expression.Type is TypeConstraint.ManagedReference or TypeConstraint.NativePointer or TypeConstraint.ManagedValue
        || expression is SemanticExpression.Constant { Value: null };

    /// <summary>
    /// 浮点的正面证据：值本身定成了浮点，或是浮点常量。整数 0（<c>wzr</c>）当 0f、0、null 都成立，自己不算证据——
    /// 两臂都只是整数常量（<c>csel w0, w8, wzr</c>，<c>w8 = 11</c>：返回枚举的合并值 <c>flag ? 11 : 0</c>）就是整数选择。
    /// </summary>
    private static bool LooksScalarArm(SemanticExpression expression) =>
        expression.Type is TypeConstraint.Float
        || expression is SemanticExpression.Constant { Value: float or double };

    private static ImmutableArray<SemanticExpression> RewriteSelectArguments(
        ImmutableArray<SemanticExpression> arguments,
        IAbiLayoutClassifier? abi,
        IReadOnlyDictionary<int, TypeConstraint> locals,
        TypeConstraint? armExpected,
        IValueTypePartLookup? parts,
        IReadOnlyDictionary<int, SemanticExpression>? definitions,
        ConstructedState state,
        int rewriteDepth)
    {
        var condition = Rewrite(arguments[0], abi, locals, state, parts: parts, definitions: definitions, rewriteDepth: rewriteDepth);
        var whenTrue = Rewrite(arguments[1], abi, locals, state, armExpected, parts, definitions, rewriteDepth);
        var whenFalse = Rewrite(arguments[2], abi, locals, state, armExpected, parts, definitions, rewriteDepth);
        if (ReferenceEquals(condition, arguments[0])
            && ReferenceEquals(whenTrue, arguments[1])
            && ReferenceEquals(whenFalse, arguments[2]))
        {
            return arguments;
        }

        return [condition, whenTrue, whenFalse];
    }

    private static SemanticExpression RewriteBinary(
        SemanticExpression.Binary binary,
        IAbiLayoutClassifier? abi,
        IReadOnlyDictionary<int, TypeConstraint> locals,
        TypeConstraint? expected,
        IValueTypePartLookup? parts,
        IReadOnlyDictionary<int, SemanticExpression>? definitions,
        ConstructedState state,
        int rewriteDepth)
    {
        var leftType = TypeOf(binary.Left, locals);
        var rightType = TypeOf(binary.Right, locals);
        TypeConstraint? leftExpected = expected;
        TypeConstraint? rightExpected = expected;
        if (binary.Operator is "*" or "*f" or "/" or "/f")
        {
            // 对面是结构体不等于这一边也是：已经按标量算出来的操作数（`Vector3.one * (k * (v.x / s))`）就是倍率，不抬回整颗。
            if (IsOperatorOverloadType(leftType))
            {
                rightExpected = abi is not null
                    && binary.Right is SemanticExpression.Constant
                    && binary.Left is not SemanticExpression.Constant
                    && abi.Classify(leftType) is { IsHomogeneousFloatingAggregate: true, HomogeneousElementKind: Aapcs64TypeKind.Float32 }
                    ? new TypeConstraint.Float(32, binary.Evidence)
                    : (IsScalarArithmetic(binary.Right) ? null : leftType);
            }

            if (IsOperatorOverloadType(rightType))
            {
                leftExpected = abi is not null
                    && binary.Left is SemanticExpression.Constant
                    && binary.Right is not SemanticExpression.Constant
                    && abi.Classify(rightType) is { IsHomogeneousFloatingAggregate: true, HomogeneousElementKind: Aapcs64TypeKind.Float32 }
                    ? new TypeConstraint.Float(32, binary.Evidence)
                    : (IsScalarArithmetic(binary.Left) ? null : rightType);
            }
        }

        if (binary.Left is SemanticExpression.Constant
            && leftExpected is TypeConstraint.Float { Width: <= 32 }
            && (binary.Right is SemanticExpression.Constant
                || !(rightType is TypeConstraint.Float { Width: <= 32 }
                    || (binary.Operator is "*" or "*f" or "/" or "/f"
                        && abi is not null
                        && abi.Classify(rightType) is { IsHomogeneousFloatingAggregate: true, HomogeneousElementKind: Aapcs64TypeKind.Float32 }))))
        {
            leftExpected = null;
        }

        if (binary.Right is SemanticExpression.Constant
            && rightExpected is TypeConstraint.Float { Width: <= 32 }
            && (binary.Left is SemanticExpression.Constant
                || !(leftType is TypeConstraint.Float { Width: <= 32 }
                    || (binary.Operator is "*" or "*f" or "/" or "/f"
                        && abi is not null
                        && abi.Classify(leftType) is { IsHomogeneousFloatingAggregate: true, HomogeneousElementKind: Aapcs64TypeKind.Float32 }))))
        {
            rightExpected = null;
        }

        var left = Rewrite(binary.Left, abi, locals, state, leftExpected, parts, definitions, rewriteDepth, isBinaryOperand: true);
        var right = Rewrite(binary.Right, abi, locals, state, rightExpected, parts, definitions, rewriteDepth, isBinaryOperand: true);
        var next = ReferenceEquals(left, binary.Left) && ReferenceEquals(right, binary.Right)
            ? binary
            : binary with { Left = left, Right = right };
        var narrowed = NarrowWideScale(next);
        if (!ReferenceEquals(narrowed, next))
        {
            return Rewrite(narrowed, abi, locals, state, expected, parts, definitions, rewriteDepth);
        }

        if (TryFloatZeroIdentity(next, locals) is { } identity)
        {
            return Rewrite(identity, abi, locals, state, expected, parts, definitions, rewriteDepth);
        }

        if (TryHomogeneousWordShift(next, abi, locals, parts) is { } shifted)
        {
            return Rewrite(shifted, abi, locals, state, expected, parts, definitions, rewriteDepth);
        }

        if (TryLaneWisePackedArithmetic(next, expected, abi, locals, state.PackedRegisters) is { } laneWise)
        {
            return laneWise;
        }

        if (TryPeelMixedHomogeneous(next, abi, locals, parts) is { } mixed)
        {
            return mixed;
        }

        if (TryHomogeneousArithmetic(next, expected, abi, locals, parts) is { } arithmetic)
        {
            return arithmetic;
        }

        if (TryPeelPermuteArithmetic(next, expected, abi, locals, definitions, state) is { } permuted)
        {
            return Rewrite(permuted, abi, locals, state, expected, parts, definitions, rewriteDepth);
        }

        if (OperatorResult(next, value => TypeOf(value, locals), abi, expected, state.Operators) is not { } type)
        {
            return RetypeScalarFloat(next, locals);
        }

        next = NarrowExactFloatConstant(next, type);
        return TypeConstraintShape.Same(type, next.Type)
            ? next
            : next with { Type = type };
    }

    private static bool IsScalarArithmetic(SemanticExpression operand) =>
        operand is SemanticExpression.Binary { Type: TypeConstraint.Float, Operator: "+f" or "-f" or "*f" or "/f" }
            or SemanticExpression.Field { Type: TypeConstraint.Float };

    private static SemanticExpression RetypeScalarFloat(
        SemanticExpression.Binary binary,
        IReadOnlyDictionary<int, TypeConstraint> locals)
    {
        if (binary.Operator is not ("+f" or "-f" or "*f" or "/f")
            || IsOperatorOverloadType(TypeOf(binary.Left, locals))
            || IsOperatorOverloadType(TypeOf(binary.Right, locals)))
        {
            return binary;
        }

        if (!IsScalarFloat32(binary.Left, locals) || !IsScalarFloat32(binary.Right, locals))
        {
            return binary;
        }

        if (binary.Type is TypeConstraint.Float { Width: <= 32 })
        {
            return binary;
        }

        return binary with { Type = new TypeConstraint.Float(32, binary.Evidence) };
    }

    /// <summary>
    /// 同一局部 if/else 一边是 <c>x / mag</c>（float32）、一边是 <c>0</c>（写进 d 寄存器
    /// 被抬成 float64）。C# 里这颗量仍是 float。
    /// 同一 SSA 名在不同块会复用寄存器：一边是 Abs 的 float32，一边是
    /// <c>insert.compound_part</c> 的 q 打包。不能把宽 SIMD 收成 32，否则
    /// <c>str dN</c> 拆不成 .x/.y，GetPoint 也收不回去。
    /// </summary>
    /// <summary>
    /// 同一个局部在不同路径上接住两种 lane 数不同的 HFA（寄存器 v0 的变量网：一条路径上是 <c>get_position()</c> 的 Vector3，
    /// 另一条是 <c>SwitchToRectTransform()</c> 的 Vector2）：按 lane 多的那种定型，lane 少的那条路径只是用不到后面的 lane。
    /// 按最后一次赋值定成 Vector2 时，Vector3 那条路径上的 <c>.z</c> 读落在不存在的 lane 上，随后被投影成 <c>.x</c>。
    /// 不是两种 HFA、或 lane 一样多时返回 null（照旧合并）。
    /// </summary>
    /// <summary>
    /// 同一个局部在不同路径上接住同族且同元素宽度的向量 HFA（如 UnityEngine.Vector2 与 Vector3，或 float2 与 float3）：
    /// 按 lane 多的那种定型；不同家族（如 Color + Vector2）或不同元素宽度（如 double2 + Vector3）绝不合并，返回 null 交冲突处理。
    /// </summary>
    private static TypeConstraint? WiderHomogeneous(TypeConstraint existing, TypeConstraint incoming, IAbiLayoutClassifier? abi)
    {
        if (existing is not TypeConstraint.ManagedValue { Type: var left }
            || incoming is not TypeConstraint.ManagedValue { Type: var right }
            || left == right
            || HomogeneousCount(existing, abi) is not (> 1 and var existingLanes)
            || HomogeneousCount(incoming, abi) is not (> 1 and var incomingLanes)
            || existingLanes == incomingLanes
            || !SameVectorFamily(left, right))
        {
            return null;
        }

        if (abi is not null
            && abi.Classify(existing) is { HomogeneousElementKind: var leftKind }
            && abi.Classify(incoming) is { HomogeneousElementKind: var rightKind }
            && leftKind != rightKind)
        {
            return null;
        }

        return existingLanes > incomingLanes ? existing : incoming;
    }

    private static bool SameVectorFamily(TypeKey left, TypeKey right)
    {
        if (!string.Equals(left.Namespace, right.Namespace, StringComparison.Ordinal))
        {
            return false;
        }

        var leftFamily = VectorFamilyOf(left.Namespace, left.Name);
        return leftFamily is not null && leftFamily == VectorFamilyOf(right.Namespace, right.Name);
    }

    private static string? VectorFamilyOf(string ns, string name) =>
        (ns, name) switch
        {
            ("UnityEngine", "Vector2" or "Vector3" or "Vector4") => "UnityVector",
            ("System.Numerics", "Vector2" or "Vector3" or "Vector4") => "NumericsVector",
            ("Unity.Mathematics", "float2" or "float3" or "float4") => "MathFloat",
            ("Unity.Mathematics", "double2" or "double3" or "double4") => "MathDouble",
            ("Unity.Mathematics", "half2" or "half3" or "half4") => "MathHalf",
            ("Unity.Mathematics", "int2" or "int3" or "int4") => "MathInt",
            ("Unity.Mathematics", "uint2" or "uint3" or "uint4") => "MathUInt",
            _ => null
        };

    private static TypeConstraint MeetScalarFloat(TypeConstraint existing, TypeConstraint incoming)
    {
        if (existing is TypeConstraint.Float { Width: > 64 }
            && incoming is TypeConstraint.Float { Width: <= 64 })
        {
            return existing;
        }

        if (incoming is TypeConstraint.Float { Width: > 64 }
            && existing is TypeConstraint.Float { Width: <= 64 })
        {
            return incoming;
        }

        if (existing is TypeConstraint.Float { Width: <= 32 }
            && incoming is TypeConstraint.Float { Width: <= 64 })
        {
            return existing;
        }

        if (incoming is TypeConstraint.Float { Width: <= 32 }
            && existing is TypeConstraint.Float { Width: <= 64 })
        {
            return incoming;
        }

        return incoming;
    }

    /// <summary>
    /// 标量 float 运算的操作数。d 寄存器上的 0.0 / 整数 0 在 <c>+f</c> 里就是 0f，
    /// 不能据此把整条式子抬成 double。
    /// </summary>
    private static bool IsIntegerBitwiseOrShift(SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.Binary { Operator: "<<" or ">>" or ">>u" } => true,
            SemanticExpression.Unary { Operator: "~" } => true,
            SemanticExpression.Binary { Operator: "&" or "|" or "^", Type: TypeConstraint.Integer } => true,
            SemanticExpression.Binary { Operator: "&" or "|" or "^", Left: var left, Right: var right } =>
                IsIntegerBitwiseOrShift(left)
                || IsIntegerBitwiseOrShift(right)
                || (left.Type is not TypeConstraint.Float && right.Type is not TypeConstraint.Float),
            SemanticExpression.Unary { Operator: "truncate" or "zero_extend" or "sign_extend" or "cast", Operand: var inner } =>
                IsIntegerBitwiseOrShift(inner),
            _ => false
        };

    private static bool IsBitCastOfNonFloat(
        SemanticExpression expression,
        IReadOnlyDictionary<int, TypeConstraint> locals) =>
        expression is SemanticExpression.Unary { Operator: "bit_cast", Operand: var inner }
        && (inner.Type is TypeConstraint.Integer or TypeConstraint.Enum or TypeConstraint.ManagedReference or TypeConstraint.NativePointer
            || TypeOf(inner, locals) is TypeConstraint.Integer or TypeConstraint.Enum or TypeConstraint.ManagedReference or TypeConstraint.NativePointer);

    private static bool IsScalarFloat32(
        SemanticExpression expression,
        IReadOnlyDictionary<int, TypeConstraint> locals)
    {
        if (IsIntegerBitwiseOrShift(expression) || IsBitCastOfNonFloat(expression, locals))
        {
            return false;
        }

        if (TypeOf(expression, locals) is TypeConstraint.Float { Width: <= 32 })
        {
            return true;
        }

        if (expression is SemanticExpression.Constant { Value: float })
        {
            return true;
        }

        if (expression is SemanticExpression.Constant { Value: 0d or 0f })
        {
            return true;
        }

        return expression is SemanticExpression.Constant constant
            && SemanticConstants.TryInt64(constant.Value, out var bits)
            && bits == 0;
    }

    /// <summary>
    /// 一条 32 位 lane 的值。f32 直接算；f64 是同一枚 d 寄存器的加宽，
    /// 不是 128 位向量。
    /// </summary>
    private static bool IsFloatLaneValue(
        SemanticExpression expression,
        IReadOnlyDictionary<int, TypeConstraint> locals)
    {
        if (IsIntegerBitwiseOrShift(expression) || IsBitCastOfNonFloat(expression, locals))
        {
            return false;
        }

        if (IsScalarFloat32(expression, locals))
        {
            return true;
        }

        if (expression.Type is TypeConstraint.ManagedValue || TypeOf(expression, locals) is TypeConstraint.ManagedValue)
        {
            return false;
        }

        // 非 32 位的 float（含被标成 double 的 128 位寄存器）进 32 位 lane 时，
        // 机器只取低 32 位。这里仍把它当成一条 lane，后面再收成 float。
        return expression.Type is TypeConstraint.Float
            || TypeOf(expression, locals) is TypeConstraint.Float;
    }

    private static SemanticExpression NarrowFloat32(
        SemanticExpression expression,
        EvidenceSet evidence,
        IReadOnlyDictionary<int, TypeConstraint> locals) =>
        IsScalarFloat32(expression, locals)
            ? expression
            : new SemanticExpression.Unary(
                "float_convert",
                expression,
                new TypeConstraint.Float(32, evidence),
                evidence);

    private enum OperandLanes
    {
        Aggregate,
        Packed,
        Scalar
    }

    /// <summary>
    /// 结果槽是整颗 HFA，一侧（或两侧）是同样宽的打包寄存器（f64 是两条 f32 lane）：
    /// NEON 的 <c>fsub v0.2s, v13.2s, v1.2s</c> 逐 lane 算，按 lane 写开。不是「分量减向量」——那只在标量槽里成立
    /// （<see cref="TryPeelMixedHomogeneous"/>）；在 HFA 槽里按首 lane 收，其余 lane 随后被当成标量写进 HFA 补 0
    /// （RopeVisual 约束求解的 <c>_pos[i + 1].z</c> 曾因此成了 0）。打包一侧取 <c>load.compound_part(v, k)</c>，
    /// 交给按读的来源解 lane 的那几趟（邻接字段、insert 链）；乘除的另一侧可以是标量（按元素乘）。
    /// </summary>
    private static SemanticExpression? TryLaneWisePackedArithmetic(
        SemanticExpression.Binary binary,
        TypeConstraint? expected,
        IAbiLayoutClassifier? abi,
        IReadOnlyDictionary<int, TypeConstraint> locals,
        IReadOnlySet<int> packed)
    {
        if (binary.Operator is not ("+f" or "-f" or "*f" or "/f")
            || expected is null
            || !IsHomogeneousLaneType(expected, abi)
            || HomogeneousCount(expected, abi) is var count && count < 2
            || TypeKeyOf(expected) is not { } key
            || ElementType(expected, abi, binary.Evidence) is not TypeConstraint.Float { Width: 32 } element)
        {
            return null;
        }

        if (Classify(binary.Left) is not { } left
            || Classify(binary.Right) is not { } right
            || left != OperandLanes.Packed && right != OperandLanes.Packed
            || (left == OperandLanes.Scalar || right == OperandLanes.Scalar) && binary.Operator is "+f" or "-f")
        {
            return null;
        }

        var lanes = new SemanticExpression[count];
        for (var index = 0; index < count; index++)
        {
            lanes[index] = new SemanticExpression.Binary(
                binary.Operator,
                Lane(binary.Left, left, index),
                Lane(binary.Right, right, index),
                element,
                binary.Evidence);
        }

        return Create(expected, lanes, binary.Evidence);

        OperandLanes? Classify(SemanticExpression operand)
        {
            var type = TypeOf(operand, locals);
            if (TypeKeyOf(type) is { } operandKey && TypeKey.SameDefinition(operandKey, key))
            {
                return OperandLanes.Aggregate;
            }

            if (type is TypeConstraint.Float { Width: var width }
                && (width == 64 && count == 2 || width == 128 && count >= 3)
                && IsPackedOperand(operand, packed))
            {
                return OperandLanes.Packed;
            }

            return IsScalarFloat32(operand, locals) ? OperandLanes.Scalar : null;
        }

        SemanticExpression Lane(SemanticExpression operand, OperandLanes kind, int index) =>
            kind == OperandLanes.Scalar ? operand : CompoundPart(operand, index, element, operand.Evidence);
    }

    /// <summary>
    /// 装着多条 lane 的 d / q 寄存器局部：定义是一次 8 / 16 字节的读（<c>ldr d13, [elem, #0x30]</c> 读进 Vector3 元素的
    /// .y、.z）、逐 lane 写的 insert 链，或这些值参与的逐 lane 运算。它们的 f64 / f128 是寄存器宽度，不是加宽的标量 float。
    /// </summary>
    private static HashSet<int> CollectPackedRegisters(SemanticMethod method)
    {
        var assigns = method.Blocks
            .SelectMany(block => block.Statements)
            .OfType<SemanticStatement.Assign>()
            .Where(assign => assign.Target is SemanticExpression.Local { Type: TypeConstraint.Float { Width: >= 64 } })
            .ToList();
        var packed = new HashSet<int>();
        for (var changed = true; changed;)
        {
            changed = false;
            foreach (var assign in assigns)
            {
                if (assign.Target is SemanticExpression.Local { Id: var id }
                    && !packed.Contains(id)
                    && (assign.Value is SemanticExpression.RuntimeIntrinsic { Name: "insert.compound_part" }
                        || IsPackedOperand(assign.Value, packed)))
                {
                    packed.Add(id);
                    changed = true;
                }
            }
        }

        return packed;
    }

    private static HashSet<int> CollectWideReadLocals(SemanticMethod method) =>
        method.Blocks
            .SelectMany(block => block.Statements)
            .OfType<SemanticStatement.Assign>()
            .Where(assign => assign.Target is SemanticExpression.Local
                && assign.Value is SemanticExpression.Field { Evidence: var read }
                && WideAccessEvidence.Read(read) is { Width: >= 8 })
            .Select(assign => ((SemanticExpression.Local)assign.Target).Id)
            .ToHashSet();

    private static bool IsPackedOperand(SemanticExpression operand, IReadOnlySet<int> packed) =>
        operand switch
        {
            SemanticExpression.Local { Id: var id } => packed.Contains(id),
            SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound", AccessWidth: 8 or 16 } => true,
            SemanticExpression.Binary { Operator: "+f" or "-f" or "*f" or "/f" } binary =>
                IsPackedOperand(binary.Left, packed) || IsPackedOperand(binary.Right, packed),
            _ => false
        };

    /// <summary>
    /// <c>position.x - dest</c>：一侧已经是分量，另一侧还是整颗 HFA。加减按首 lane 收。
    /// </summary>
    private static SemanticExpression? TryPeelMixedHomogeneous(
        SemanticExpression.Binary binary,
        IAbiLayoutClassifier? abi,
        IReadOnlyDictionary<int, TypeConstraint> locals,
        IValueTypePartLookup? parts)
    {
        var relational = binary.Operator is "compare.f" or "==" or "!=" or "<" or "<=" or ">" or ">=";
        if (binary.Operator is not ("+" or "+f" or "-" or "-f") && !relational)
        {
            return null;
        }

        var leftType = TypeOf(binary.Left, locals);
        var rightType = TypeOf(binary.Right, locals);
        // 只有 HFA 值类型才有「首 lane」。引用（数组、对象）、ref/out 形参（64 位地址寄存器）以及
        // 整数加减（`8 + v` / `4 + v` 是结构体字段地址算术，不是浮点 `+f`）都不能剥成首 lane float。
        static bool IsSelfTypedField(SemanticExpression expr, IValueTypePartLookup? partLookup)
        {
            if (expr is not SemanticExpression.Field
                {
                    IsStatic: false,
                    Receiver.Type: TypeConstraint.ManagedValue { Type: var rVt },
                    Key: var fk,
                    Type: TypeConstraint.ManagedValue { Type: var fVt }
                }
                || !(TypeKey.SameDefinition(rVt, fVt) || rVt.Name == fVt.Name))
            {
                return false;
            }

            return partLookup?.FindInstanceFieldByLayoutIndex(rVt, 0) is not { Key: var leadKey }
                || (!string.Equals(leadKey.Name, fk.Name, StringComparison.Ordinal)
                    && !(fk.Token is > 0 and var tok && leadKey.Token == tok));
        }

        var leftHfa = IsHomogeneousLaneType(leftType, abi, parts)
            && !IsSelfTypedField(binary.Left, parts)
            && (binary.Left is not SemanticExpression.Parameter lp || !ByRefParameterAccessFolding.IsByRef(lp));
        var rightHfa = IsHomogeneousLaneType(rightType, abi, parts)
            && !IsSelfTypedField(binary.Right, parts)
            && (binary.Right is not SemanticExpression.Parameter rp || !ByRefParameterAccessFolding.IsByRef(rp));
        if (leftHfa == rightHfa)
        {
            return null;
        }

        var otherType = leftHfa ? rightType : leftType;
        if (binary.Operator is "+" or "-" && otherType is not TypeConstraint.Float)
        {
            return null;
        }

        var aggregate = leftHfa ? leftType : rightType;
        var element = ElementType(aggregate, abi, binary.Evidence);
        return binary with
        {
            Left = leftHfa ? FirstHomogeneousLane(binary.Left, element, parts) : binary.Left,
            Right = rightHfa ? FirstHomogeneousLane(binary.Right, element, parts) : binary.Right,
            Type = relational ? binary.Type : element
        };
    }

    /// <summary>
    /// 两个同构聚合上的算术：用在 HFA 槽（返回值、实参）就还是向量减法；
    /// 用在 float 槽就是首 lane。后几个 lane 在 lowering 里已经是
    /// <c>load.compound_part</c>。
    /// </summary>
    private static SemanticExpression? TryHomogeneousArithmetic(
        SemanticExpression.Binary binary,
        TypeConstraint? expected,
        IAbiLayoutClassifier? abi,
        IReadOnlyDictionary<int, TypeConstraint> locals,
        IValueTypePartLookup? parts)
    {
        if (binary.Operator is not ("+" or "+f" or "-" or "-f" or "*" or "*f" or "/" or "/f"))
        {
            return null;
        }

        var leftType = TypeOf(binary.Left, locals);
        var rightType = TypeOf(binary.Right, locals);
        if (!IsOperatorOverloadType(leftType) || !IsOperatorOverloadType(rightType))
        {
            return null;
        }

        if (TypeKeyOf(leftType) is not { } leftKey
            || TypeKeyOf(rightType) is not { } rightKey
            || !TypeKey.SameDefinition(leftKey, rightKey))
        {
            return null;
        }

        // 只有 HFA 才按浮点 lane 拆。两个 long 的结构体（Clipper 的 IntPoint）放在通用寄存器里，`pt2 - pt1` 是首个寄存器字（X）的
        // 整数减法：按首 lane 收会把它定成 f32，`scvtf d0, x9` 的 double 除法就写成了 `(float)(pt2.X - pt1.X) / …`（静默丢精度）。
        if (!IsHomogeneousLaneType(leftType, abi, parts))
        {
            return null;
        }

        // 比一个分量宽的浮点（q 寄存器里四条 lane、d 寄存器里两条 f32）是整颗向量，不是标量槽。按首 lane 收会把
        // `fmul Vd.4S` 收成一个分量，后面的 ext 就只看见这一条 lane。用处没说要什么时（`lane k of (a + b)` 的 a + b）看表达式自己的宽度：
        // `fadd v2.2s, v5.2s, v5.2s` 的结果按首 lane 收，取它第 1 路的地方读到的还是第 0 路
        // （g2 TerrainGLBExporter.BuildExportArea：UV 的第二个分量除的是 x 方向的尺寸）。
        var element = ElementType(leftType, abi, binary.Evidence);
        if (IsHomogeneousConstraint(expected ?? binary.Type, abi)
            || SpansLanes(expected ?? binary.Type, element))
        {
            var promoted = NarrowExactFloatConstant(binary, leftType);
            return TypeConstraintShape.Same(leftType, promoted.Type)
                ? promoted
                : promoted with { Type = leftType };
        }

        return binary with
        {
            Left = FirstHomogeneousLane(binary.Left, element, parts),
            Right = FirstHomogeneousLane(binary.Right, element, parts),
            Type = element
        };
    }

    /// <summary>这个浮点类型比一个分量宽：寄存器里装的是好几条 lane，不是一个标量。</summary>
    private static bool SpansLanes(TypeConstraint? type, TypeConstraint element) =>
        type is TypeConstraint.Float { Width: var width } && element is TypeConstraint.Float { Width: var lane } && width > lane;

    private static SemanticExpression PeelIfScalarExpected(
        SemanticExpression expression,
        TypeConstraint? expected,
        IAbiLayoutClassifier? abi,
        IReadOnlyDictionary<int, TypeConstraint> locals,
        IValueTypePartLookup? parts)
    {
        // 只有真正的标量槽（float / double）才取首 lane。f128 仍是 4 条 lane。
        // `ref float` 形参经它的 m_value 读写时，目标定成的是 System.Single 这颗值类型，同样是 float 槽
        // （g2 DecalShadowManager.EncapsulateViewportPoint：`minX = Mathf.Min(viewportPoint.x, minX)` 写成了 `minX = (float)viewportPoint`）。
        if (AsScalarFloat(expected) is not TypeConstraint.Float { Width: <= 64 } scalar
            || !IsHomogeneousLaneType(TypeOf(expression, locals), abi, parts)
            || expression is SemanticExpression.Parameter parameter && ByRefParameterAccessFolding.IsByRef(parameter)
            || expression is SemanticExpression.RuntimeIntrinsic { Name: "load.compound_part" }
            || expression is SemanticExpression.Binary or SemanticExpression.NewObject
            || (expression is SemanticExpression.Field { IsStatic: false, Receiver.Type: TypeConstraint.ManagedValue { Type: var rVt }, Type: TypeConstraint.ManagedValue { Type: var fVt } }
                && (TypeKey.SameDefinition(rVt, fVt) || rVt.Name == fVt.Name)))
        {
            return expression;
        }

        // 标量视图（sN / dN）读的是低位那个同宽元素：d 寄存器里装两个 f32（只读段的 [2f, 1f]）是一对 lane，
        // 不是一个 double，取首 lane 会把第二路丢掉（EyeAdaptationModel 默认设置的 speedDown 成了 speedUp 的 2f）。
        var element = ElementType(TypeOf(expression, locals), abi, expression.Evidence);
        if (element is TypeConstraint.Float { Width: var lane } && lane != scalar.Width)
        {
            return expression;
        }

        return FirstHomogeneousLane(expression, element, parts);
    }

    private static TypeConstraint? AsScalarFloat(TypeConstraint? type) => type switch
    {
        TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Single" } } single => new TypeConstraint.Float(32, single.Evidence),
        TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Double" } } @double => new TypeConstraint.Float(64, @double.Evidence),
        _ => type
    };

    private static bool IsFloatConstraint(TypeConstraint? type) =>
        type is TypeConstraint.Float;

    private static bool IsHomogeneousConstraint(TypeConstraint? type, IAbiLayoutClassifier? abi) =>
        type is not null
        && (HomogeneousCount(type, abi) > 1
            || type is TypeConstraint.ManagedValue { Type.Namespace: not "System" });

    private static SemanticExpression FirstHomogeneousLane(
        SemanticExpression value,
        TypeConstraint element,
        IValueTypePartLookup? parts)
    {
        if (value is SemanticExpression.RuntimeIntrinsic { Name: "load.compound_part" })
        {
            return value;
        }

        // 标量 t / Unknown 局部或 ref/out 指针形参不是 HFA 寄存器值。再包一层 compound_part 会破坏地址算术或变成 leftover。
        if (value.Type is not TypeConstraint.ManagedValue
            || value is SemanticExpression.Parameter byRefParam && ByRefParameterAccessFolding.IsByRef(byRefParam))
        {
            return value;
        }

        // part(字段, 0) 会被字段折叠收成整颗字段。标量语境要直接落到布局第 0 个分量。
        if (value is SemanticExpression.Field field
            && TypeKeyOf(field.Type) is { } owner
            && parts?.FindInstanceFieldByLayoutIndex(owner, 0) is { } component)
        {
            return new SemanticExpression.Field(
                component.Key,
                field,
                false,
                component.Type,
                field.Evidence);
        }

        return CompoundPart(value, 0, element, value.Evidence);
    }

    public static SemanticExpression CompoundPart(
        SemanticExpression aggregate,
        int index,
        TypeConstraint element,
        EvidenceSet evidence)
    {
        if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_LANE") == "1")
        {
            Console.Error.WriteLine(
                $"[lane-part] agg={aggregate.GetType().Name} type={aggregate.Type}"
                + $" lane={index} elem={element}");
        }

        return CompoundPartCore(aggregate, index, element, evidence);
    }

    private static SemanticExpression CompoundPartCore(
        SemanticExpression aggregate,
        int index,
        TypeConstraint element,
        EvidenceSet evidence) =>
        new SemanticExpression.RuntimeIntrinsic(
            "load.compound_part",
            [
                aggregate,
                new SemanticExpression.Constant(
                    (long)index,
                    new TypeConstraint.Integer(32, Signedness.Signed, evidence),
                    evidence)
            ],
            element,
            evidence);

    /// <summary>
    /// HFA 元素是 float 时，机器层有时用 64 位立即数。值能无损收成 float 就收，
    /// 源码里的 <c>* 0.75f</c> / <c>* 5f</c> 不要写成 <c>0.75</c> / <c>5.0</c>。
    /// </summary>
    private static SemanticExpression.Binary NarrowExactFloatConstant(
        SemanticExpression.Binary binary,
        TypeConstraint resultType)
    {
        if (resultType is not TypeConstraint.ManagedValue)
        {
            return binary;
        }

        var left = NarrowExactFloatConstant(binary.Left);
        var right = NarrowExactFloatConstant(binary.Right);
        return ReferenceEquals(left, binary.Left) && ReferenceEquals(right, binary.Right)
            ? binary
            : binary with { Left = left, Right = right };
    }
}
