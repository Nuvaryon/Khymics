using System.Collections.Generic;
using System.Collections.Immutable;
using System.Linq;
using Khymics.Decompiler.Disassembly;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// AAPCS64 把 HFA 摊到连续 SIMD 寄存器。调用绑定只记下第一个寄存器下标，
/// 其余分量要按 <see cref="Aapcs64Type.HomogeneousElementCount"/> 向后收成一次构造。
/// 只靠 ABI 字段事实，不钉某个类型名。
/// </summary>
public static partial class HfaValuePacking
{
    private static readonly TypeKey WellKnownVector2 =
        new("UnityEngine.CoreModule.dll", "UnityEngine", "Vector2");

    private static readonly TypeKey WellKnownVector4 =
        new("UnityEngine.CoreModule.dll", "UnityEngine", "Vector4");

    /// <summary>单次 <see cref="FoldLeftoverLanes"/> 迭代的只读状态（替代线程局部全局表）。</summary>
    private sealed record LeftoverState(
        IReadOnlySet<int> UntouchedZeroAggregates,
        IReadOnlyDictionary<int, TypeConstraint> ConstructedAggregates);

    /// <summary>单次 <see cref="RewriteConstructed"/> 趟的只读方法级事实（替代线程局部全局表）。</summary>
    private sealed record ConstructedState(
        IReadOnlySet<int> LostZeroLanes,
        LaneUses LaneUses,
        IReadOnlySet<int> PackedRegisters,
        IReadOnlySet<int> WideReadLocals,
        IReadOnlyDictionary<int, List<SemanticExpression>> LocalValues,
        IOperatorDeclarationLookup? Operators,
        IReadOnlySet<int> DoubledSplatLocals);

    public static int HomogeneousCount(TypeConstraint type, IAbiLayoutClassifier? abi)
    {
        if (abi is null)
        {
            return 1;
        }

        var layout = abi.Classify(type);
        return layout.IsHomogeneousFloatingAggregate && layout.HomogeneousElementCount > 1
            ? layout.HomogeneousElementCount
            : 1;
    }

    public static TypeConstraint ElementType(
        TypeConstraint declared,
        IAbiLayoutClassifier? abi,
        EvidenceSet evidence)
    {
        var width = abi?.Classify(declared) is { HomogeneousElementKind: Aapcs64TypeKind.Float64 }
            ? 64
            : 32;
        return new TypeConstraint.Float(width, evidence);
    }

    public static SemanticExpression Zero(TypeConstraint elementType, EvidenceSet evidence) =>
        new SemanticExpression.Constant(
            elementType is TypeConstraint.Float { Width: 64 } ? 0d : 0f,
            elementType,
            evidence);

    public static bool IsPlaceholderComponent(SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.Unknown => true,
            SemanticExpression.Constant { Value: 0 or 0L or 0UL or 0f or 0d or 0u } => true,
            SemanticExpression.Constant { Value: int value } => value == 0,
            SemanticExpression.Constant { Value: uint value } => value == 0,
            SemanticExpression.Constant { Value: long value } => value == 0,
            SemanticExpression.Constant { Value: ulong value } => value == 0,
            SemanticExpression.Constant { Value: float value } => value == 0,
            SemanticExpression.Constant { Value: double value } => value == 0,
            _ => false
        };

    public static bool IsPackedValue(SemanticExpression expression, TypeConstraint declared)
    {
        if (TypeKeyOf(declared) is not { } declaredKey)
        {
            return false;
        }

        if (expression is SemanticExpression.NewObject created
            && TypeKey.SameDefinition(created.ObjectType, declaredKey))
        {
            return true;
        }

        return TypeKeyOf(expression.Type) is { } actual
            && TypeKey.SameDefinition(actual, declaredKey)
            && expression is not SemanticExpression.Constant
            && expression is not SemanticExpression.Unknown;
    }

    /// <summary>
    /// 已经是目标 HFA，或更大的同构聚合（AAPCS64 用前几个 lane，C# 里是
    /// <c>Vector3</c> 传到 <c>Vector2</c> 那种隐式截取）。
    /// </summary>
    public static bool IsPackedValue(
        SemanticExpression expression,
        TypeConstraint declared,
        IAbiLayoutClassifier? abi)
    {
        if (IsPackedValue(expression, declared))
        {
            return true;
        }

        var source = HomogeneousCount(expression.Type, abi);
        var destination = HomogeneousCount(declared, abi);
        // 仅允许 C# 真实存在隐式截取的向量类型（Vector4 → Vector3/Vector2、Vector3 → Vector2）：
        // Quaternion / Color / Rect 等 4 路浮点结构体绝不能被当作 Vector3/Vector2 截取（否则 Instantiate(pos, rot) 会把 rot 错绑进 position）。
        return abi is not null
            && destination > 1
            && source > destination
            && TypeKeyOf(expression.Type) is { } sourceKey
            && TypeKeyOf(declared) is { } declaredKey
            && IsVectorTruncation(sourceKey, declaredKey);
    }

    private static bool IsVectorTruncation(TypeKey source, TypeKey destination) =>
        source.Namespace == destination.Namespace
        && source.Name switch
        {
            "Vector4" => destination.Name is "Vector3" or "Vector2",
            "Vector3" => destination.Name is "Vector2",
            _ => false
        };

    /// <summary>
    /// <c>new T(alreadyT, leftover…)</c>、<c>new Vector2(vector3, 0)</c> 收成已经
    /// 打包好的那个值；反过来，较小的同构聚合加上末尾 0 就是较大 HFA 的隐式拓宽
    /// （<c>localPosition = point</c> 那种 Vector2→Vector3）。分量是 ABI 摊开的
    /// 残渣，不是源码里的构造实参。
    ///
    /// 顺手把 HFA 与标量的 <c>*f</c> 收成仍是那个 HFA：机器层 <c>fmul</c> 的结果是
    /// 浮点寄存器，C# 里 <c>scale * 0.75f</c> 的类型还是向量。不收回去，后面就会
    /// 再拼一次 <c>new T(s, s, z*s)</c>。
    /// ARM 的 <c>csel</c> 常把整数 0 和 float 常量拼在一起，结果寄存器是整数宽度；
    /// 源码是 <c>cond ? 0f : 0.15f</c>，局部不能落成 <c>long</c>。
    /// </summary>
    /// <summary>
    /// 嵌套字段折叠之后再收两类 leftover：较小 HFA 上越界的
    /// <c>load.compound_part</c>，以及帧上溅回的整颗 HFA。只改这两处，
    /// 不重走整棵构造改写，免得把已经折好的字段链打散。
    /// </summary>
    public static SemanticMethod FoldLeftoverLanes(
        SemanticMethod method,
        IAbiLayoutClassifier? abi,
        IValueTypePartLookup? parts = null) =>
        FoldLeftoverLanes(method, abi, parts, out _);

    public static SemanticMethod FoldLeftoverLanes(
        SemanticMethod method,
        IAbiLayoutClassifier? abi,
        IValueTypePartLookup? parts,
        out int retypedFrameSpills)
    {
        ArgumentNullException.ThrowIfNull(method);
        var untouchedZeroAggregates = CollectUntouchedZeroAggregates(method, abi);
        // 一趟里刚拼出的 Vector4 / Quaternion 或任意 2/3/4 路 HFA 结构体，同一趟的 zip/ext 还看不见。
        // 换位链是一层套一层，每趟把新构造交给下一趟，直到不再变化。
        var current = method;
        for (var round = 0; round < 6; round++)
        {
            var state = new LeftoverState(
                untouchedZeroAggregates,
                CollectConstructedAggregateTypes(current, abi));
            var next = RewriteLeftover(current, abi, parts, state);
            if (ReferenceEquals(next, current))
            {
                break;
            }

            current = next;
        }

        return RetypeFrameSpillAssigns(current, abi, out retypedFrameSpills);
    }

    private static SemanticMethod RewriteLeftover(
        SemanticMethod method,
        IAbiLayoutClassifier? abi,
        IValueTypePartLookup? parts,
        LeftoverState state)
    {
        var locals = CollectResultTypes(method, abi, parts as IOperatorDeclarationLookup);
        var definitions = SemanticDefinitions.Collect(method);
        var multiLane = CollectMultiLaneLocals(method, parts);
        // 投 lane（`v.x` → 构造实参）把局部的定义式拼进使用点：只拼在那一句处重算仍是同一个值的定义。RopeVisual 约束求解的
        // else 臂先写 `_pos[i].y`、再读 `delta.y`，delta 的定义里读的是写之前的 `_pos[i].y`，拼过去就读成了新值。
        // 带调用的定义照样看得见（投构造实参那条自己挡调用），所以用 DefinitionsAt 而不是 CopyableDefinitionsAt。
        var stability = new SemanticValueStability(method);
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var changed = false;
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            for (var index = 0; index < block.Statements.Length; index++)
            {
                var statement = block.Statements[index];
                var stable = stability.DefinitionsAt(definitions, block.Id, index);
                // 仅在读位置展开 lane 投影（StatementReads 保护赋值目标自身及值类型接收者链，绝不把 `v.z = 5f` 误改写成 `a.z = 5f`）。
                var next = SemanticExpressionRewrite.StatementReads(
                    statement,
                    expression => FoldLeftoverExpression(
                        expression,
                        abi,
                        locals,
                        parts,
                        stable,
                        state));
                if (next is SemanticStatement.Assign { Target: SemanticExpression.Local targetLocal } targetAssign
                    && targetLocal.Type is TypeConstraint.Unknown
                        or TypeConstraint.Conflict
                        or TypeConstraint.ManagedReference { Type: { Namespace: "System", Name: "Object" } }
                    && RetypeLocal(targetLocal, locals) is SemanticExpression.Local retypedTarget
                    && !ReferenceEquals(retypedTarget, targetLocal))
                {
                    next = targetAssign with { Target = retypedTarget };
                }

                next = AdaptScalarAggregateUse(next, locals, stable, multiLane);
                next = ExpandWideReadIntoAggregate(next, abi, locals, parts);
                changed |= !ReferenceEquals(next, statement);
                statements.Add(next);
            }

            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(
                    block.Id,
                    statements.ToImmutable(),
                    block.ExceptionSuccessors);
            }
        }

        return rewritten.Count == 0
            ? method
            : SemanticReachability.KeepReachable(method, rewritten);
    }

    /// <summary>
    /// 能写的存储：局部、形参、静态字段、数组元素；实例字段的接收者是引用（对象）时随便什么表达式都行，
    /// 是值类型时它自己也得能写（<c>a.z + b.z = …</c> 不是存储）。
    /// </summary>
    private static bool IsAssignable(SemanticExpression target) =>
        target switch
        {
            SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.ArrayElement => true,
            SemanticExpression.Field { Receiver: null } => true,
            SemanticExpression.Field { IsStatic: true } => true,
            SemanticExpression.Field { Receiver: { Type: TypeConstraint.ManagedValue } receiver } => IsAssignable(receiver),
            SemanticExpression.Field => true,
            SemanticExpression.RuntimeIntrinsic => true,
            _ => false
        };

    /// <summary>
    /// <c>Quaternion q = default</c>（或任意 HFA 结构体）且之后没有任何整颗重赋值、字段写入，
    /// 也没有把它传进调用，全部 lane 才保持为 0。任何非 Default 的重赋值、<c>out</c> 参数或 <c>q.x = …</c>
    /// 都会改掉这个值，必须立即从零聚合集合中移除（修复静默将已覆盖局部当 0 的正确性缺陷）。
    /// </summary>
    private static HashSet<int> CollectUntouchedZeroAggregates(SemanticMethod method, IAbiLayoutClassifier? abi)
    {
        var zeros = new HashSet<int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local target,
                    Value: SemanticExpression.RuntimeIntrinsic { Name: "Default" or "Uninitialized" }
                }
                && AggregateLaneCount(target.Type, abi) > 1)
            {
                zeros.Add(target.Id);
            }
        }

        if (zeros.Count == 0)
        {
            return zeros;
        }

        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local overwritten,
                    Value: var assignedValue
                }
                && assignedValue is not SemanticExpression.RuntimeIntrinsic { Name: "Default" or "Uninitialized" })
            {
                zeros.Remove(overwritten.Id);
            }

            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Field fieldTarget })
            {
                var current = fieldTarget.Receiver;
                while (current is SemanticExpression.Field nested)
                {
                    current = nested.Receiver;
                }

                if (current is SemanticExpression.Local receiver)
                {
                    zeros.Remove(receiver.Id);
                }
            }

            if (statement is SemanticStatement.StoreIntrinsic storeStatement)
            {
                foreach (var arg in storeStatement.Arguments)
                {
                    foreach (var node in SemanticExpressionWalk.All(arg))
                    {
                        if (node is SemanticExpression.Local storedLocal)
                        {
                            zeros.Remove(storedLocal.Id);
                        }
                    }
                }
            }

            foreach (var expression in SemanticExpressionWalk.All(statement))
            {
                switch (expression)
                {
                    case SemanticExpression.Call call:
                        RemoveLocal(zeros, call.Receiver);
                        RemoveLocals(zeros, call.Arguments);
                        RemoveLocal(zeros, call.StructureReturn);
                        break;
                    case SemanticExpression.NewObject creation:
                        RemoveLocals(zeros, creation.Arguments);
                        break;
                    case SemanticExpression.AddressOf addr:
                        RemoveLocal(zeros, addr.Target);
                        break;
                    case SemanticExpression.RuntimeIntrinsic { Name: ['c', 'a', 'l', 'l', '.', ..] } runtimeCall:
                        RemoveLocals(zeros, runtimeCall.Arguments);
                        break;
                }
            }
        }

        return zeros;
    }

    /// <summary>
    /// 唯一赋值是任意 2/3/4 路 HFA 聚合构造（按 ABI 布局查询，兼容 Unity / System.Numerics / Unity.Mathematics / 自定义结构体），
    /// 局部却还是 object / double。构造已经给出同构浮点聚合类型，声明跟着走，后面的字段访问才是合法字段。
    /// </summary>
    private static Dictionary<int, TypeConstraint> CollectConstructedAggregateTypes(
        SemanticMethod method,
        IAbiLayoutClassifier? abi)
    {
        var types = new Dictionary<int, TypeConstraint>();
        var disqualified = new HashSet<int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is not SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local target,
                    Value: var value
                })
            {
                continue;
            }

            if (disqualified.Contains(target.Id))
            {
                continue;
            }

            if (value is SemanticExpression.Unary { Operator: "cast" or "float_convert", Operand: { } inner })
            {
                value = inner;
            }

            if (value is SemanticExpression.RuntimeIntrinsic { Name: "Default" or "Uninitialized" })
            {
                continue;
            }

            // 比字段宽的连续浮点读（如 `ldr d2, [sample, #position.y]` 一次读走 y、z 两 lane）是同一聚合载体上的多 lane 读，
            // 后续 ExpandWideReadIntoAggregate 会把它展开成 `new Vector2(sample.position.y, sample.position.z)`，不构成标量冲突。
            if (value is SemanticExpression.Field { Type: TypeConstraint.Float { Width: 32 }, Evidence: var wideRead }
                && WideAccessEvidence.Read(wideRead) is { Width: > 4 })
            {
                continue;
            }

            if (value is not SemanticExpression.NewObject created
                || !IsHfaAggregateKey(created.ObjectType, abi)
                || !IsWeakAggregateType(target.Type))
            {
                // 若同一局部存在标量或其他非同型聚合赋值（如一臂 `spineX:f32`，另一臂 `new Vector2(...)`），
                // 绝不可将其整体改型为聚合类型，否则标量臂会退化成 `FromPointer<Vector2>(float)` 且一元运算失去标量类型。
                disqualified.Add(target.Id);
                types.Remove(target.Id);
                continue;
            }

            if (types.TryGetValue(target.Id, out var existing)
                && existing is TypeConstraint.ManagedValue { Type: var existingType }
                && !TypeKey.SameDefinition(existingType, created.ObjectType))
            {
                disqualified.Add(target.Id);
                types.Remove(target.Id);
                continue;
            }

            types[target.Id] = new TypeConstraint.ManagedValue(created.ObjectType, created.Evidence);
        }

        return types;
    }

    private static bool IsWeakAggregateType(TypeConstraint type) =>
        type is TypeConstraint.Unknown
            or TypeConstraint.Conflict
            or TypeConstraint.Float
            or TypeConstraint.ManagedReference { Type: null }
            or TypeConstraint.ManagedReference { Type.Namespace: "System", Type.Name: "Object" };

    private static void RemoveLocals(HashSet<int> zeros, ImmutableArray<SemanticExpression> arguments)
    {
        foreach (var argument in arguments)
        {
            RemoveLocal(zeros, argument);
        }
    }

    private static void RemoveLocal(HashSet<int> zeros, SemanticExpression? expression)
    {
        if (expression is SemanticExpression.Local local)
        {
            zeros.Remove(local.Id);
        }
    }

    private static bool IsHfaAggregateKey(TypeKey key, IAbiLayoutClassifier? abi) =>
        AggregateLaneCount(new TypeConstraint.ManagedValue(key, EvidenceSet.Empty), abi) is >= 2 and <= 4;

    private static int AggregateLaneCount(TypeConstraint type, IAbiLayoutClassifier? abi = null)
    {
        if (abi is not null)
        {
            var count = HomogeneousCount(type, abi);
            if (count > 1)
            {
                return count;
            }
        }

        return type is TypeConstraint.ManagedValue { Type.Name: var name }
            ? name switch
            {
                "Vector2" or "float2" => 2,
                "Vector3" or "float3" => 3,
                "Vector4" or "Quaternion" or "Color" or "float4" or "quaternion" => 4,
                _ => 0
            }
            : 0;
    }

    /// <summary>
    /// leftover 把 <c>new Color(残 lane, v1, …)</c> 收成 <c>v1:Color</c> 之后，
    /// 定义还是 <c>object v1 = load.compound(sp, N)</c>。把这次赋值抬成那颗
    /// 齐次类型，后面的帧槽恢复才认得出 16 字节 HFA 溅出。
    /// </summary>
    private static SemanticMethod RetypeFrameSpillAssigns(
        SemanticMethod method,
        IAbiLayoutClassifier? abi,
        out int retyped)
    {
        retyped = 0;
        var definitions = SemanticDefinitions.Collect(method);
        var hfaUses = new Dictionary<int, TypeConstraint>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            foreach (var expression in SemanticExpressionWalk.All(statement))
            {
                if (expression is SemanticExpression.Local local
                    && HomogeneousCount(local.Type, abi) > 1)
                {
                    hfaUses[local.Id] = local.Type;
                }
            }
        }

        if (hfaUses.Count == 0)
        {
            return method;
        }

        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var changed = false;
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            foreach (var statement in block.Statements)
            {
                if (statement is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local target
                    } assign
                    && hfaUses.TryGetValue(target.Id, out var homogeneous)
                    && IsFrameCompoundLoad(assign.Value, definitions))
                {
                    statements.Add(assign with
                    {
                        Target = target with { Type = homogeneous },
                        Value = WithType(assign.Value, homogeneous)
                    });
                    changed = true;
                    retyped++;
                    continue;
                }

                statements.Add(statement);
            }

            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(
                    block.Id,
                    statements.ToImmutable(),
                    block.ExceptionSuccessors);
            }
        }

        return rewritten.Count == 0
            ? method
            : SemanticReachability.KeepReachable(method, rewritten);
    }

    private static SemanticExpression WithType(SemanticExpression expression, TypeConstraint type) =>
        expression switch
        {
            SemanticExpression.RuntimeIntrinsic load => load with { Type = type },
            SemanticExpression.Local local => local with { Type = type },
            SemanticExpression.Unknown unknown => unknown with { Type = type },
            _ => expression
        };

    private static SemanticExpression FoldLeftoverExpression(
        SemanticExpression expression,
        IAbiLayoutClassifier? abi,
        IReadOnlyDictionary<int, TypeConstraint> locals,
        IValueTypePartLookup? parts,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        LeftoverState state,
        int projectDepth = 0)
    {
        if (expression is SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.compound_part"
            } leftover
            && TryPeelScalarSplatPart(leftover, locals, abi) is { } splat)
        {
            return splat;
        }

        if (expression is SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.compound_part",
                Arguments: [var splatHost, var splatLane]
            } splatPart
            && SemanticConstants.TryInt64(splatLane, out var splatIndex)
            && splatIndex is >= 0 and <= 3
            && TryLaneSplat(
                SemanticDefinitions.Deref(splatHost, definitions),
                locals,
                splatPart.Evidence,
                definitions) is { } broadcast)
        {
            return broadcast;
        }

        // s0 里是标量，mov v.s[1] 把第二个 float 写进同一 d 寄存器：源码是 Vector2。
        // rev64 在每个 64 位半边里对调 32 位 lane，Vector2 就是 x/y 互换。
        if (TryFloatPairInsert(expression, locals, definitions, state, abi) is { } pair)
        {
            return pair;
        }

        if (TryRev64Swap(expression, locals, definitions, state) is { } swapped)
        {
            return swapped;
        }

        // zip/uzp/trn/ext/rev64 只是 128 位寄存器里的 32 位 lane 换位。
        // 操作数已经是 Quaternion / Vector4 / Color 时，结果就是这些分量的构造。
        if (TryMaterializeVectorShuffle(expression, locals, definitions, state) is { } shuffled)
        {
            return shuffled;
        }

        // 结果停在 d/q 寄存器上时整颗换位收不成构造，但按 lane 读仍然是滑窗后的分量。
        if (expression is SemanticExpression.RuntimeIntrinsic { Name: "load.compound_part" } extPart
            && TryPeelExtPart(extPart, abi, locals, expected: null, parts, definitions) is { } extLane)
        {
            return extLane;
        }

        if (expression is SemanticExpression.Local constructed
            && state.ConstructedAggregates.TryGetValue(constructed.Id, out var constructedType)
            && IsWeakAggregateType(constructed.Type))
        {
            return constructed with { Type = constructedType };
        }

        if (expression is SemanticExpression.Unary { Operator: "cast" or "float_convert", Operand: { } numericOperand } numericCast
            && numericCast.Type is TypeConstraint.Float { Width: <= 64 }
            && ProjectScalarAggregateLane(numericOperand, numericCast.Evidence, locals) is { } numericLane
            && !ReferenceEquals(numericLane, numericOperand))
        {
            return DistributeProjectedLane(numericLane, definitions, locals);
        }

        if (expression is SemanticExpression.Unary { Operator: "cast", Operand: { } castOperand } cast
            && cast.Type is TypeConstraint.ManagedValue { Type: { } castType }
            && castType is { Namespace: "UnityEngine" or "System.Numerics" or "Unity.Mathematics", Name: "Quaternion" or "Vector4" or "Color" }
            && castOperand is SemanticExpression.NewObject { Arguments.Length: 4, ObjectType: { Namespace: "UnityEngine" or "System.Numerics" or "Unity.Mathematics", Name: "Quaternion" or "Vector4" or "Color" } } castSource)
        {
            // 这三种 Unity/数值向量类型都是 4 个 float。C# 没有 Vector4 到 Quaternion 的转换，
            // 相同的 lane 序写成目标类型的构造（限定已知向量命名空间，绝不误伤用户自定义同名结构体）。
            return NewHomogeneous(castType, [.. castSource.Arguments], cast.Evidence);
        }

        if (expression is SemanticExpression.Field { Receiver: { } fieldReceiver } field
            && TryLaneOfScalar(fieldReceiver, field, locals) is { } scalarLane)
        {
            return scalarLane;
        }

        if (expression is SemanticExpression.Field { Receiver: SemanticExpression.Local zeroLocal } zeroField
            && state.UntouchedZeroAggregates.Contains(zeroLocal.Id)
            && TryHomogeneousLaneIndex(zeroField.Key.Name, out _))
        {
            return new SemanticExpression.Constant(0f, new TypeConstraint.Float(32, zeroField.Evidence), zeroField.Evidence);
        }

        if (expression is SemanticExpression.Field constructorField
            && TryProjectConstructorLane(constructorField, definitions) is { } projected)
        {
            // 定义里的实参还是折叠前的样子。投出来之后再走一遍，里面的
            // (q * s).x 才能收成 q.x * s。
            return projectDepth > 6
                ? projected
                : RewriteProjected(projected, abi, locals, parts, definitions, state, projectDepth + 1);
        }

        if (expression is SemanticExpression.Field vectorField
            && TryProjectVectorBinaryLane(vectorField, definitions, locals) is { } distributed)
        {
            return distributed;
        }

        if (expression is SemanticExpression.Field { Receiver: { } alignReceiver } alignField
            && TryRealignComponentBinary(alignReceiver, alignField) is { } realigned)
        {
            return realigned;
        }

        if (expression is SemanticExpression.NewObject created)
        {
            if (TryRecoverSpilledHomogeneous(created, abi, definitions) is { } spilled)
            {
                return spilled;
            }

            if (HomogeneousCount(created.Type, abi) > 1)
            {
                var narrowed = NarrowHomogeneousArguments(created.Arguments);
                if (narrowed != created.Arguments)
                {
                    created = created with { Arguments = narrowed };
                }
            }

            if (TryShareMissingLaneFactor(created) is { } scaled)
            {
                return scaled;
            }

            if (TrySplitRepeatedRegisterLanes(created, abi, locals, parts, definitions) is { } split)
            {
                return split;
            }

            return created;
        }

        // ext(q, q, #4*k) 用在标量加减乘除里时，机器只取结果的 lane 0。
        // imm 按 float 滑窗：ext(q, q, 4) 的 lane 0 就是 q 的第二分量。
        // 整颗换位先收成构造之后，标量上下文同样只留第 0 个实参。
        if (expression is SemanticExpression.Binary { Operator: "+f" or "-f" or "*f" or "/f" } floatBinary)
        {
            var left = ScalarizeVectorOperand(floatBinary.Left, abi, locals, parts, definitions);
            var right = ScalarizeVectorOperand(floatBinary.Right, abi, locals, parts, definitions);
            if (floatBinary.Type is TypeConstraint.Float { Width: <= 64 })
            {
                // 标量 fmul 只读 lane 0。`dup` 广播进向量之后，这条 lane 就是被复制的分量。
                left = PeelDefinedLaneSplat(left, locals, definitions, floatBinary.Evidence);
                right = PeelDefinedLaneSplat(right, locals, definitions, floatBinary.Evidence);
                left = UntouchedZeroToFloat(left, floatBinary.Evidence, state);
                right = UntouchedZeroToFloat(right, floatBinary.Evidence, state);
                left = PeelConstructedLane0(left);
                right = PeelConstructedLane0(right);
                // 结果是标量时，机器只用 lane 0。Quaternion 没有 * float，
                // 强转成 float 读到的就是 x（Color 是 r）。
                left = ProjectScalarAggregateLane(left, floatBinary.Evidence, locals);
                right = ProjectScalarAggregateLane(right, floatBinary.Evidence, locals);
                left = DistributeProjectedLane(left, definitions, locals);
                right = DistributeProjectedLane(right, definitions, locals);
            }

            if (!ReferenceEquals(left, floatBinary.Left) || !ReferenceEquals(right, floatBinary.Right))
            {
                return floatBinary with { Left = left, Right = right };
            }
        }

        return expression;
    }

    private static SemanticExpression? TryFloatPairInsert(
        SemanticExpression expression,
        IReadOnlyDictionary<int, TypeConstraint> locals,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        LeftoverState state,
        IAbiLayoutClassifier? abi = null)
    {
        // Vector2 / Vector4 / Quaternion / Color 的分量都是 32 位 float；显式 64 位 lane（`.2d` / `mov v.d[1]`，AccessWidth = 8）绝不能打包成 Vector2。
        // 注意 `mov v.s[1]` 写 32 位 lane 时操作数寄存器常被标成 f64（AccessWidth = 0），下面会经 NarrowFloat32 收窄回 float。
        if (expression is not SemanticExpression.RuntimeIntrinsic { Name: "insert.compound_part" } insert
            || insert.AccessWidth > 4)
        {
            return null;
        }

        if (insert.Arguments is [var aggregate, var lane, var value]
            && SemanticConstants.TryInt64(lane, out var index)
            && index == 1
            && IsScalarFloat32(aggregate, locals)
            && IsFloatLaneValue(InsertedLane(value, insert.Evidence), locals))
        {
            var inserted = InsertedLane(value, insert.Evidence);
            // 若 insert 本身已携带明确的非 UnityEngine 二元浮点值类型（如 Unity.Mathematics.float2 / System.Numerics.Vector2 / 自定义二元结构体），保留之；
            // 否则才回落到 WellKnownVector2。
            var pairType = insert.Type is TypeConstraint.ManagedValue { Type: var explicitPair }
                && explicitPair.Name is "float2" or "Vector2"
                    ? explicitPair
                    : insert.Type is TypeConstraint.ManagedValue { Type: var customPair }
                        && customPair != WellKnownVector2
                        && HomogeneousCount(insert.Type, abi) == 2
                        ? customPair
                        : WellKnownVector2;
            // d 寄存器上的 float 常被标成 double。mov v.s[1] 只写入 32 位 lane。
            return NewHomogeneous(
                pairType,
                [NarrowFloat32(aggregate, insert.Evidence, locals), NarrowFloat32(inserted, insert.Evidence, locals)],
                insert.Evidence);
        }

        if (insert.Arguments is [var baseAggregate, var writtenLane, var writtenValue]
            && SemanticConstants.TryInt64(writtenLane, out var writtenIndex)
            && writtenIndex is >= 0 and <= 3
            && IsFloatLaneValue(InsertedLane(writtenValue, insert.Evidence), locals))
        {
            var inserted = InsertedLane(writtenValue, insert.Evidence);
            var host = SemanticDefinitions.Deref(baseAggregate, definitions);
            var packed = host is SemanticExpression.NewObject
            {
                Arguments.Length: 4,
                ObjectType.Name: "Quaternion" or "Vector4" or "Color" or "float4"
            } existing
                ? existing
                : TryMaterializeVectorShuffle(host, locals, definitions, state) as SemanticExpression.NewObject;
            if (packed is { Arguments.Length: 4 })
            {
                var arguments = packed.Arguments.ToArray();
                arguments[writtenIndex] = NarrowFloat32(inserted, insert.Evidence, locals);
                return packed with { Arguments = [.. arguments] };
            }
        }

        var written = new Dictionary<long, SemanticExpression>();
        var seed = CollectInsertedLanes(insert, written, definitions);
        if (seed is SemanticExpression.NewObject { ObjectType: var seedType, Arguments: [var x, var y] }
            && seedType.Name is "Vector2" or "float2"
            && written.TryGetValue(2, out var z))
        {
            var quadType = insert.Type is TypeConstraint.ManagedValue { Type: var explicitQuad }
                && HomogeneousCount(insert.Type, abi) == 4
                    ? explicitQuad
                    : seedType.Name == "float2"
                        ? seedType with { Name = "float4" }
                        : seedType.Namespace == "System.Numerics"
                            ? seedType with { Name = "Vector4" }
                            : WellKnownVector4;
            var zLane = InsertedLane(z, insert.Evidence);
            if (written.TryGetValue(3, out var w))
            {
                var wLane = InsertedLane(w, insert.Evidence);
                if (IsFloatLane(zLane, locals) && IsFloatLane(wLane, locals))
                {
                    return NewHomogeneous(
                        quadType,
                        [
                            x,
                            y,
                            NarrowFloat32(zLane, insert.Evidence, locals),
                            NarrowFloat32(wLane, insert.Evidence, locals)
                        ],
                        insert.Evidence);
                }
            }
            else if (written.Count == 1 && IsFloatLane(zLane, locals))
            {
                // ARM64 上 Vector2 存于 64 位 d 寄存器（高 64 位恒为 0），ins v.s[2], sN 写第 2 路后第 3 路严格为 0f。
                var zero = new SemanticExpression.Constant(0f, new TypeConstraint.Float(32, insert.Evidence), insert.Evidence);
                return NewHomogeneous(
                    quadType,
                    [
                        x,
                        y,
                        NarrowFloat32(zLane, insert.Evidence, locals),
                        zero
                    ],
                    insert.Evidence);
            }
        }

        return null;
    }

    /// <summary>
    /// <c>mov Vd.S[i], Vn.S[0]</c> 写入的是源寄存器的 lane 0。
    /// 源已经定成 Quaternion / Vector 时，这一条就是 <c>.x</c>（Color 是 <c>.r</c>）。
    /// </summary>
    private static SemanticExpression InsertedLane(SemanticExpression value, EvidenceSet evidence)
    {
        if (value.Type is TypeConstraint.ManagedValue { Type: { } key }
            && ScalarLaneName(key.Name) is { } name)
        {
            return new SemanticExpression.Field(
                new FieldKey(key, name),
                value,
                false,
                new TypeConstraint.Float(32, evidence),
                evidence);
        }

        return value;
    }

    private static SemanticExpression? TryRev64Swap(
        SemanticExpression expression,
        IReadOnlyDictionary<int, TypeConstraint> locals,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        LeftoverState state)
    {
        if (expression is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "arm64.rev64",
                Arguments: [var value, ..]
            })
        {
            return null;
        }

        var host = SemanticDefinitions.Deref(value, definitions);
        if (TryFloatPairInsert(host, locals, definitions, state) is SemanticExpression.NewObject { ObjectType.Name: "Vector2" } inserted)
        {
            host = inserted;
        }

        if (host is SemanticExpression.NewObject { ObjectType.Name: "Vector2", Arguments: [var x, var y] } vector)
        {
            return vector with { Arguments = [y, x] };
        }

        return null;
    }

    private static SemanticExpression NewHomogeneous(
        TypeKey type,
        SemanticExpression[] arguments,
        EvidenceSet evidence) =>
        new SemanticExpression.NewObject(
            type,
            [.. arguments],
            new TypeConstraint.ManagedValue(type, evidence),
            evidence);

    /// <summary>
    /// 128 位换位的四条 lane 都能落到已知 HFA 分量时，写成构造。
    /// 解不出的寄存器保持原样，避免把一条 invoke 拆成四条 <c>load.compound_part</c>。
    /// </summary>
    private static SemanticExpression? TryMaterializeVectorShuffle(
        SemanticExpression expression,
        IReadOnlyDictionary<int, TypeConstraint> locals,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        LeftoverState state)
    {
        if (expression is not SemanticExpression.RuntimeIntrinsic intrinsic
            || !TryShuffleSources(intrinsic, out var read))
        {
            return null;
        }

        var type = ShuffleResultType(intrinsic, locals) ?? WellKnownVector4;

        var lanes = new SemanticExpression[4];
        for (var index = 0; index < 4; index++)
        {
            if (read(index) is not { } mapped
                || ResolveShuffleLane(mapped.Source, mapped.Lane, locals, definitions, intrinsic.Evidence, 0, state) is not { } lane
                || !IsFloatLane(lane, locals))
            {
                return null;
            }

            lanes[index] = lane;
        }

        return NewHomogeneous(type, lanes, intrinsic.Evidence);
    }

    private static bool TryShuffleSources(
        SemanticExpression.RuntimeIntrinsic intrinsic,
        out Func<int, (SemanticExpression Source, int Lane)?> read)
    {
        read = null!;
        if (intrinsic.Name == "arm64.ext"
            && TryExtOperands(intrinsic, definitions: null, out var left, out var right, out var shift))
        {
            read = index =>
            {
                var source = index + shift;
                if (source > 7)
                {
                    return null;
                }

                return source < 4 ? (left, source) : (right, source - 4);
            };
            return true;
        }

        if (TryPermuteOperands(intrinsic, out var mnemonic, out var permuteLeft, out var permuteRight))
        {
            read = index => TryMapPermuteLane(
                mnemonic,
                index,
                permuteLeft,
                permuteRight,
                out var source,
                out var sourceLane)
                ? (source, sourceLane)
                : null;
            return true;
        }

        if (intrinsic.Name == "arm64.rev64" && intrinsic.Arguments is [var value, ..])
        {
            read = index => index switch
            {
                0 => (value, 1),
                1 => (value, 0),
                2 => (value, 3),
                3 => (value, 2),
                _ => null
            };
            return true;
        }

        return false;
    }

    private static TypeKey? ShuffleResultType(
        SemanticExpression.RuntimeIntrinsic intrinsic,
        IReadOnlyDictionary<int, TypeConstraint> locals)
    {
        TypeKey? found = null;
        foreach (var argument in intrinsic.Arguments)
        {
            if (SemanticConstants.TryInt64(argument, out _))
            {
                continue;
            }

            if (ShuffleTypeOf(argument, locals) is not { } type)
            {
                continue;
            }

            if (found is null)
            {
                found = type;
                continue;
            }

            if (!TypeKey.SameDefinition(found.Value, type))
            {
                return null;
            }
        }

        return found;
    }

    private static TypeKey? ShuffleTypeOf(
        SemanticExpression expression,
        IReadOnlyDictionary<int, TypeConstraint> locals)
    {
        if (expression is SemanticExpression.NewObject created
            && IsFourLaneShuffleType(created.ObjectType.Name))
        {
            return created.ObjectType;
        }

        return TypeOf(expression, locals) is TypeConstraint.ManagedValue { Type: { } key }
            && IsFourLaneShuffleType(key.Name)
                ? key
                : null;
    }

    private static bool IsFourLaneShuffleType(string name) =>
        name is "Quaternion" or "Vector4" or "Color" or "float4" or "quaternion";

    private static SemanticExpression? ResolveShuffleLane(
        SemanticExpression expression,
        int lane,
        IReadOnlyDictionary<int, TypeConstraint> locals,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        EvidenceSet evidence,
        int depth,
        LeftoverState state)
    {
        if (depth > 6 || lane < 0)
        {
            return null;
        }

        var host = SemanticDefinitions.Deref(expression, definitions);
        if (host is SemanticExpression.Unary
            {
                Operator: "cast" or "float_convert",
                Operand: SemanticExpression.NewObject { ObjectType.Name: "Vector2" or "Vector3" or "Vector4" or "Quaternion" or "Color" } castInner
            })
        {
            // 赋给 f128 局部时发射会套一层转换。lane 还是构造实参，不是这个转换。
            return ResolveShuffleLane(castInner, lane, locals, definitions, evidence, depth + 1, state);
        }

        // `dup vd.4s, vn.s[i]` 抬成 lane_splat 之后，换位的每一条 lane 都是同一个分量。
        if (lane <= 3
            && TryLaneSplat(host, locals, evidence, definitions) is { } broadcast)
        {
            return broadcast;
        }

        if (lane <= 3
            && TryFloatPairInsert(host, locals, definitions, state) is SemanticExpression.NewObject
            {
                ObjectType.Name: "Vector2",
                Arguments: [var pairX, var pairY]
            })
        {
            // 两路 Vector2 放进 128 位寄存器时，高 64 位没有别的分量。
            return lane switch
            {
                0 => pairX,
                1 => pairY,
                _ => new SemanticExpression.Constant(0f, new TypeConstraint.Float(32, evidence), evidence)
            };
        }

        if (host is SemanticExpression.NewObject { Arguments: var arguments } created
            && (IsFourLaneShuffleType(created.ObjectType.Name) || created.ObjectType.Name is "Vector2" or "Vector3"))
        {
            return lane < arguments.Length
                ? arguments[lane]
                : new SemanticExpression.Constant(0f, new TypeConstraint.Float(32, evidence), evidence);
        }

        // 标量只占 lane 0。更高 lane 在这颗寄存器里不一定是 0，整颗换位不能靠补 0 来收。
        if (expression is SemanticExpression.Local zeroLocal
            && state.UntouchedZeroAggregates.Contains(zeroLocal.Id))
        {
            return new SemanticExpression.Constant(0f, new TypeConstraint.Float(32, evidence), evidence);
        }

        if (lane == 0 && (IsScalarFloat32(host, locals) || IsScalarFloat32(expression, locals)))
        {
            return host;
        }

        if (host is SemanticExpression.RuntimeIntrinsic { Name: "arm64.ext" } ext
            && TryExtOperands(ext, definitions: null, out var left, out var right, out var shift))
        {
            var source = lane + shift;
            if (source > 7)
            {
                return null;
            }

            return ResolveShuffleLane(
                source < 4 ? left : right,
                source < 4 ? source : source - 4,
                locals,
                definitions,
                evidence,
                depth + 1,
                state);
        }

        if (host is SemanticExpression.RuntimeIntrinsic permute
            && TryPermuteOperands(permute, out var mnemonic, out var permuteLeft, out var permuteRight)
            && TryMapPermuteLane(mnemonic, lane, permuteLeft, permuteRight, out var permuteSource, out var permuteLane))
        {
            return ResolveShuffleLane(
                permuteSource,
                permuteLane,
                locals,
                definitions,
                evidence,
                depth + 1,
                state);
        }

        if (host is SemanticExpression.RuntimeIntrinsic { Name: "arm64.rev64", Arguments: [var reversed, ..] }
            && lane is >= 0 and <= 3)
        {
            var mapped = lane switch { 0 => 1, 1 => 0, 2 => 3, _ => 2 };
            return ResolveShuffleLane(reversed, mapped, locals, definitions, evidence, depth + 1, state);
        }

        var typed = ShuffleTypeOf(expression, locals) ?? ShuffleTypeOf(host, locals);
        if (typed is { } key && LaneName(key.Name, lane) is { } name)
        {
            return new SemanticExpression.Field(
                new FieldKey(key, name),
                expression,
                false,
                new TypeConstraint.Float(32, evidence),
                evidence);
        }

        return null;
    }

    private static bool IsFloatLane(
        SemanticExpression expression,
        IReadOnlyDictionary<int, TypeConstraint> locals)
    {
        if (expression.Type is TypeConstraint.Float { Width: <= 32 })
        {
            return true;
        }

        switch (expression)
        {
            case SemanticExpression.Field:
            case SemanticExpression.Constant:
                return true;
            case SemanticExpression.Binary binary
                when binary.Operator is "+f" or "-f" or "*f" or "/f" or "+" or "-" or "*" or "/":
                return IsFloatLane(binary.Left, locals) && IsFloatLane(binary.Right, locals);
            case SemanticExpression.Unary unary when unary.Operator is "-" or "neg" or "fneg":
                return IsFloatLane(unary.Operand, locals);
            default:
                return IsScalarFloat32(expression, locals);
        }
    }

    private static SemanticExpression UntouchedZeroToFloat(
        SemanticExpression expression,
        EvidenceSet evidence,
        LeftoverState state) =>
        expression is SemanticExpression.Local local
        && state.UntouchedZeroAggregates.Contains(local.Id)
            ? new SemanticExpression.Constant(0f, new TypeConstraint.Float(32, evidence), evidence)
            : expression;

    private static SemanticStatement AdaptScalarAggregateUse(
        SemanticStatement statement,
        IReadOnlyDictionary<int, TypeConstraint> locals,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlySet<int> multiLane)
    {
        if (statement is not SemanticStatement.Assign { Target: { } target, Value: { } value } assign
            || !IsScalarFloatTarget(target, locals)
            // 64 位的浮点局部也可能是一颗 d 寄存器、装着两条 float lane：读过它后面的 lane 就不是标量，赋进来的整颗值不压成首 lane
            // （ScreenSpaceOutline.ComputeComposeRect 返回值的 z、w 合在 v2 里，`v2 = new Vector2(1f, 1f)` 曾被压成 `v2 = 1f`，w 跟着丢了）。
            || target is SemanticExpression.Local { Id: var id } && multiLane.Contains(id))
        {
            return statement;
        }

        var adapted = AdaptScalarAggregateValue(value, assign.Evidence, locals, definitions);
        return ReferenceEquals(adapted, value) ? statement : assign with { Value = adapted };
    }

    /// <summary>
    /// 一次比字段宽的读（降层收成首字段、记下读宽）赋进一颗 N 条 lane 的 HFA 局部：那 N 条 lane 是首字段起、同一颗值里的 N 个相邻 float 字段，
    /// 写成它们的构造（g3 SampleCollection.Travel：<c>ldr d2, [x9, #20]</c> 把 position 的 y、z 读进 Vector2 载体，以前发射成
    /// <c>FromPointer&lt;Vector2&gt;((long)sample.position.y)</c>）。后面的字段不全是 float、或跨出首字段所在的那颗值时不动。
    /// </summary>
    private static SemanticStatement ExpandWideReadIntoAggregate(
        SemanticStatement statement,
        IAbiLayoutClassifier? abi,
        IReadOnlyDictionary<int, TypeConstraint> locals,
        IValueTypePartLookup? parts)
    {
        if (parts is null
            || statement is not SemanticStatement.Assign
            {
                Target: SemanticExpression.Local target,
                Value: SemanticExpression.Field { IsStatic: false, Receiver: { } receiver, Type: TypeConstraint.Float { Width: 32 }, Evidence: var read } first
            } assign
            || WideAccessEvidence.Read(read) is not { Width: var width }
            || (target.Type is TypeConstraint.ManagedValue ? target.Type : TypeOf(target, locals)) is not TypeConstraint.ManagedValue { Type: { } aggregate } targetType
            || HomogeneousCount(targetType, abi) is not (>= 2 and var count)
            || count * 4 != width)
        {
            return statement;
        }

        var owner = first.Key.DeclaringType;
        int? start = null;
        for (var index = 0; index < 64 && parts.FindInstanceFieldByLayoutIndex(owner, index) is { } binding; index++)
        {
            if (binding.Key == first.Key)
            {
                start = index;
                break;
            }
        }

        if (start is not { } at)
        {
            return statement;
        }

        var lanes = new SemanticExpression[count];
        lanes[0] = first;
        for (var lane = 1; lane < count; lane++)
        {
            if (parts.FindInstanceFieldByLayoutIndex(owner, at + lane) is not { Type: TypeConstraint.Float { Width: 32 } } next)
            {
                return statement;
            }

            lanes[lane] = new SemanticExpression.Field(next.Key, receiver, false, next.Type, first.Evidence);
        }

        return assign with { Value = NewHomogeneous(aggregate, lanes, assign.Evidence) };
    }

    /// <summary>读过第 1 条及以后 lane 的局部：<c>load.compound_part(v, k ≥ 1)</c>、按布局不是首字段的分量（<c>v.y</c>），或作为宽存储（<c>AccessWidth ≥ 8</c>）被写回内存的局部。</summary>
    private static HashSet<int> CollectMultiLaneLocals(SemanticMethod method, IValueTypePartLookup? parts)
    {
        var multiLane = new HashSet<int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.StoreIntrinsic { AccessWidth: >= 8, Arguments: [var storedValue, ..] } wideStore)
            {
                if (storedValue is SemanticExpression.Local storedLocal)
                {
                    multiLane.Add(storedLocal.Id);
                }

                if (wideStore.Name == "store.compound" && wideStore.Arguments.Length >= 3 && wideStore.Arguments[1] is SemanticExpression.Local secondStored)
                {
                    multiLane.Add(secondStored.Id);
                }
            }

            foreach (var expression in SemanticExpressionWalk.All(statement))
            {
                switch (expression)
                {
                    case SemanticExpression.RuntimeIntrinsic
                    {
                        Name: "load.compound_part",
                        Arguments: [SemanticExpression.Local local, var lane, ..]
                    } when SemanticConstants.TryInt64(lane, out var index) && index >= 1:
                        multiLane.Add(local.Id);
                        break;
                    case SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.Local local, Key: var key }
                        when parts?.FindInstanceFieldByLayoutIndex(key.DeclaringType, 0) is { } first
                            && !string.Equals(first.Key.Name, key.Name, StringComparison.Ordinal):
                        multiLane.Add(local.Id);
                        break;
                }
            }
        }

        // 原样拷进多 lane 局部的局部也装着那几条 lane（溅到帧上又读回、或寄存器换名之后才读第 1 条 lane：
        // g3 SampleCollection.Travel 的 v2 装着 Vector3 的 y、z，`v2' = v2` 之后才读 lane 1，v2 自己被当成标量，赋进来的
        // `new Vector2(y, z)` 压成了 y，z 丢了）。
        var copies = method.Blocks
            .SelectMany(block => block.Statements)
            .OfType<SemanticStatement.Assign>()
            .Where(assign => assign.Target is SemanticExpression.Local && assign.Value is SemanticExpression.Local)
            .Select(assign => (Target: ((SemanticExpression.Local)assign.Target).Id, Source: ((SemanticExpression.Local)assign.Value).Id))
            .ToList();
        for (var changed = true; changed;)
        {
            changed = false;
            foreach (var (target, source) in copies)
            {
                if (multiLane.Contains(target) && multiLane.Add(source))
                {
                    changed = true;
                }
            }
        }

        return multiLane;
    }

    private static bool IsScalarFloatTarget(
        SemanticExpression target,
        IReadOnlyDictionary<int, TypeConstraint> locals)
    {
        var type = target.Type is TypeConstraint.Float ? target.Type : TypeOf(target, locals);
        return type is TypeConstraint.Float { Width: <= 64 };
    }

    private static SemanticExpression AdaptScalarAggregateValue(
        SemanticExpression value,
        EvidenceSet evidence,
        IReadOnlyDictionary<int, TypeConstraint> locals,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var current = value;
        if (current is SemanticExpression.Unary { Operator: "cast" or "float_convert", Operand: { } inner } cast
            && cast.Type is TypeConstraint.Float { Width: <= 64 })
        {
            current = inner;
        }

        current = PeelDefinedLaneSplat(current, locals, definitions, evidence);
        var projected = ProjectScalarAggregateLane(current, evidence, locals);
        projected = DistributeProjectedLane(projected, definitions, locals);
        return ReferenceEquals(projected, current) ? value : projected;
    }

    private static SemanticExpression DistributeProjectedLane(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, TypeConstraint> locals) =>
        expression is SemanticExpression.Field field
        && TryProjectVectorBinaryLane(field, definitions, locals) is { } distributed
            ? distributed
            : expression;

    private static SemanticExpression ProjectScalarAggregateLane(
        SemanticExpression expression,
        EvidenceSet evidence,
        IReadOnlyDictionary<int, TypeConstraint> locals)
    {
        var type = expression.Type is TypeConstraint.ManagedValue
            ? expression.Type
            : TypeOf(expression, locals);
        if (type is not TypeConstraint.ManagedValue { Type: { } key }
            || ScalarLaneName(key.Name) is not { } name)
        {
            return expression;
        }

        return new SemanticExpression.Field(
            new FieldKey(key, name),
            expression,
            false,
            new TypeConstraint.Float(32, evidence),
            evidence);
    }

    private static string? ScalarLaneName(string name) => name switch
    {
        "Vector2" or "Vector3" or "Vector4" or "Quaternion" => "x",
        "Color" => "r",
        _ => null
    };

    private static SemanticExpression PeelConstructedLane0(SemanticExpression expression) =>
        expression is SemanticExpression.NewObject
        {
            ObjectType.Name: "Quaternion" or "Vector4" or "Color",
            Arguments: [var lane, ..]
        }
            ? lane
            : expression;

    private static SemanticExpression PeelDefinedLaneSplat(
        SemanticExpression expression,
        IReadOnlyDictionary<int, TypeConstraint> locals,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        EvidenceSet evidence) =>
        TryLaneSplat(
            SemanticDefinitions.Deref(expression, definitions),
            locals,
            evidence,
            definitions)
        ?? expression;

    /// <summary>
    /// <c>dup Vd.4S, Vn.S[i]</c> 的结果。标量读取和换位都重复这一条 lane，
    /// 不是把源寄存器的其它 lane 补 0。2020–6000 的 ARM64 都是这条指令。
    /// </summary>
    private static SemanticExpression? TryLaneSplat(
        SemanticExpression expression,
        IReadOnlyDictionary<int, TypeConstraint> locals,
        EvidenceSet evidence,
        IReadOnlyDictionary<int, SemanticExpression>? definitions = null,
        int depth = 0)
    {
        if (depth > 6)
        {
            return null;
        }

        var current = definitions is null
            ? expression
            : SemanticDefinitions.Deref(expression, definitions);


        // splat 链：`smax(标量, splat(1))`、`add(splat(x), splat(y))`、`float_convert(splat(x))`
        // ——lane 级运算的操作数逐条相等，结果自然也逐条相等，所以整条链的"广播值"
        // 就是把同一串运算作用在各自的广播值上。
        //
        // clang 把标量算术放进向量寄存器时就长这样（`dup` 出 splat，再 `smax`/`umax`/`mul`）。
        // 只认直接 splat 的话，`load.compound_part(链, k)` 会被当成"64 位标量的高半"读——
        // 语义错，还白留一条 invoke。判据只有"每个实参能不能拿到广播值"，
        // 与脚本、类型名、指令形状、Unity 版本（2020–6000 的 dup / lane 运算语义一致）无关。

        if (current is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "arm64.lane_splat",
                Arguments: [var broadcast]
            })
        {
            return null;
        }

        if (broadcast is SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.compound_part",
                Arguments: [var aggregate, var index]
            }
            && SemanticConstants.TryInt64(index, out var part)
            && part is >= 0 and <= 3
            && ShuffleTypeOf(aggregate, locals) is { } key
            && LaneName(key.Name, (int)part) is { } name)
        {
            return new SemanticExpression.Field(
                new FieldKey(key, name),
                aggregate,
                false,
                new TypeConstraint.Float(32, evidence),
                evidence);
        }

        // 解不开的换位 / 抽取留在原处。收成构造会把一条 invoke 拆成四条 load.compound_part。
        if (broadcast is SemanticExpression.RuntimeIntrinsic)
        {
            return null;
        }

        if (IsFloatLane(broadcast, locals))
        {
            return broadcast;
        }

        // `dup v.4s, vN.s[0]` 的源是一颗**值类型**（Vector3 / Quaternion / Color）：
        // 广播出去的是它的**第 0 个分量**。留成 `load.compound_part(X, 0)`，
        // 由 lane 折叠那条路收成 `X.x`（实测 `RopeVisual::BuildTubeMesh`：
        // `insert(lane_splat(v4), 0, v3)` 之后再读 lane 1，修前留成 load.compound_part 残留）。
        if (broadcast.Type is TypeConstraint.ManagedValue)
        {
            return CompoundPart(
                broadcast,
                0,
                new TypeConstraint.Float(32, evidence),
                evidence);
        }

        return IsFloatLaneValue(broadcast, locals)
            ? NarrowFloat32(broadcast, evidence, locals)
            : null;
    }



    private static SemanticExpression ScalarizeVectorOperand(
        SemanticExpression operand,
        IAbiLayoutClassifier? abi,
        IReadOnlyDictionary<int, TypeConstraint> locals,
        IValueTypePartLookup? parts,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (!TryExtOperands(operand, definitions, out var left, out var right, out var shift))
        {
            return operand;
        }

        var element = new TypeConstraint.Float(32, operand.Evidence);
        var lane = ExtLane(left, right, shift, 0, element, operand.Evidence);
        return lane is SemanticExpression.RuntimeIntrinsic part
            ? TryPackedLane(part, abi, locals, expected: null, parts, definitions) ?? lane
            : lane;
    }

    /// <summary>
    /// <c>new Quaternion(v, v, z, v)</c>：v 不是标量，缺的 lane 被整颗寄存器填上了。
    /// 第 i 个重复实参是 <c>v</c> 的第 i 个分量。四路都是同一寄存器时就是这颗值。
    /// </summary>
    private static SemanticExpression? TrySplitRepeatedRegisterLanes(
        SemanticExpression.NewObject created,
        IAbiLayoutClassifier? abi,
        IReadOnlyDictionary<int, TypeConstraint> locals,
        IValueTypePartLookup? parts,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (created.Arguments.Length < 3
            || created.ObjectType.Name is not ("Quaternion" or "Vector3" or "Vector4" or "Color"))
        {
            return null;
        }

        var first = created.Arguments[0];
        if (IsScalarFloat32(first, locals))
        {
            return null;
        }

        var repeated = 0;
        for (var index = 1; index < created.Arguments.Length; index++)
        {
            if (SameRegister(created.Arguments[index], first))
            {
                repeated++;
            }
        }

        if (repeated < 1)
        {
            return null;
        }

        var host = TypeKeyOf(TypeOf(first, locals)) is null && created.Type is TypeConstraint.ManagedValue
            ? first with { Type = created.Type }
            : first;
        var element = new TypeConstraint.Float(32, created.Evidence);
        var arguments = created.Arguments.ToArray();
        for (var index = 0; index < arguments.Length; index++)
        {
            if (index != 0 && !SameRegister(arguments[index], first))
            {
                continue;
            }

            var lane = CompoundPart(host, index, element, created.Evidence);
            arguments[index] = lane is SemanticExpression.RuntimeIntrinsic part
                ? TryPackedLane(part, abi, locals, expected: null, parts, definitions) ?? lane
                : lane;
        }

        if (TryHostOfAllLanes(arguments, out var whole))
        {
            return TypeKeyOf(whole.Type) is not null ? whole : whole with { Type = created.Type };
        }

        return created with { Arguments = [.. arguments] };
    }

    private static bool TryHostOfAllLanes(
        SemanticExpression[] arguments,
        out SemanticExpression host)
    {
        host = null!;
        SemanticExpression? found = null;
        for (var index = 0; index < arguments.Length; index++)
        {
            if (!TryLaneHost(arguments[index], index, out var laneHost))
            {
                return false;
            }

            if (found is null)
            {
                found = laneHost;
                continue;
            }

            if (!SameRegister(found, laneHost))
            {
                return false;
            }
        }

        if (found is null)
        {
            return false;
        }

        host = found;
        return true;
    }

    private static bool TryLaneHost(SemanticExpression argument, int index, out SemanticExpression host)
    {
        host = null!;
        if (argument is SemanticExpression.Field { Receiver: { } receiver } field
            && IsLaneName(field.Key.Name, index))
        {
            host = receiver;
            return true;
        }

        if (argument is SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.compound_part",
                Arguments: [var aggregate, var lane]
            }
            && SemanticConstants.TryInt64(lane, out var part)
            && part == index)
        {
            host = aggregate;
            return true;
        }

        return false;
    }

    private static bool SameRegister(SemanticExpression left, SemanticExpression right)
    {
        if (ReferenceEquals(left, right))
        {
            return true;
        }

        return left is SemanticExpression.Local first
            && right is SemanticExpression.Local second
            && first.Id == second.Id;
    }

    public static SemanticMethod RewriteConstructed(
        SemanticMethod method,
        IAbiLayoutClassifier? abi,
        IValueTypePartLookup? parts = null)
    {
        ArgumentNullException.ThrowIfNull(method);
        method = SinkConstructionsIntoLaneWrites(method, abi);
        method = HoldWholeBeforeLaneReads(method, abi, parts);
        var state = new ConstructedState(
            CollectLostZeroLanes(method),
            LaneUses.Collect(method),
            CollectPackedRegisters(method),
            CollectWideReadLocals(method),
            CollectLocalValues(method),
            parts as IOperatorDeclarationLookup,
            CollectDoubledSplatLocals(method, abi));
        return RewriteConstructedCore(method, abi, parts, state);
    }

    /// <summary>
    /// 4 分量 HFA 拆成高低两个 64 位半块（<c>new T(lo, part(lo, 1), hi, part(hi, 1))</c>）搬运，
    /// 某臂上高低半块装的都是同一条 64 位 2-lane 广播（<c>fmov v0.2s, #1.0</c>：<c>hi = arm64.lane_splat(s)</c> 且 <c>lo = hi</c>，
    /// 典型如 <c>Color.white</c> / <c>Vector4.one</c>）：合回整颗 4 分量 HFA 时 <c>hi</c> 覆盖的是全部 4 条 lane，而非高两路清零。
    /// </summary>
    private static HashSet<int> CollectDoubledSplatLocals(SemanticMethod method, IAbiLayoutClassifier? abi)
    {
        var result = new HashSet<int>();
        if (abi is null)
        {
            return result;
        }

        var splat64Locals = new HashSet<int>();
        var copiedPairs = new HashSet<(int Target, int Source)>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is not SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value })
            {
                continue;
            }

            if (value is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "arm64.lane_splat" or "arm64.dup",
                    Type: TypeConstraint.Float { Width: 64 }
                })
            {
                splat64Locals.Add(target.Id);
            }
            else if (value is SemanticExpression.Local source && source.Id != target.Id)
            {
                copiedPairs.Add((target.Id, source.Id));
            }
        }

        if (splat64Locals.Count == 0 || copiedPairs.Count == 0)
        {
            return result;
        }

        foreach (var expression in method.Blocks
            .SelectMany(block => block.Statements)
            .SelectMany(SemanticExpressionWalk.All))
        {
            if (expression is SemanticExpression.NewObject { Arguments: [SemanticExpression.Local lo, var lo1, SemanticExpression.Local hi, var hi1] } created
                && HomogeneousCount(created.Type, abi) == 4
                && splat64Locals.Contains(hi.Id)
                && copiedPairs.Contains((lo.Id, hi.Id))
                && IsCompoundPartOf(lo1, lo.Id, 1)
                && IsCompoundPartOf(hi1, hi.Id, 1))
            {
                result.Add(hi.Id);
            }
        }

        return result;

        static bool IsCompoundPartOf(SemanticExpression expr, int localId, long expectedLane) =>
            expr is SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.compound_part",
                Arguments: [SemanticExpression.Local host, var laneExpr, ..]
            }
            && host.Id == localId
            && SemanticConstants.TryInt64(laneExpr, out var lane)
            && lane == expectedLane;
    }

    /// <summary>
    /// 收成的整颗运算在 C# 里写得出来：其中每个结果是值类型的四则运算，那个值类型自己声明了对应的运算符
    /// （<c>op_Subtraction(T, T)</c>、<c>op_Division(T, float)</c>……）。Unity 的 Quaternion 没有 +、-、/，
    /// <c>new Quaternion(a.x - b.x, …)</c> 收成 <c>a - b</c> 就编不过；裁剪过的游戏里 metadata 没有的运算符源码也没写过它。
    /// 没有 metadata 可查时照旧。
    /// </summary>
    private static bool DeclaresEveryOperator(
        SemanticExpression expression,
        IOperatorDeclarationLookup? operators)
    {
        if (operators is null)
        {
            return true;
        }

        foreach (var node in SemanticExpressionWalk.All(expression))
        {
            if (node is not SemanticExpression.Binary { Type: TypeConstraint.ManagedValue { Type: var owner } } binary)
            {
                continue;
            }

            var name = binary.Operator switch
            {
                "+" or "+f" => "op_Addition",
                "-" or "-f" => "op_Subtraction",
                "*" or "*f" => "op_Multiply",
                "/" or "/f" => "op_Division",
                _ => null
            };
            if (name is null)
            {
                continue;
            }

            TypeConstraint.Float? Operand(SemanticExpression operand) =>
                operand.Type is TypeConstraint.Float scalar ? scalar : null;
            if (!operators.DeclaresOperator(owner, name, [Operand(binary.Left), Operand(binary.Right)]))
            {
                return false;
            }
        }

        return true;
    }

    /// <summary>
    /// 汇合出来的 v 寄存器局部 L：一臂 <c>L = W</c>（整颗 HFA；按约定 v0 记的是整颗），紧跟着 <c>v1 = L.g</c> 这样读它后几条 lane，
    /// 另一臂只给 L 装第 0 条 lane 的标量（<c>fmov s0, #1.0</c>）。L 随后按标量收成第 0 条 lane，<c>L.g</c> 就成了对 float 取字段
    /// （NameplateController.SetFactionColor 的 <c>g = r.g</c>）。那一臂先把整颗交给一个新局部 T（<c>T = W; L = T</c>），
    /// 同块里在 L 被重写之前读它后几条 lane 的都改读 T。
    /// </summary>
    private static SemanticMethod HoldWholeBeforeLaneReads(SemanticMethod method, IAbiLayoutClassifier? abi, IValueTypePartLookup? parts)
    {
        if (abi is null)
        {
            return method;
        }

        var defined = new Dictionary<int, List<SemanticExpression>>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value }
                && VirtualDispatchFolding.IsSimdRegister(target))
            {
                if (!defined.TryGetValue(target.Id, out var values))
                {
                    defined[target.Id] = values = [];
                }

                values.Add(value);
            }
        }

        // 只装一条 lane 的臂按定义本身认，不按定型：成对读拆出来的 lane（`ldp s3, s0` 的 `compound_part(令牌, 0)`）会被汇合的网定成整颗的类型
        // （MMAim.GetCurrentAim：一臂是 HFA 返回的 Vector2，另几臂是 `_currentAim` 的成对读；以前认不出，`x = PrimaryMovement.x; … x.y`，CS1061）。
        // 一臂是 `insert.compound_part` 打包向量、另一臂是标量算术的循环/状态机局部（UnlockProgressionUI.ProgressionAnimation）：
        // 同样必须把打包臂先放进独立临时量，防止外层汇合成标量 f32 后丢弃高 lane。
        static bool IsLaneRead(SemanticExpression value) => value is SemanticExpression.RuntimeIntrinsic { Name: "load.compound_part" };
        bool IsPackedWhole(SemanticExpression value) =>
            (HomogeneousCount(value.Type, abi) > 1 && !IsLaneRead(value))
            || value is SemanticExpression.RuntimeIntrinsic { Name: "insert.compound_part" };
        var mixed = defined
            .Where(pair => pair.Value.Count > 1
                && pair.Value.Exists(IsPackedWhole)
                && pair.Value.Exists(value => !IsPackedWhole(value) && (value.Type is TypeConstraint.Float || IsLaneRead(value))))
            .Select(pair => pair.Key)
            .ToHashSet();
        if (mixed.Count == 0)
        {
            return method;
        }

        bool ReadsLaterLane(SemanticExpression expression, int id) =>
            expression switch
            {
                SemanticExpression.RuntimeIntrinsic { Name: "load.compound_part", Arguments: [SemanticExpression.Local local, var lane, ..] } =>
                    local.Id == id && SemanticConstants.TryInt64(lane, out var index) && index >= 1,
                SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.Local local, Key: var key } =>
                    local.Id == id
                    && parts?.FindInstanceFieldByLayoutIndex(key.DeclaringType, 0) is { } first
                    && !string.Equals(first.Key.Name, key.Name, StringComparison.Ordinal),
                _ => false
            };

        var nextId = method.Blocks
            .SelectMany(block => block.Statements)
            .SelectMany(SemanticExpressionWalk.All)
            .OfType<SemanticExpression.Local>()
            .Select(local => local.Id)
            .DefaultIfEmpty(-1)
            .Max() + 1;
        var predecessors = Predecessors(method);
        var bodies = method.Blocks.ToDictionary(block => block.Id, block => block.Statements.ToList());
        var touched = new HashSet<int>();
        foreach (var block in method.Blocks)
        {
            var statements = bodies[block.Id];
            for (var index = 0; index < statements.Count; index++)
            {
                if (statements[index] is not SemanticStatement.Assign { Target: SemanticExpression.Local register, Value: var whole } assign
                    || !mixed.Contains(register.Id)
                    || !IsPackedWhole(whole))
                {
                    continue;
                }

                // 从这次赋值往下：同块余下的几句，再沿「唯一后继、且它只有这一个前驱」的直线链往下，到 L 再被赋值为止。
                var span = new List<(int Block, int Position)>();
                var (currentBlock, position) = (block.Id, index + 1);
                var redefined = false;
                for (var hops = 0; hops < 16 && !redefined; hops++)
                {
                    var body = bodies[currentBlock];
                    for (; position < body.Count; position++)
                    {
                        if (body[position] is SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var again } } && again == register.Id)
                        {
                            redefined = true;
                            break;
                        }

                        span.Add((currentBlock, position));
                    }

                    if (redefined
                        || body.Count == 0
                        || body[^1] is not SemanticStatement.Branch { TargetBlock: var successor }
                        || !bodies.ContainsKey(successor)
                        || predecessors.GetValueOrDefault(successor) is not [var only] || only != currentBlock)
                    {
                        break;
                    }

                    (currentBlock, position) = (successor, 0);
                }

                if (!span.Exists(site => SemanticExpressionWalk.All(bodies[site.Block][site.Position]).Any(expression => ReadsLaterLane(expression, register.Id))))
                {
                    continue;
                }

                var held = new SemanticExpression.Local(nextId++, null, whole.Type, whole.Evidence);
                foreach (var (siteBlock, sitePosition) in span)
                {
                    var siteBody = bodies[siteBlock];
                    var replaced = SemanticExpressionRewrite.Statement(siteBody[sitePosition], expression =>
                        ReadsLaterLane(expression, register.Id)
                            ? expression switch
                            {
                                SemanticExpression.RuntimeIntrinsic intrinsic => intrinsic with { Arguments = intrinsic.Arguments.SetItem(0, held) },
                                SemanticExpression.Field field => ReprojectFieldReceiver(field, held, parts),
                                _ => expression
                            }
                            : expression);
                    if (!ReferenceEquals(replaced, siteBody[sitePosition]))
                    {
                        siteBody[sitePosition] = replaced;
                        touched.Add(siteBlock);
                    }
                }

                statements[index] = assign with { Value = held };
                statements.Insert(index, new SemanticStatement.Assign(held, whole, assign.Evidence));
                touched.Add(block.Id);
                index++;
            }
        }

        nextId = HoldWholeAcrossJoins(method, bodies, mixed, abi, parts, ReadsLaterLane, nextId, touched);
        if (touched.Count == 0)
        {
            return method;
        }

        var rewritten = touched.ToDictionary(id => id, id => new SemanticBlock(id, [.. bodies[id]], method.Blocks.First(block => block.Id == id).ExceptionSuccessors));
        return SemanticReachability.KeepReachable(method, rewritten);
    }

    /// <summary>
    /// 上面那一步只沿直线链找读；两臂都是整颗 HFA 的、在汇合之后才读后几条 lane（MMAim.GetCurrentAim：<c>get_PrimaryMovement()</c> /
    /// <c>get_SecondaryMovement()</c> 两条臂汇到同一块，再 <c>fmov s0, s1</c> 取 y）就接不上。按到达定义做：读点上 L 的每个到达定义都是
    /// 同一类型的整颗赋值时，这些赋值都先交给同一个新局部 T（<c>T = W; L = T</c>），读改成读 T——那一点上 T 与 L 是同一个值，改写不改语义。
    /// 有一个到达定义是标量 / lane / 未定义就不动。
    /// </summary>
    private static int HoldWholeAcrossJoins(
        SemanticMethod method,
        Dictionary<int, List<SemanticStatement>> bodies,
        HashSet<int> mixed,
        IAbiLayoutClassifier abi,
        IValueTypePartLookup? parts,
        Func<SemanticExpression, int, bool> readsLaterLane,
        int nextId,
        HashSet<int> touched)
    {
        var predecessors = SemanticFlow.Predecessors(method);
        var order = SemanticFlow.ReversePostOrder(method);
        foreach (var register in mixed)
        {
            // 块出口处 L 的到达定义：(块, 语句下标)；(-1, -1) 是入口的「未定义」。
            var exit = new Dictionary<int, HashSet<(int Block, int Index)>>();
            HashSet<(int, int)> Entry(int block)
            {
                var facts = new HashSet<(int, int)>();
                if (block == method.EntryBlockId)
                {
                    facts.Add((-1, -1));
                }

                foreach (var predecessor in predecessors.GetValueOrDefault(block) ?? [])
                {
                    if (exit.TryGetValue(predecessor, out var out_))
                    {
                        facts.UnionWith(out_);
                    }
                }

                return facts;
            }

            var changed = true;
            for (var round = 0; changed && round < 64; round++)
            {
                changed = false;
                foreach (var id in order)
                {
                    if (!bodies.TryGetValue(id, out var body))
                    {
                        continue;
                    }

                    var state = Entry(id);
                    for (var index = 0; index < body.Count; index++)
                    {
                        if (body[index] is SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var target } } && target == register)
                        {
                            state = [(id, index)];
                        }
                    }

                    if (!exit.TryGetValue(id, out var old) || !old.SetEquals(state))
                    {
                        exit[id] = state;
                        changed = true;
                    }
                }
            }

            // 每个读后几条 lane 的语句：到达定义全是同一类型的整颗赋值时记下。
            var reads = new List<(int Block, int Index)>();
            var wholes = new HashSet<(int Block, int Index)>();
            TypeKey? wholeType = null;
            bool SameWhole(TypeKey valueType)
            {
                if (wholeType is { } known)
                {
                    return TypeKey.SameDefinition(known, valueType);
                }

                wholeType = valueType;
                return true;
            }

            foreach (var id in order)
            {
                if (!bodies.TryGetValue(id, out var body))
                {
                    continue;
                }

                var state = Entry(id);
                for (var index = 0; index < body.Count; index++)
                {
                    if (SemanticExpressionWalk.All(body[index]).Any(expression => readsLaterLane(expression, register))
                        && state.Count > 0
                        && state.All(definition => definition.Item1 >= 0
                            && bodies[definition.Item1][definition.Item2] is SemanticStatement.Assign { Value: var value }
                            && value is not SemanticExpression.RuntimeIntrinsic { Name: "load.compound_part" }
                            && HomogeneousCount(value.Type, abi) > 1
                            && value.Type is TypeConstraint.ManagedValue { Type: var valueType }
                            && SameWhole(valueType)))
                    {
                        reads.Add((id, index));
                        wholes.UnionWith(state);
                    }

                    if (body[index] is SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var target } } && target == register)
                    {
                        state = [(id, index)];
                    }
                }
            }

            if (reads.Count == 0 || wholeType is not { } heldType)
            {
                continue;
            }

            var evidence = ((SemanticStatement.Assign)bodies[wholes.First().Block][wholes.First().Index]).Value.Evidence;
            var held = new SemanticExpression.Local(nextId++, null, new TypeConstraint.ManagedValue(heldType, evidence), evidence);
            foreach (var (block, index) in reads)
            {
                bodies[block][index] = SemanticExpressionRewrite.Statement(bodies[block][index], expression =>
                    readsLaterLane(expression, register)
                        ? expression switch
                        {
                            SemanticExpression.RuntimeIntrinsic intrinsic => intrinsic with { Arguments = intrinsic.Arguments.SetItem(0, held) },
                            SemanticExpression.Field field => ReprojectFieldReceiver(field, held, parts),
                            _ => expression
                        }
                        : expression);
                touched.Add(block);
            }

            // 从后往前插，同一块里的下标不乱。
            foreach (var (block, index) in wholes.OrderByDescending(item => item.Block).ThenByDescending(item => item.Index))
            {
                var assign = (SemanticStatement.Assign)bodies[block][index];
                bodies[block][index] = assign with { Value = held };
                bodies[block].Insert(index, new SemanticStatement.Assign(held, assign.Value, assign.Evidence));
                touched.Add(block);
            }
        }

        return nextId;
    }

    /// <summary>
    /// <c>v = new Vector3(a, b, c); …; v.z = e</c>：构造之后、v 被读之前就改写了一条 lane，此后 v 就是 <c>new Vector3(a, b, e)</c>。
    /// 构造挪到那次 lane 写的位置、把 e 填进去。帧槽恢复出 <c>t = v; t.z = …</c> 再并回一个变量之后常见（AAPCS64 把 Vector3 的
    /// x、y 打进 d 寄存器算，z 另算后单独写进栈槽）：这样后面按分量认 <c>a + b</c> 不必猜那一路，lane 写也不会剩成多余的一句。
    /// 构造挪后求值，中间只许有给别的局部的纯赋值（不提 v、不改构造实参读到的局部、不调用）；e 不能读 v。
    /// </summary>
    private static SemanticMethod SinkConstructionsIntoLaneWrites(SemanticMethod method, IAbiLayoutClassifier? abi)
    {
        if (abi is null)
        {
            return method;
        }

        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var sunk = SinkConstructionsIntoLaneWrites(block.Statements, abi);
            if (sunk != block.Statements)
            {
                rewritten[block.Id] = new SemanticBlock(block.Id, sunk, block.ExceptionSuccessors);
            }
        }

        return rewritten.Count == 0 ? method : SemanticReachability.KeepReachable(method, rewritten);
    }

    private static ImmutableArray<SemanticStatement> SinkConstructionsIntoLaneWrites(
        ImmutableArray<SemanticStatement> statements,
        IAbiLayoutClassifier abi)
    {
        var current = statements;
        for (var index = 0; index < current.Length; index++)
        {
            if (current[index] is not SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local constructed,
                    Value: SemanticExpression.NewObject created
                } construction
                || HomogeneousCount(created.Type, abi) is var count && (count <= 1 || count != created.Arguments.Length))
            {
                continue;
            }

            var reads = SemanticExpressionWalk.All(created)
                .OfType<SemanticExpression.Local>()
                .Select(local => local.Id)
                .ToHashSet();
            for (var next = index + 1; next < current.Length; next++)
            {
                var statement = current[next];
                if (statement is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Field { Receiver: SemanticExpression.Local receiver } lane,
                        Value: var value
                    }
                    && receiver.Id == constructed.Id
                    && TryHomogeneousLaneIndex(lane.Key.Name, out var laneIndex)
                    && laneIndex < count
                    && !Mentions(value, constructed.Id))
                {
                    var filled = construction with
                    {
                        Value = created with { Arguments = created.Arguments.SetItem(laneIndex, value) }
                    };
                    current = current.SetItem(next, filled).RemoveAt(index);
                    // 挪过去的构造还可能接着被改下一条 lane：从它的新位置再看一遍。
                    index--;
                    break;
                }

                if (statement is not SemanticStatement.Assign { Target: SemanticExpression.Local other, Value: var otherValue }
                    || other.Id == constructed.Id
                    || reads.Contains(other.Id)
                    || Mentions(otherValue, constructed.Id)
                    || SemanticExpressionWalk.All(otherValue).Any(IsEffect))
                {
                    break;
                }
            }
        }

        return current;

        static bool Mentions(SemanticExpression expression, int id) =>
            SemanticExpressionWalk.All(expression).Any(item => item is SemanticExpression.Local { Id: var seen } && seen == id);

        static bool IsEffect(SemanticExpression expression) =>
            expression is SemanticExpression.Call or SemanticExpression.NewObject or SemanticExpression.NewArray or SemanticExpression.Await
            || expression is SemanticExpression.RuntimeIntrinsic intrinsic && intrinsic.Name.StartsWith("call.", StringComparison.Ordinal);
    }

    /// <summary>IL2CPP_TRACE_HFAPACK=&lt;方法名片段&gt;：这一趟逐句改写前后（只打印方法名含该片段的）。</summary>
    private static readonly string? TracePack = Environment.GetEnvironmentVariable("IL2CPP_TRACE_HFAPACK") is { Length: > 0 } filter ? filter : null;

    private static SemanticMethod RewriteConstructedCore(
        SemanticMethod method,
        IAbiLayoutClassifier? abi,
        IValueTypePartLookup? parts,
        ConstructedState state)
    {
        var locals = CollectResultTypes(method, abi, state.Operators);
        var definitions = SemanticDefinitions.Collect(method);
        // 按 lane 改写会把局部的定义式拼进使用点；只拼那一句处重算仍是同一个值的定义。
        var stability = new SemanticValueStability(method);
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var changed = false;
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            for (var index = 0; index < block.Statements.Length; index++)
            {
                var statement = block.Statements[index];
                var next = RewriteStatement(
                    statement,
                    abi,
                    locals,
                    method.ReturnType,
                    parts,
                    stability.CopyableDefinitionsAt(definitions, block.Id, index),
                    state);
                changed |= !ReferenceEquals(next, statement);
                if (TracePack is { } traced && !ReferenceEquals(next, statement) && method.Method.ToString().Contains(traced, StringComparison.Ordinal))
                {
                    Console.Error.WriteLine($"[hfapack] B{block.Id}[{index}] {SemanticDump.Statement(statement)}\n    => {SemanticDump.Statement(next)}");
                }

                statements.Add(next);
            }

            var completed = PackComponentFieldStores(
                CompletePartialHfaStores(statements.ToImmutable(), abi, definitions, state),
                abi,
                definitions);
            changed |= !completed.Equals(statements.ToImmutable());
            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(
                    block.Id,
                    completed,
                    block.ExceptionSuccessors);
            }
        }

        var packed = rewritten.Count == 0
            ? method
            : SemanticReachability.KeepReachable(method, rewritten);
        return SpliceUnwrittenVectorTail(packed, abi, operators: state.Operators);
    }

    /// <summary>
    /// <c>movi d; mov.s[0]; fdiv v.2s</c> 只写出两路。φ 的另一臂若是
    /// <c>Vector3</c>，缺的第 3 路会被收成 <c>load.compound_part(seed, 2)</c>，
    /// 那是 q 寄存器里没写过的残值。只写了 lane 0 时，y/z 则直接是整数 0。
    /// 同一块（或直接前驱）里用同一个除数做的标量 <c>fdiv</c> 才是这一路。
    /// xy 已是 <c>a + b * s</c>、z 仍是底座 lane 时，同块里
    /// <c>z + (分量 * 标量)</c> 才是写进下一颗 s 寄存器的第三路。
    /// 和 Unity / metadata 版本无关。
    /// </summary>
    private static SemanticMethod SpliceUnwrittenVectorTail(
        SemanticMethod method,
        IAbiLayoutClassifier? abi,
        int round = 0,
        IOperatorDeclarationLookup? operators = null)
    {
        var definitions = SemanticDefinitions.Collect(method);
        var locals = CollectResultTypes(method, abi, operators);
        var predecessors = Predecessors(method);
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var changed = false;
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            foreach (var statement in block.Statements)
            {
                if (statement is SemanticStatement.Assign
                    {
                        Value: SemanticExpression.NewObject { Arguments.Length: 3 } created
                    } assign
                    && HomogeneousCount(created.Type, abi) == 3
                    && (IsUnwrittenHighLane(created.Arguments[2], abi, locals, definitions)
                        || IsZeroTailOfATwoLaneDivide(created, definitions))
                    && DivisionDivisor(created.Arguments[0]) is { } divisor
                    && TrySiblingScalarDivide(
                        block,
                        predecessors,
                        method,
                        divisor,
                        created.Arguments[0],
                        created.Arguments[1],
                        definitions) is { } tail)
                {
                    changed = true;
                    statements.Add(assign with
                    {
                        Value = created with
                        {
                            Arguments = [created.Arguments[0], created.Arguments[1], tail]
                        }
                    });
                    continue;
                }

                if (TrySpliceScalarUpdate(statement, block, abi, definitions) is { } updated)
                {
                    changed = true;
                    statements.Add(updated);
                    continue;
                }

                statements.Add(statement);
            }

            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(
                    block.Id,
                    statements.ToImmutable(),
                    block.ExceptionSuccessors);
            }
        }

        var spliced = rewritten.Count == 0
            ? method
            : SemanticReachability.KeepReachable(method, rewritten);
        // 下一颗构造的 z 指着刚补上的标量，要再走一趟才接得上 up * lane。
        return round >= 2 || ReferenceEquals(spliced, method)
            ? spliced
            : SpliceUnwrittenVectorTail(spliced, abi, round + 1);
    }

    private static Dictionary<int, List<int>> Predecessors(SemanticMethod method)
    {
        var predecessors = new Dictionary<int, List<int>>();
        foreach (var block in method.Blocks)
        {
            foreach (var statement in block.Statements)
            {
                switch (statement)
                {
                    case SemanticStatement.Branch branch:
                        AddPredecessor(predecessors, branch.TargetBlock, block.Id);
                        break;
                    case SemanticStatement.ConditionalBranch conditional:
                        AddPredecessor(predecessors, conditional.TrueBlock, block.Id);
                        AddPredecessor(predecessors, conditional.FalseBlock, block.Id);
                        break;
                }
            }
        }

        return predecessors;
    }

    private static void AddPredecessor(
        Dictionary<int, List<int>> predecessors,
        int target,
        int source)
    {
        if (!predecessors.TryGetValue(target, out var sources))
        {
            sources = [];
            predecessors[target] = sources;
        }

        if (!sources.Contains(source))
        {
            sources.Add(source);
        }
    }

    /// <summary>
    /// <c>fdiv v.2s</c> 只覆盖 xy。y 仍是 0、或也是同一除数上的除法时，
    /// 构造里的整数 0 不是源码写的 z，而是没写进这颗寄存器的第三路。
    /// </summary>
    private static bool IsZeroTailOfATwoLaneDivide(
        SemanticExpression.NewObject created,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var lane1 = SemanticDefinitions.Deref(created.Arguments[1], definitions);
        var lane2 = SemanticDefinitions.Deref(created.Arguments[2], definitions);
        return IsPlaceholderComponent(lane2)
            && (IsPlaceholderComponent(lane1) || DivisionDivisor(lane1) is not null);
    }

    private static SemanticStatement? TrySpliceScalarUpdate(
        SemanticStatement statement,
        SemanticBlock block,
        IAbiLayoutClassifier? abi,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (statement is not SemanticStatement.Assign
            {
                Value: SemanticExpression.NewObject { Arguments.Length: 3 } created
            } assign
            || HomogeneousCount(created.Type, abi) != 3
            || (!IsComponentAdd(created.Arguments[0], definitions)
                && !IsComponentAdd(created.Arguments[1], definitions))
            || TrySiblingScalarUpdate(block, created.Arguments[2], definitions) is not { } updated)
        {
            return null;
        }

        // 标量 fmul 读的是 s 寄存器，也就是 q 的 lane 0。整颗 f128 乘进 z
        // 会在发射里变成 double。
        updated = NarrowWideScale(updated);
        return assign with
        {
            Value = created with
            {
                Arguments = [created.Arguments[0], created.Arguments[1], updated]
            }
        };
    }

    private static SemanticExpression NarrowWideScale(SemanticExpression expression)
    {
        if (expression is not SemanticExpression.Binary binary || !IsAddOrSub(binary.Operator, out _))
        {
            return expression;
        }

        var left = NarrowWideFactor(binary.Left);
        var right = NarrowWideFactor(binary.Right);
        return ReferenceEquals(left, binary.Left) && ReferenceEquals(right, binary.Right)
            ? expression
            : binary with { Left = left, Right = right };
    }

    private static SemanticExpression NarrowWideFactor(SemanticExpression expression)
    {
        if (expression is not SemanticExpression.Binary { Operator: "*" or "*f" } factor)
        {
            return expression;
        }

        var element = new TypeConstraint.Float(32, factor.Evidence);
        if (factor.Left.Type is TypeConstraint.Float { Width: >= 128 }
            && factor.Right.Type is TypeConstraint.Float { Width: <= 32 })
        {
            return factor with
            {
                Left = CompoundPart(factor.Left, 0, element, factor.Evidence),
                Type = element
            };
        }

        if (factor.Right.Type is TypeConstraint.Float { Width: >= 128 }
            && factor.Left.Type is TypeConstraint.Float { Width: <= 32 })
        {
            return factor with
            {
                Right = CompoundPart(factor.Right, 0, element, factor.Evidence),
                Type = element
            };
        }

        return expression;
    }

    /// <summary>
    /// xy 已经是加法，z 还停在底座上。同块里唯一一条
    /// <c>这路 z + (分量 * 标量)</c> 是写进下一颗 s 寄存器的第三路。
    /// </summary>
    private static SemanticExpression? TrySiblingScalarUpdate(
        SemanticBlock block,
        SemanticExpression stale,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        SemanticExpression? found = null;
        foreach (var statement in block.Statements)
        {
            if (statement is not SemanticStatement.Assign
                {
                    Value: SemanticExpression.Binary binary
                }
                || !IsAddOrSub(binary.Operator, out _))
            {
                continue;
            }

            var candidate = NarrowWideScale(binary);
            if (SemanticDefinitions.StructurallyEqual(candidate, stale))
            {
                continue;
            }

            var scale = SameStaleLane(stale, binary.Left, definitions)
                && IsScaleTerm(binary.Right, definitions)
                    ? candidate
                    : SameStaleLane(stale, binary.Right, definitions)
                        && IsScaleTerm(binary.Left, definitions)
                        ? candidate
                        : null;
            if (scale is null)
            {
                continue;
            }

            if (found is not null)
            {
                return null;
            }

            found = scale;
        }

        return found;
    }

    private static bool IsComponentAdd(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        expression = SemanticDefinitions.Deref(expression, definitions);
        return expression is SemanticExpression.Binary binary
            && IsAddOrSub(binary.Operator, out _);
    }

    /// <summary>
    /// 乘法，或乘法结果的某一 lane。纯 <c>z + z</c> 不是系数。
    /// </summary>
    private static bool IsScaleTerm(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var seen = new HashSet<int>();
        for (var depth = 0; depth < 6; depth++)
        {
            if (expression is SemanticExpression.Local local
                && seen.Add(local.Id)
                && definitions.TryGetValue(local.Id, out var defined))
            {
                expression = defined;
                continue;
            }

            if (expression is SemanticExpression.Binary { Operator: "*" or "*f" })
            {
                return true;
            }

            if (expression is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.compound_part",
                    Arguments: [var host, ..]
                })
            {
                expression = host;
                continue;
            }

            return false;
        }

        return false;
    }

    private static bool SameStaleLane(
        SemanticExpression left,
        SemanticExpression right,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        left = PeelDefinedHighLane(left, definitions);
        right = PeelDefinedHighLane(right, definitions);
        if (SemanticDefinitions.StructurallyEqual(left, right))
        {
            return true;
        }

        if (!TryComponentLane(left, out var leftHost, out var leftIndex)
            || !TryComponentLane(right, out var rightHost, out var rightIndex)
            || leftIndex != rightIndex)
        {
            return false;
        }

        var leftBase = SemanticDefinitions.Deref(leftHost, definitions);
        var rightBase = SemanticDefinitions.Deref(rightHost, definitions);
        return SameSource(leftBase, rightBase)
            || SemanticDefinitions.StructurallyEqual(leftBase, rightBase);
    }

    private static SemanticExpression PeelDefinedHighLane(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        for (var depth = 0; depth < 6; depth++)
        {
            expression = SemanticDefinitions.Deref(expression, definitions);
            if (expression is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.compound_part",
                    Arguments: [var host, var index]
                }
                && SemanticConstants.TryInt64(index, out var part))
            {
                var peeled = SemanticDefinitions.Deref(host, definitions);
                if (peeled is SemanticExpression.NewObject created
                    && part >= 0
                    && part < created.Arguments.Length)
                {
                    expression = created.Arguments[(int)part];
                    continue;
                }

                return expression;
            }

            if (expression is SemanticExpression.Field { Key.Name: var name, Receiver: { } receiver }
                && ComponentLaneIndex(name) is int lane)
            {
                var peeled = SemanticDefinitions.Deref(receiver, definitions);
                if (peeled is SemanticExpression.NewObject created
                    && lane >= 0
                    && lane < created.Arguments.Length)
                {
                    expression = created.Arguments[lane];
                    continue;
                }

                return expression;
            }

            return expression;
        }

        return expression;
    }

    private static bool TryComponentLane(
        SemanticExpression expression,
        out SemanticExpression host,
        out int index)
    {
        if (expression is SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.compound_part",
                Arguments: [var aggregate, var lane]
            }
            && SemanticConstants.TryInt64(lane, out var part)
            && part is >= 0 and <= 3)
        {
            host = aggregate;
            index = (int)part;
            return true;
        }

        if (expression is SemanticExpression.Field { Key.Name: var name, Receiver: { } receiver }
            && ComponentLaneIndex(name) is int fieldLane)
        {
            host = receiver;
            index = fieldLane;
            return true;
        }

        host = expression;
        index = -1;
        return false;
    }

    private static int? ComponentLaneIndex(string name) => name switch
    {
        "x" or "r" => 0,
        "y" or "g" => 1,
        "z" or "b" => 2,
        "w" or "a" => 3,
        _ => null
    };

    /// <summary>
    /// 第 3 路及以后是 <c>load.compound_part</c>，而这串 insert 没写过它。
    /// 底座本身已是更宽的 HFA 时，这一路是原值，不能换成旁边的标量。
    /// </summary>
    private static bool IsUnwrittenHighLane(
        SemanticExpression lane,
        IAbiLayoutClassifier? abi,
        IReadOnlyDictionary<int, TypeConstraint> locals,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        int depth = 0)
    {
        if (depth > 4)
        {
            return false;
        }

        if (lane is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.compound_part",
                Arguments: [var aggregate, var index]
            }
            || !SemanticConstants.TryInt64(index, out var part)
            || part < 2)
        {
            return false;
        }

        var written = new Dictionary<long, SemanticExpression>();
        var seed = CollectInsertedLanes(aggregate, written, definitions);
        if (written.ContainsKey(part))
        {
            return false;
        }

        // 底座若已被收成构造，看那一路实参本身，不看声明槽数：
        // 只写了 lane 0 的 insert 也会被期望类型补成 Vector3，补出来的 0
        // 仍是没写过的 lane，不是源码里的 z。
        if (seed is SemanticExpression.NewObject packed)
        {
            if ((int)part >= packed.Arguments.Length)
            {
                return true;
            }

            var nested = SemanticDefinitions.Deref(packed.Arguments[(int)part], definitions);
            if (IsPlaceholderComponent(nested))
            {
                // new Vector3(x, y, 0) 的 0 是写过的 z。只写了不到 3 路
                // （movi 再 mov.s[0]，或 f128 再补 0）才是没写进寄存器的 lane。
                var writtenScalars = 0;
                for (var prefix = 0; prefix < part && prefix < packed.Arguments.Length; prefix++)
                {
                    if (!IsPlaceholderComponent(
                            SemanticDefinitions.Deref(packed.Arguments[prefix], definitions)))
                    {
                        writtenScalars++;
                    }
                }

                return writtenScalars < part;
            }

            return IsUnwrittenHighLane(nested, abi, locals, definitions, depth + 1);
        }

        if (HomogeneousCount(TypeOf(seed, locals), abi) > part)
        {
            return false;
        }

        return written.Count > 0 || IsZeroSeed(seed);
    }

    private static SemanticExpression? DivisionDivisor(SemanticExpression expression) =>
        expression is SemanticExpression.Binary { Operator: "/" or "/f", Right: var right }
            ? right
            : null;

    private static SemanticExpression? TrySiblingScalarDivide(
        SemanticBlock block,
        IReadOnlyDictionary<int, List<int>> predecessors,
        SemanticMethod method,
        SemanticExpression divisor,
        SemanticExpression lane0,
        SemanticExpression lane1,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var scope = new List<SemanticBlock> { block };
        if (predecessors.TryGetValue(block.Id, out var sources))
        {
            foreach (var source in sources)
            {
                var predecessor = method.Blocks.FirstOrDefault(candidate => candidate.Id == source);
                if (predecessor is not null)
                {
                    scope.Add(predecessor);
                }
            }
        }

        var found = new List<SemanticExpression>();
        foreach (var candidate in scope)
        {
            ConsiderDivides(candidate, divisor, lane0, lane1, definitions, scope, found);
        }

        return found.Count == 1 ? found[0] : null;
    }

    private static void ConsiderDivides(
        SemanticBlock block,
        SemanticExpression divisor,
        SemanticExpression lane0,
        SemanticExpression lane1,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyList<SemanticBlock> scope,
        List<SemanticExpression> found)
    {
        foreach (var statement in block.Statements)
        {
            if (statement is not SemanticStatement.Assign
                {
                    Value: SemanticExpression.Binary { Operator: "/" or "/f", Right: var right } binary
                }
                || !SameDivisor(right, divisor, definitions, scope)
                || binary.Equals(lane0)
                || binary.Equals(lane1)
                || found.Any(existing => existing.Equals(binary)))
            {
                continue;
            }

            found.Add(binary);
        }
    }

    /// <summary>
    /// <c>dup v.2s, s</c> / <c>v.s[0]</c> 和标量除法用的是同一个除数。
    /// 只剥广播，不把 <c>fsqrt</c> 再展开，两边停在同一颗局部上即可。
    /// </summary>
    private static bool SameDivisor(
        SemanticExpression left,
        SemanticExpression right,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyList<SemanticBlock> scope)
    {
        var canonicalLeft = CanonicalDivisor(left, definitions, scope);
        var canonicalRight = CanonicalDivisor(right, definitions, scope);
        return canonicalLeft is SemanticExpression.Local leftLocal
            && canonicalRight is SemanticExpression.Local rightLocal
            ? leftLocal.Id == rightLocal.Id
            : canonicalLeft.Equals(canonicalRight);
    }

    /// <summary>
    /// 同一寄存器号会在别的块里另有赋值，全局定义因此空着。
    /// 先用这条边自己的块；那里没有，再退回全局单赋值。
    /// </summary>
    private static SemanticExpression? ScopedDefinition(
        int id,
        IReadOnlyList<SemanticBlock> scope,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        SemanticExpression? found = null;
        foreach (var block in scope)
        {
            foreach (var statement in block.Statements)
            {
                if (statement is not SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local { Id: var target },
                        Value: var value
                    }
                    || target != id)
                {
                    continue;
                }

                if (found is not null && !found.Equals(value))
                {
                    return definitions.TryGetValue(id, out var global) ? global : null;
                }

                found = value;
            }
        }

        return found ?? (definitions.TryGetValue(id, out var defined) ? defined : null);
    }

    private static SemanticExpression CanonicalDivisor(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyList<SemanticBlock> scope)
    {
        var seen = new HashSet<int>();
        for (var depth = 0; depth < 6; depth++)
        {
            if (expression is SemanticExpression.Local local
                && seen.Add(local.Id)
                && ScopedDefinition(local.Id, scope, definitions) is { } defined
                && defined is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "arm64.lane_splat" or "arm64.dup" or "load.compound_part"
                }
                or SemanticExpression.Local)
            {
                expression = defined;
                continue;
            }

            if (expression is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "arm64.lane_splat" or "arm64.dup",
                    Arguments: [var splatted]
                })
            {
                expression = splatted;
                continue;
            }

            if (expression is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.compound_part",
                    Arguments: [var host, var lane]
                }
                && SemanticConstants.TryInt64(lane, out var index)
                && index == 0)
            {
                expression = host;
                continue;
            }

            break;
        }

        return expression;
    }

    private static bool IsNullableKey(TypeKey key) =>
        key.Name is "Nullable`1" or "Nullable";

    /// <summary>
    /// SIMD 寄存器局部的这次定义只写了一条 32 位 lane：读出 / 算出的 4 字节标量（不是常量——<c>movi</c> 清的是整个寄存器，
    /// 零值在打包时还会按整颗收）。按 lane 算、操作数里有整颗 HFA 的（<c>fmul s0, s8, s0</c>，s0 按「首寄存器记整颗」是整颗
    /// Vector2）不算：那可以是整颗运算 <c>speed * dir</c> 的首 lane，配套的 s1 在同一臂里另算（g2 CoinsScreen.GetRandomizedGemVelocity
    /// 的 <c>c ? Vector2.zero : speed * Vector2.Normalize(…)</c>，定成标量就拆成了 <c>new Vector2(zero.x, y)</c>）。
    /// </summary>
    private static bool IsSingleLaneDefinition(SemanticExpression.Local local, SemanticExpression value, IAbiLayoutClassifier? abi) =>
        VirtualDispatchFolding.IsSimdRegister(local)
        && value is not (SemanticExpression.Constant or SemanticExpression.Local)
        && !(value is SemanticExpression.Field { Evidence: var wideRead } && WideAccessEvidence.Read(wideRead) is { Width: > 4 })
        && value.Type is TypeConstraint.Float { Width: 32 }
            or TypeConstraint.Integer { Width: 32 }
            or TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Single" or "Int32" or "UInt32" } }
        && !LaneWiseOverWholeHfa(value, abi);

    /// <summary>按 lane 的算术（二元 / 一元运算一路往下）里有一个操作数是整颗多 lane 的 HFA。字段投影、调用、读出来的是真标量，不往里看。</summary>
    private static bool LaneWiseOverWholeHfa(SemanticExpression value, IAbiLayoutClassifier? abi) => value switch
    {
        SemanticExpression.Binary binary => LaneWiseOverWholeHfa(binary.Left, abi) || LaneWiseOverWholeHfa(binary.Right, abi),
        SemanticExpression.Unary unary => LaneWiseOverWholeHfa(unary.Operand, abi),
        SemanticExpression.Local or SemanticExpression.Parameter => HomogeneousCount(value.Type, abi) > 1,
        _ => false
    };

    private static IReadOnlyDictionary<int, TypeConstraint> CollectResultTypes(
        SemanticMethod method,
        IAbiLayoutClassifier? abi,
        IOperatorDeclarationLookup? operators = null)
    {
        var locals = new Dictionary<int, TypeConstraint>();
        var conflicted = new HashSet<int>();
        var singleLane = new HashSet<int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local lane, Value: var laneValue }
                && IsSingleLaneDefinition(lane, laneValue, abi))
            {
                singleLane.Add(lane.Id);
            }

            if (statement is not SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local local
                } assign
                || conflicted.Contains(local.Id)
                || LeadingLanesOfOwnType(local, assign.Value)
                // 比字段宽的读（`ldr d1, [x19, #curPos.y]` 是 y、z 两条 lane）：字段的类型说不了寄存器。
                || local.Type is TypeConstraint.Float { Width: > 32 }
                    && assign.Value is SemanticExpression.Field { Evidence: var wideRead }
                    && WideAccessEvidence.Read(wideRead) is { Width: > 4 }
                || ResultType(assign.Value, locals, operators) is not { } type
                // 泛型值类型局部的实参不归这里管：`t = e` 里 e 的类型可能是相同代码折叠记错的实例（Enumerator<int, int> 只有 32 字节，t 按用处定成了 96 字节的那个）。
                || local.Type is TypeConstraint.ManagedValue { Type: { IsConstructed: true } own }
                    && type is TypeConstraint.ManagedValue { Type: var assigned }
                    && TypeKey.SameDefinition(own, assigned))
            {
                continue;
            }

            if (locals.TryGetValue(local.Id, out var existing))
            {
                if (WiderHomogeneous(existing, type, abi) is { } wider)
                {
                    locals[local.Id] = wider;
                }
                else if (TypeConstraintShape.Same(existing, type))
                {
                    // 两处赋值的类型一致，保留即可。
                }
                else if (existing is TypeConstraint.Float && type is TypeConstraint.Float)
                {
                    locals[local.Id] = MeetScalarFloat(existing, type);
                }
                else if (existing is TypeConstraint.Float { Width: > 32 } && HomogeneousCount(type, abi) > 1)
                {
                    // 原始向量寄存器（f64/f128）与同局部另一臂的 HFA 类型汇合时，HFA 是该寄存器的语义类型（与块遍历顺序无关）。
                    locals[local.Id] = type;
                }
                else if (type is TypeConstraint.Float { Width: > 32 } && HomogeneousCount(existing, abi) > 1)
                {
                    // 保留已收到的 HFA 语义类型。
                }
                else if ((existing is TypeConstraint.Float { Width: <= 32 } && IsHomogeneousLaneType(type, abi)
                        && abi?.Classify(type) is { HomogeneousElementKind: Aapcs64TypeKind.Float32 })
                    || (type is TypeConstraint.Float { Width: <= 32 } && IsHomogeneousLaneType(existing, abi)
                        && abi?.Classify(existing) is { HomogeneousElementKind: Aapcs64TypeKind.Float32 }))
                {
                    // 32 位标量与 Float32 HFA 汇合：只保留首 lane 的 32 位 float（见下方 singleLane 说明）。
                    locals[local.Id] = new TypeConstraint.Float(32, existing.Evidence);
                }
                else
                {
                    // 两种互不相容的值类型（例如两个不同枚举分支装箱到同一个 object 局部）不能用后一个覆盖前一个。
                    conflicted.Add(local.Id);
                    locals.Remove(local.Id);
                }

                continue;
            }

            locals[local.Id] = type;
        }

        // 按「首寄存器记整颗」的约定，整颗 HFA 只能从每一处定义都交出整颗的局部上认。另有一处定义只写了一条 32 位 lane
        // （iTween.ColorFrom：s12 一臂是 `fmov s12, s8`——整颗 Color 的 r——另一臂是 `(float)args["r"]`）：这个寄存器是那条 lane，
        // 整颗那几臂只交出首 lane。定成整颗的话标量那一臂就成了 `FromPointer<Color>(float)`。
        foreach (var id in singleLane)
        {
            if (locals.TryGetValue(id, out var whole)
                && IsHomogeneousLaneType(whole, abi)
                && abi?.Classify(whole) is { HomogeneousElementKind: Aapcs64TypeKind.Float32 })
            {
                locals[id] = new TypeConstraint.Float(32, whole.Evidence);
            }
        }

        PromotePackedRegisters(method, locals, abi, SemanticDefinitions.Collect(method));
        PromotePeeledLaneRegisters(method, locals, abi);
        PromoteReturnedHomogeneousLocals(method, locals, abi);
        PromoteIncompleteInsertLocals(method, locals, abi);
        return locals;
    }

    /// <summary>
    /// 方法返回 HFA 时，只写了部分 lane 的 insert 局部仍停在 f128。
    /// 仅对确实经数据流到达 <c>return</c>（或已携带返回类型线索）的中间 insert 局部按返回类型定型；
    /// 绝不把方法内与返回值无关的其它结构体局部（例如 Color 方法里的临时 Vector2/Rect）误改写成返回类型。
    /// </summary>
    private static void PromoteIncompleteInsertLocals(
        SemanticMethod method,
        Dictionary<int, TypeConstraint> locals,
        IAbiLayoutClassifier? abi)
    {
        if (HomogeneousCount(method.ReturnType, abi) <= 1)
        {
            return;
        }

        // 沿赋值图从所有 Return.Value 反向收集流向返回值的局部，防止劫持与返回值无关的活跃 insert 局部。
        var defsByLocal = new Dictionary<int, List<SemanticExpression>>();
        var readLocals = new HashSet<int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            SemanticExpression? assignTarget = null;
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local defTarget, Value: var defValue })
            {
                assignTarget = defTarget;
                if (!defsByLocal.TryGetValue(defTarget.Id, out var list))
                {
                    defsByLocal[defTarget.Id] = list = [];
                }

                list.Add(defValue);
            }

            foreach (var node in SemanticExpressionWalk.All(statement))
            {
                if (node is SemanticExpression.Local read && !ReferenceEquals(read, assignTarget))
                {
                    readLocals.Add(read.Id);
                }
            }
        }

        var flowsToReturn = new HashSet<int>();
        var queue = new Queue<int>();
        void EnqueueLocals(SemanticExpression expr)
        {
            foreach (var node in SemanticExpressionWalk.All(expr))
            {
                if (node is SemanticExpression.Local loc && flowsToReturn.Add(loc.Id))
                {
                    queue.Enqueue(loc.Id);
                }
            }
        }

        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Return { Value: { } retValue })
            {
                EnqueueLocals(retValue);
            }
        }

        while (queue.Count > 0)
        {
            var id = queue.Dequeue();
            if (defsByLocal.TryGetValue(id, out var exprs))
            {
                foreach (var expr in exprs)
                {
                    EnqueueLocals(expr);
                }
            }
        }

        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is not SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local local,
                    Value: { } value
                }
                || (readLocals.Contains(local.Id) && !flowsToReturn.Contains(local.Id))
                || HomogeneousCount(TypeOf(local, locals), abi) > 1
                || !IsIncompleteInsertNest(value, abi))
            {
                continue;
            }

            locals[local.Id] = method.ReturnType;
        }
    }

    private static bool IsIncompleteInsertNest(
        SemanticExpression expression,
        IAbiLayoutClassifier? abi)
    {
        if (expression is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "insert.compound_part"
            } intrinsic)
        {
            return false;
        }

        var written = new Dictionary<long, SemanticExpression>();
        CollectInsertedLanes(intrinsic, written);
        if (written.Count < 1)
        {
            return false;
        }

        var inferred = InferHomogeneousType(written, abi, null, intrinsic.Evidence);
        return inferred is null || HomogeneousCount(inferred, abi) > written.Count;
    }

    /// <summary>
    /// 返回 HFA 时，SIMD 寄存器还停在 f128 / double。把流进 return 的那颗
    /// 局部标成返回类型，后面 Clamp/insert 才能按槽数收，而不是 FromPointer。
    /// </summary>
    private static void PromoteReturnedHomogeneousLocals(
        SemanticMethod method,
        Dictionary<int, TypeConstraint> locals,
        IAbiLayoutClassifier? abi)
    {
        if (HomogeneousCount(method.ReturnType, abi) <= 1)
        {
            return;
        }

        var assigns = new Dictionary<int, SemanticExpression>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local local
                } assign)
            {
                assigns[local.Id] = assign.Value;
            }
        }

        var seen = new HashSet<int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Return { Value: { } value })
            {
                PromotePackedSources(value, method.ReturnType, assigns, locals, seen);
            }
        }
    }

    private static void PromotePackedSources(
        SemanticExpression expression,
        TypeConstraint packed,
        IReadOnlyDictionary<int, SemanticExpression> assigns,
        Dictionary<int, TypeConstraint> locals,
        HashSet<int> seen)
    {
        switch (expression)
        {
            case SemanticExpression.Local local:
                if (!seen.Add(local.Id))
                {
                    return;
                }

                locals[local.Id] = packed;
                if (assigns.TryGetValue(local.Id, out var defined))
                {
                    PromotePackedSources(defined, packed, assigns, locals, seen);
                }

                return;
            case SemanticExpression.Call call
                when call.DisplayName == "Pow" && call.Arguments.Length >= 2:
                PromotePackedSources(call.Arguments[1], packed, assigns, locals, seen);
                return;
            case SemanticExpression.Call call
                when IsLaneWiseFloat(call) || call.DisplayName == "Exp2":
                if (!call.Arguments.IsDefaultOrEmpty)
                {
                    PromotePackedSources(
                        call.Arguments[0],
                        packed,
                        assigns,
                        locals,
                        seen);
                }

                return;
            case SemanticExpression.Binary binary
                when binary.Operator is "&" or "|" or "^" or "&~":
                PromotePackedSources(binary.Left, packed, assigns, locals, seen);
                PromotePackedSources(binary.Right, packed, assigns, locals, seen);
                return;
            case SemanticExpression.Unary unary:
                PromotePackedSources(unary.Operand, packed, assigns, locals, seen);
                return;
            case SemanticExpression.RuntimeIntrinsic
                {
                    Name: "ssa.select" or "cselect",
                    Arguments.Length: >= 3
                } select:
                // ssa.select(cond, trueVal, falseVal)：Arguments[0] 是布尔条件，绝不能定型成 HFA！只传播两臂。
                PromotePackedSources(select.Arguments[1], packed, assigns, locals, seen);
                PromotePackedSources(select.Arguments[2], packed, assigns, locals, seen);
                return;
            case SemanticExpression.RuntimeIntrinsic
                {
                    Name: "arm64.fcmlt" or "arm64.fcmgt" or "arm64.fcmge"
                        or "arm64.fcmle" or "arm64.fcmeq"
                } compare
                when !compare.Arguments.IsDefaultOrEmpty:
                PromotePackedSources(
                    compare.Arguments[0],
                    packed,
                    assigns,
                    locals,
                    seen);
                return;
        }
    }

    /// <summary>
    /// SIMD 寄存器类型还停在 float，但已经用 <c>load.compound_part(v, i&gt;0)</c>
    /// 取后几个 lane：它其实是整颗 HFA。跟旁边的 Quaternion / Vector 运算一对上
    /// 就把类型写回去，后面 <c>new T(v, v[1], …)</c> 才能收成 v。
    /// </summary>
    private static void PromotePackedRegisters(
        SemanticMethod method,
        Dictionary<int, TypeConstraint> locals,
        IAbiLayoutClassifier? abi,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var packed = new HashSet<int>();
        foreach (var expression in method.Blocks
            .SelectMany(block => block.Statements)
            .SelectMany(SemanticExpressionWalk.All))
        {
            if (expression is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.compound_part" or "insert.compound_part",
                    Arguments.Length: >= 2
                } part
                && SemanticConstants.TryInt64(part.Arguments[1], out var index)
                && index > 0
                && LocalId(part.Arguments[0]) is { } packedId)
            {
                packed.Add(packedId);
            }
        }

        if (packed.Count == 0)
        {
            return;
        }

        foreach (var id in packed)
        {
            if (definitions.TryGetValue(id, out var defined)
                && HomogeneousSourceType(defined, locals, abi, definitions) is { } source)
            {
                TryPromote(
                    new SemanticExpression.Local(id, "v", source, source.Evidence),
                    source,
                    packed,
                    locals,
                    abi,
                    definitions,
                    fromUsageContext: false);
            }
        }

        foreach (var expression in method.Blocks
            .SelectMany(block => block.Statements)
            .SelectMany(SemanticExpressionWalk.All))
        {
            switch (expression)
            {
                case SemanticExpression.NewObject created
                    when HomogeneousCount(created.Type, abi) > 1:
                    foreach (var argument in created.Arguments)
                    {
                        TryPromote(argument, created.Type, packed, locals, abi, definitions, fromUsageContext: true);
                    }

                    break;
                case SemanticExpression.Binary binary
                    when binary.Operator is "*" or "*f" or "/" or "/f"
                        or "+" or "+f" or "-" or "-f":
                    var leftType = TypeOf(binary.Left, locals);
                    var rightType = TypeOf(binary.Right, locals);
                    if (IsOperatorOverloadType(leftType))
                    {
                        TryPromote(binary.Right, leftType, packed, locals, abi, definitions, fromUsageContext: true);
                    }

                    if (IsOperatorOverloadType(rightType))
                    {
                        TryPromote(binary.Left, rightType, packed, locals, abi, definitions, fromUsageContext: true);
                    }

                    if (TryLaneHost(binary.Left, out var leftHost)
                        && HomogeneousSourceType(binary.Right, locals, abi, definitions)
                            is { } fromRight)
                    {
                        TryPromote(leftHost, fromRight, packed, locals, abi, definitions, fromUsageContext: true);
                    }

                    if (TryLaneHost(binary.Right, out var rightHost)
                        && HomogeneousSourceType(binary.Left, locals, abi, definitions)
                            is { } fromLeft)
                    {
                        TryPromote(rightHost, fromLeft, packed, locals, abi, definitions, fromUsageContext: true);
                    }

                    if (TryLaneHost(binary.Left, out leftHost)
                        && TryLaneHost(binary.Right, out rightHost))
                    {
                        if (HomogeneousSourceType(leftHost, locals, abi, definitions)
                            is { } leftOwner)
                        {
                            TryPromote(rightHost, leftOwner, packed, locals, abi, definitions, fromUsageContext: true);
                        }

                        if (HomogeneousSourceType(rightHost, locals, abi, definitions)
                            is { } rightOwner)
                        {
                            TryPromote(leftHost, rightOwner, packed, locals, abi, definitions, fromUsageContext: true);
                        }
                    }

                    break;
                case SemanticExpression.Call call
                    when call.DisplayName is "op_Multiply" or "op_Addition" or "op_Subtraction":
                    foreach (var argument in call.Arguments)
                    {
                        var type = TypeOf(argument, locals);
                        if (!IsOperatorOverloadType(type))
                        {
                            continue;
                        }

                        foreach (var other in call.Arguments)
                        {
                            TryPromote(other, type, packed, locals, abi, definitions, fromUsageContext: true);
                        }
                    }

                    break;
            }
        }
    }

    private static bool TryLaneHost(
        SemanticExpression expression,
        out SemanticExpression host)
    {
        host = expression;
        if (expression is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.compound_part",
                Arguments.Length: >= 1
            } part)
        {
            return false;
        }

        host = part.Arguments[0];
        return true;
    }

    private static TypeConstraint? HomogeneousSourceType(
        SemanticExpression expression,
        IReadOnlyDictionary<int, TypeConstraint> locals,
        IAbiLayoutClassifier? abi,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        HashSet<int>? visiting = null,
        int depth = 0)
    {
        // load.compound / 加减把同一棵树再绕回来时，只记局部号不够。
        // ImageSliceWithUV.ModifyMesh 的 UV 网格会留下这种环。
        if (depth > 64)
        {
            return null;
        }

        visiting ??= [];
        var current = SemanticDefinitions.Deref(expression, definitions);
        var typed = TypeOf(current, locals);
        if (IsHomogeneousLaneType(typed, abi))
        {
            return typed;
        }

        switch (current)
        {
            case SemanticExpression.Local local
                when visiting.Add(local.Id) && definitions.TryGetValue(local.Id, out var defined):
                return HomogeneousSourceType(defined, locals, abi, definitions, visiting, depth + 1);
            case SemanticExpression.RuntimeIntrinsic
            {
                Name: "insert.compound_part",
                Arguments.Length: >= 1
            } insertIntrinsic:
                return HomogeneousSourceType(
                    insertIntrinsic.Arguments[0],
                    locals,
                    abi,
                    definitions,
                    visiting,
                    depth + 1);
            case SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.compound",
                Arguments.Length: >= 1
            } loadIntrinsic
                when loadIntrinsic.Arguments.Length == 1
                    || (SemanticConstants.TryInt64(loadIntrinsic.Arguments[1], out var compoundOffset) && compoundOffset == 0):
                return HomogeneousSourceType(
                    loadIntrinsic.Arguments[0],
                    locals,
                    abi,
                    definitions,
                    visiting,
                    depth + 1);
            case SemanticExpression.Binary binary
                when binary.Operator is "+" or "+f" or "-" or "-f" or "*" or "*f" or "/" or "/f":
                var left = HomogeneousSourceType(binary.Left, locals, abi, definitions, visiting, depth + 1);
                var right = HomogeneousSourceType(binary.Right, locals, abi, definitions, visiting, depth + 1);
                if (left is not null
                    && right is not null
                    && TypeKeyOf(left) is { } leftKey
                    && TypeKeyOf(right) is { } rightKey
                    && TypeKey.SameDefinition(leftKey, rightKey))
                {
                    return left;
                }

                return left ?? right;
            default:
                return IsHomogeneousLaneType(current.Type, abi) ? current.Type : null;
        }
    }

    private static void TryPromote(
        SemanticExpression expression,
        TypeConstraint type,
        HashSet<int> packed,
        Dictionary<int, TypeConstraint> locals,
        IAbiLayoutClassifier? abi,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        bool fromUsageContext)
    {
        if (LocalId(expression) is not { } id
            || !packed.Contains(id)
            || locals.TryGetValue(id, out var existing)
                && existing is TypeConstraint.ManagedValue
            || !FitsRegister(expression, type, abi))
        {
            return;
        }

        // 由旁边运算/构造上下文倒推的 HFA 提升，绝不能覆盖「常量、已知字段读、或已有托管基址类型的 load.compound/load.unknown」：
        // 例如 `ldp s3, s4, [this, #32]` 读两个独立 float 字段 `x`/`y`，按旁边的 Vector3 运算把它标成 Vector3 会把第 1 条 lane 错写成 `this.x.y`；
        // `0L` 被标成 Quaternion 会产出 `0L.z` / `0L.w`。这类定义的真实类型只能由其基址对象元数据布局决定。
        if (fromUsageContext
            && definitions.TryGetValue(id, out var defined)
            && IsManagedLayoutOwnedDefinition(defined))
        {
            return;
        }

        locals[id] = type;
    }

    private static bool IsManagedLayoutOwnedDefinition(SemanticExpression defined) =>
        defined switch
        {
            SemanticExpression.Constant => true,
            SemanticExpression.Field => true,
            SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.compound" or "load.unknown",
                Arguments: [var baseExpr, ..]
            } => baseExpr.Type is TypeConstraint.ManagedReference { Type: not null }
                or TypeConstraint.ManagedValue
                or TypeConstraint.ManagedByRef { Type: not null },
            _ => false
        };

    /// <summary>
    /// 一颗 d 寄存器局部（降层按指令定成 64 位）只有 8 个字节，装不下比它大的值：三个 float 的 Vector3 是 12 字节。
    /// 旁边的操作数是什么类型说明不了它是什么——<c>ldp d10, d1, [observer]</c> 读出来的是矩阵的 (m00, m10)，
    /// 逐 lane 乘的是一颗 Vector3 的 x：按旁边定成 Vector3 之后第 1 条 lane 成了 <c>.y</c>（发出来是 <c>m00.y</c>）。
    /// </summary>
    private static bool FitsRegister(SemanticExpression expression, TypeConstraint type, IAbiLayoutClassifier? abi) =>
        expression is not SemanticExpression.Local { Type: TypeConstraint.Float { Width: 64 } }
        || abi?.Classify(type) is not { Size: > 8 };

    /// <summary>
    /// SIMD 寄存器被剥成首 lane 之后，类型还停在 float。若每个赋值都能抬回同一颗
    /// HFA，且这个局部只当作 HFA 用（属性 setter、同构形参），就把类型写回去。
    /// 后面按 HFA 槽改写时，<c>(a.x-b.x)/s*k</c> 才能收成 <c>(a-b)/s*k</c>。
    /// 仍拿去乘加、比较的局部不要动——那是源码里的标量。
    /// </summary>
    private static void PromotePeeledLaneRegisters(
        SemanticMethod method,
        Dictionary<int, TypeConstraint> locals,
        IAbiLayoutClassifier? abi)
    {
        if (abi is null)
        {
            return;
        }

        var assignments = new Dictionary<int, List<SemanticExpression>>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is not SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local local
                } assign)
            {
                continue;
            }

            if (!assignments.TryGetValue(local.Id, out var values))
            {
                values = [];
                assignments[local.Id] = values;
            }

            values.Add(assign.Value);
        }

        var lifted = new Dictionary<int, TypeConstraint>();
        foreach (var (id, values) in assignments)
        {
            if (locals.TryGetValue(id, out var existing)
                && existing is TypeConstraint.ManagedValue)
            {
                continue;
            }

            TypeConstraint? type = null;
            var matches = true;
            foreach (var value in values)
            {
                if (TryAssignedHomogeneous(value, abi) is not { } next)
                {
                    matches = false;
                    break;
                }

                if (type is null)
                {
                    type = next;
                    continue;
                }

                if (TypeKeyOf(type) is not { } already
                    || TypeKeyOf(next) is not { } incoming
                    || !TypeKey.SameDefinition(already, incoming))
                {
                    matches = false;
                    break;
                }
            }

            if (matches && type is not null)
            {
                lifted[id] = type;
            }
        }

        if (lifted.Count == 0)
        {
            return;
        }

        var homogeneous = new HashSet<int>();
        var scalar = new HashSet<int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            ClassifyHomogeneousUses(statement, lifted, abi, homogeneous, scalar);
        }

        foreach (var (id, type) in lifted)
        {
            if (homogeneous.Contains(id) && !scalar.Contains(id))
            {
                locals[id] = type;
            }
        }
    }

    private static TypeConstraint? TryAssignedHomogeneous(
        SemanticExpression value,
        IAbiLayoutClassifier? abi)
    {
        if (value.Type is TypeConstraint.ManagedValue managed
            && HomogeneousCount(managed, abi) > 1)
        {
            return managed;
        }

        return TryLiftFirstLane(value, null, null, abi)?.Type;
    }

    private static void ClassifyHomogeneousUses(
        SemanticStatement statement,
        Dictionary<int, TypeConstraint> lifted,
        IAbiLayoutClassifier? abi,
        HashSet<int> homogeneous,
        HashSet<int> scalar)
    {
        switch (statement)
        {
            case SemanticStatement.Assign assign:
                if (assign.Target is SemanticExpression.Field field
                    && LocalId(assign.Value) is { } stored)
                {
                    RecordDeclaredUse(stored, field.Type, lifted, abi, homogeneous, scalar);
                }

                ClassifyHomogeneousUses(assign.Value, lifted, abi, homogeneous, scalar);
                break;
            case SemanticStatement.Expression expression:
                ClassifyHomogeneousUses(expression.Value, lifted, abi, homogeneous, scalar);
                break;
            case SemanticStatement.Return { Value: { } returned }:
                ClassifyHomogeneousUses(returned, lifted, abi, homogeneous, scalar);
                break;
            case SemanticStatement.Throw thrown:
                ClassifyHomogeneousUses(thrown.Value, lifted, abi, homogeneous, scalar);
                break;
            case SemanticStatement.ConditionalBranch branch:
                ClassifyHomogeneousUses(branch.Condition, lifted, abi, homogeneous, scalar);
                break;
            case SemanticStatement.StoreIntrinsic store:
                foreach (var argument in store.Arguments)
                {
                    ClassifyHomogeneousUses(argument, lifted, abi, homogeneous, scalar);
                }

                break;
        }
    }

    private static void ClassifyHomogeneousUses(
        SemanticExpression expression,
        Dictionary<int, TypeConstraint> lifted,
        IAbiLayoutClassifier? abi,
        HashSet<int> homogeneous,
        HashSet<int> scalar)
    {
        switch (expression)
        {
            case SemanticExpression.Call call:
                ClassifyCallUses(call, lifted, abi, homogeneous, scalar);
                if (call.Receiver is { } receiver)
                {
                    ClassifyHomogeneousUses(receiver, lifted, abi, homogeneous, scalar);
                }

                foreach (var argument in call.Arguments)
                {
                    if (argument is not SemanticExpression.Local)
                    {
                        ClassifyHomogeneousUses(argument, lifted, abi, homogeneous, scalar);
                    }
                }

                break;
            case SemanticExpression.NewObject created:
                // `new Vector2(x, y)` 实参个数等于分量数：每个实参都是标量分量，不是装着整颗 HFA 的寄存器；
                // 只有 `new Vector3(vector2, 0f)` 这种实参少于分量数的构造，实参才可能是一颗更小的 HFA。
                var componentwise = created.Arguments.Length >= HomogeneousCount(created.Type, abi);
                foreach (var argument in created.Arguments)
                {
                    if (LocalId(argument) is { } packed)
                    {
                        if (componentwise)
                        {
                            RecordScalarLocal(argument, lifted, scalar);
                        }
                        else
                        {
                            RecordDeclaredUse(packed, created.Type, lifted, abi, homogeneous, scalar);
                        }

                        continue;
                    }

                    ClassifyHomogeneousUses(argument, lifted, abi, homogeneous, scalar);
                }

                break;
            case SemanticExpression.Binary binary:
                RecordScalarLocal(binary.Left, lifted, scalar);
                RecordScalarLocal(binary.Right, lifted, scalar);
                ClassifyHomogeneousUses(binary.Left, lifted, abi, homogeneous, scalar);
                ClassifyHomogeneousUses(binary.Right, lifted, abi, homogeneous, scalar);
                break;
            case SemanticExpression.Field { Receiver: { } fieldReceiver }:
                if (fieldReceiver is not SemanticExpression.Local)
                {
                    ClassifyHomogeneousUses(fieldReceiver, lifted, abi, homogeneous, scalar);
                }

                break;
            case SemanticExpression.RuntimeIntrinsic intrinsic:
                if (intrinsic.Name is "load.compound_part" or "insert.compound_part"
                    && intrinsic.Arguments.Length >= 1
                    && LocalId(intrinsic.Arguments[0]) is { } partId
                    && lifted.ContainsKey(partId))
                {
                    homogeneous.Add(partId);
                    break;
                }

                foreach (var argument in intrinsic.Arguments)
                {
                    RecordScalarLocal(argument, lifted, scalar);
                    if (argument is not SemanticExpression.Local)
                    {
                        ClassifyHomogeneousUses(argument, lifted, abi, homogeneous, scalar);
                    }
                }

                break;
            case SemanticExpression.Unary unary:
                RecordScalarLocal(unary.Operand, lifted, scalar);
                ClassifyHomogeneousUses(unary.Operand, lifted, abi, homogeneous, scalar);
                break;
        }
    }

    private static void ClassifyCallUses(
        SemanticExpression.Call call,
        Dictionary<int, TypeConstraint> lifted,
        IAbiLayoutClassifier? abi,
        HashSet<int> homogeneous,
        HashSet<int> scalar)
    {
        var types = call.ParameterTypes;
        for (var index = 0; index < call.Arguments.Length; index++)
        {
            if (LocalId(call.Arguments[index]) is not { } id || !lifted.ContainsKey(id))
            {
                continue;
            }

            if (!types.IsDefaultOrEmpty && index < types.Length)
            {
                RecordDeclaredUse(id, types[index], lifted, abi, homogeneous, scalar);
                continue;
            }

            var name = call.DisplayName ?? call.Method?.Name;
            if (types.IsDefaultOrEmpty
                && call.Arguments.Length == 1
                && name is { Length: > 4 }
                && name.StartsWith("set_", StringComparison.Ordinal))
            {
                homogeneous.Add(id);
                continue;
            }

            scalar.Add(id);
        }
    }

    private static void RecordDeclaredUse(
        int id,
        TypeConstraint declared,
        Dictionary<int, TypeConstraint> lifted,
        IAbiLayoutClassifier? abi,
        HashSet<int> homogeneous,
        HashSet<int> scalar)
    {
        if (!lifted.ContainsKey(id))
        {
            return;
        }

        if (HomogeneousCount(declared, abi) > 1)
        {
            homogeneous.Add(id);
            return;
        }

        scalar.Add(id);
    }

    private static void RecordScalarLocal(
        SemanticExpression expression,
        Dictionary<int, TypeConstraint> lifted,
        HashSet<int> scalar)
    {
        if (LocalId(expression) is { } id && lifted.ContainsKey(id))
        {
            scalar.Add(id);
        }
    }

    private static int? LocalId(SemanticExpression expression) =>
        expression is SemanticExpression.Local local ? local.Id : null;

    private static TypeConstraint? ResultType(
        SemanticExpression expression,
        IReadOnlyDictionary<int, TypeConstraint> locals,
        IOperatorDeclarationLookup? operators = null)
    {
        if (expression is SemanticExpression.Binary binary
            && OperatorResult(binary, value => TypeOf(value, locals), operators: operators) is { } vector)
        {
            return vector;
        }

        if (expression is SemanticExpression.RuntimeIntrinsic intrinsic
            && FloatSelectType(intrinsic, value => TypeOf(value, locals)) is { } selected)
        {
            return selected;
        }

        if (ScalarMathFType(expression, locals) is { } math)
        {
            return math;
        }

        // 寄存器宽度的局部接住了值类型字段/调用（pressPosition 这种 HFA）：
        // 随后 new Vector2(local, y) 才能看见第一实参已经是目标类型。
        if (expression.Type is TypeConstraint.ManagedValue { Type.Namespace: not "System" } managed)
        {
            return managed;
        }

        // `a.z - b.z` 的局部还停在整数宽度时，后面的 `useZ ? t : 0` 会落成 object / 0UL。
        // 机器层 fsub 的定型经常是寄存器宽度，不能只看 expression.Type 是不是 Float。
        // AAPCS64 的 callee-saved 是 d8-d15：float32 除法写进 d10 仍是 float，
        // 不是 C# 的 double。
        if (expression is SemanticExpression.Binary { Operator: "+f" or "-f" or "*f" or "/f" } floatOp)
        {
            if (IsScalarFloat32(floatOp.Left, locals) && IsScalarFloat32(floatOp.Right, locals))
            {
                return new TypeConstraint.Float(32, floatOp.Evidence);
            }

            return floatOp.Type as TypeConstraint.Float
                ?? new TypeConstraint.Float(32, floatOp.Evidence);
        }

        // 读一条 lane 不会比 q 还宽：`ldp s1, s2` 的结果按寄存器的 φ 定型成 f128 时，读到的仍是 4 字节的一条。
        if (expression is SemanticExpression.RuntimeIntrinsic { Name: "load.compound_part", Type: TypeConstraint.Float { Width: > 64 } } lane)
        {
            return new TypeConstraint.Float(32, lane.Evidence);
        }

        if (expression.Type is TypeConstraint.Float floatType)
        {
            return floatType;
        }

        return null;
    }

    /// <summary>
    /// 局部按 lane-0 约定是一颗 HFA 值类型，定义是从同型值开头的一次窄读（g3 SVG.PathArcTo 的 <c>ldr d3, [sp, #point]</c> 读 point 的 x、y 两条 lane）：
    /// 读按寄存器宽度记成 f64，可寄存器里装的是这颗值类型的头几条 lane，不是 double。按 f64 改定之后，lane 1 的 <c>v3.y</c> 落到了
    /// float 上，写出 <c>point.x.y</c>（错码）。这种局部留着自己的值类型。
    /// </summary>
    private static bool LeadingLanesOfOwnType(SemanticExpression.Local local, SemanticExpression value) =>
        local.Type is TypeConstraint.ManagedValue { Type: { Namespace: not "System" } own }
        && value is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound", Type: TypeConstraint.Float } load
        && load.Arguments is [{ Type: TypeConstraint.ManagedValue { Type: var source } }, ..] arguments
        && (arguments.Length == 1 || SemanticConstants.TryInt64(arguments[1], out var offset) && offset == 0)
        && TypeKey.SameDefinition(source, own);

    private static TypeConstraint TypeOf(
        SemanticExpression expression,
        IReadOnlyDictionary<int, TypeConstraint> locals) =>
        expression is SemanticExpression.Local local
        && locals.TryGetValue(local.Id, out var typed)
            ? typed
            : expression.Type;

    /// <summary>
    /// 丢掉的 SIMD 累加器：<c>load.unknown(Default, 8)</c> /
    /// <c>load.compound_part(lost, 1)</c> 随后只跟 <c>VectorN.x/y/z</c> 做
    /// 浮点加减。源码就是 <c>var acc = Vector3.zero</c>，2020–6000 的 HFA
    /// 零值都是这套 lane。
    /// </summary>
    private static HashSet<int> CollectLostZeroLanes(SemanticMethod method)
    {
        var definitions = SemanticDefinitions.Collect(method);
        var addends = new HashSet<int>();
        foreach (var expression in method.Blocks.SelectMany(block => block.Statements).SelectMany(SemanticExpressionWalk.All))
        {
            if (expression is not SemanticExpression.Binary
                {
                    Operator: "+" or "+f" or "-" or "-f"
                } binary)
            {
                continue;
            }

            if (IsHomogeneousComponentField(binary.Right)
                && binary.Left is SemanticExpression.Local left)
            {
                addends.Add(left.Id);
            }

            if (IsHomogeneousComponentField(binary.Left)
                && binary.Right is SemanticExpression.Local right)
            {
                addends.Add(right.Id);
            }
        }

        var zeros = new HashSet<int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local target,
                    Value: var value
                }
                && addends.Contains(target.Id)
                && IsLostHomogeneousSeed(value, definitions))
            {
                zeros.Add(target.Id);
            }
        }

        return zeros;
    }

    private static bool IsHomogeneousComponentField(SemanticExpression expression) =>
        expression is SemanticExpression.Field
        {
            Key.Name: "x" or "y" or "z" or "w" or "r" or "g" or "b" or "a",
            Receiver: { Type: TypeConstraint.ManagedValue }
        };

    private static bool IsLostHomogeneousSeed(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression>? definitions)
    {
        var current = expression;
        var visited = new HashSet<int>();
        for (var depth = 0; depth < 6; depth++)
        {
            current = current switch
            {
                SemanticExpression.Unary { Operand: var inner } => inner,
                SemanticExpression.RuntimeIntrinsic
                {
                    Name: "abi.return_cast" or "castclass" or "isinst" or "unbox",
                    Arguments.Length: >= 1
                } cast => cast.Arguments[0],
                _ => current
            };

            if (current is SemanticExpression.Unknown
                || SemanticAbi.IsPlaceholder(current)
                || current is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "Default" or "Uninitialized"
                })
            {
                return true;
            }

            if (current is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.unknown" or "load.compound" or "load.compound_part",
                    Arguments.Length: >= 1
                } load)
            {
                current = load.Arguments[0];
                continue;
            }

            if (current is not SemanticExpression.Local local || !visited.Add(local.Id))
            {
                return false;
            }

            if (definitions is null || !definitions.TryGetValue(local.Id, out current))
            {
                return local.Type is TypeConstraint.Unknown or TypeConstraint.ManagedReference;
            }
        }

        return false;
    }

    private static TypeConstraint FloatLaneType(
        SemanticExpression.Local local,
        IReadOnlyDictionary<int, TypeConstraint> locals,
        EvidenceSet evidence) =>
        TypeOf(local, locals) is TypeConstraint.Float { Width: 64 }
            ? new TypeConstraint.Float(64, evidence)
            : new TypeConstraint.Float(32, evidence);

    /// <summary>
    /// 只有一侧是非 System 值类型、且是乘除时，结果跟着它走：<c>scale * 0.75f</c>
    /// 仍是向量。加减是单 lane（<c>a.x - b</c>），不要提成整颗 HFA。
    /// </summary>
    private static TypeConstraint? OperatorResult(
        SemanticExpression.Binary binary,
        Func<SemanticExpression, TypeConstraint> typeOf,
        IAbiLayoutClassifier? abi = null,
        TypeConstraint? expected = null,
        IOperatorDeclarationLookup? operators = null)
    {
        if (binary.Operator is not ("*" or "*f" or "/" or "/f"))
        {
            return null;
        }

        var left = IsOperatorOverloadType(typeOf(binary.Left));
        var right = IsOperatorOverloadType(typeOf(binary.Right));
        if (left == right)
        {
            return null;
        }

        // 降层按指令定的结果是一条 32 位浮点（标量 `fmul s3, s3, s5`；向量指令在降层时已按 lane 拆成逐条标量）：机器只算了一条 lane，
        // 操作数寄存器里装着整颗多 lane 的值（`ldr q3` 重读的溢出槽）也只读第 0 条。用处要的就是那颗整值时（剥成首 lane 的算式交给收 Vector2 的 setter）
        // 才按首寄存器约定提成整颗；构造的一路、标量运算的一侧要的是这一条 lane，提成整颗会让「首实参已是整颗 T」把构造的其余几路当残渣丢掉
        // （jigsaw InitPiece 的 mainTextureOffset 丢了 y）。
        var aggregate = left ? typeOf(binary.Left) : typeOf(binary.Right);
        if (binary.Type is TypeConstraint.Float { Width: 32 }
            && HomogeneousCount(aggregate, abi) > 1
            && !(expected is TypeConstraint.ManagedValue { Type: var wanted }
                && aggregate is TypeConstraint.ManagedValue { Type: var held }
                && TypeKey.SameDefinition(wanted, held)))
        {
            return null;
        }

        // 整数乘除（GPR 上的 mul / sdiv）另一边是整数：是整数运算，值类型那一边只是定型旧了的寄存器标量
        // （g3 ArtifactsItem.PrepareItem 的 <c>myInfo.state * 100</c> 曾按 <c>Vector3 * float</c> 把 100 改成 100f、结果定成 ArtifactItem）。
        if (binary.Operator is "*" or "/" && typeOf(left ? binary.Right : binary.Left) is TypeConstraint.Integer)
        {
            return null;
        }

        // 元数据里该值类型本身没有声明对应的「值类型 × 标量」运算符（例如 Quaternion 没有 float * Quaternion / Quaternion * float）时，
        // 标量浮点乘除只是取首 lane 参与浮点运算，结果仍是标量，不能把结果局部误定成该值类型。
        if (operators is not null
            && aggregate is TypeConstraint.ManagedValue { Type: var owner }
            && typeOf(left ? binary.Right : binary.Left) is TypeConstraint.Float scalar)
        {
            var opName = binary.Operator is "*" or "*f" ? "op_Multiply" : "op_Division";
            TypeConstraint.Float?[] exactOperands = left ? [null, scalar] : [scalar, null];
            var declares = operators.DeclaresOperator(owner, opName, exactOperands);
            if (!declares && scalar.Width == 64 && binary.Operator is "*f" or "/f")
            {
                var narrow = new TypeConstraint.Float(32, binary.Evidence);
                TypeConstraint.Float?[] narrowOperands = left ? [null, narrow] : [narrow, null];
                declares = operators.DeclaresOperator(owner, opName, narrowOperands);
            }

            if (!declares)
            {
                return null;
            }
        }

        return left ? typeOf(binary.Left) : typeOf(binary.Right);
    }

    private static bool IsOperatorOverloadType(TypeConstraint type) =>
        type is TypeConstraint.ManagedValue { Type.Namespace: not "System" }
            or TypeConstraint.ManagedReference { Type: { Namespace: not "System" } };

    /// <summary>
    /// 能按 lane 拆的只有 HFA 值类型（ABI 事实齐的时候按分量数判；没有 ABI 时退回
    /// 「非 System 值类型」）。引用类型永远不是。
    /// </summary>
    private static bool IsHomogeneousLaneType(TypeConstraint type, IAbiLayoutClassifier? abi) =>
        type is TypeConstraint.ManagedValue { Type.Namespace: not "System" }
        && (abi is null || HomogeneousCount(type, abi) > 1);

    /// <summary>
    /// <c>csel</c> 一侧是整数 0、一侧是 float 常量：结果是 float，不是寄存器宽度。
    /// </summary>
    private static TypeConstraint? FloatSelectType(
        SemanticExpression.RuntimeIntrinsic intrinsic,
        Func<SemanticExpression, TypeConstraint>? typeOf = null)
    {
        if (intrinsic is not
            {
                Name: "ssa.select",
                Arguments: [_, var whenTrue, var whenFalse]
            })
        {
            return null;
        }

        if (intrinsic.Type is TypeConstraint.Float)
        {
            return intrinsic.Type;
        }

        // csel 写进通用寄存器时，选择节点本身常还是 Unknown / 64 位整数。
        if (intrinsic.Type is not (TypeConstraint.Integer { Width: >= 32 } or TypeConstraint.Unknown))
        {
            return null;
        }

        var trueFloat = IsFloatValue(whenTrue, typeOf);
        var falseFloat = IsFloatValue(whenFalse, typeOf);
        if (!trueFloat && !falseFloat)
        {
            return null;
        }

        var width = TypeOfFloat(whenTrue, typeOf) == 64 || TypeOfFloat(whenFalse, typeOf) == 64
            ? 64
            : 32;
        return new TypeConstraint.Float(width, intrinsic.Evidence);
    }

    private static bool IsFloatValue(
        SemanticExpression expression,
        Func<SemanticExpression, TypeConstraint>? typeOf = null) =>
        (typeOf?.Invoke(expression) ?? expression.Type) is TypeConstraint.Float
        || expression is SemanticExpression.Constant { Value: float or double };

    private static int TypeOfFloat(
        SemanticExpression expression,
        Func<SemanticExpression, TypeConstraint>? typeOf = null) =>
        (typeOf?.Invoke(expression) ?? expression.Type) is TypeConstraint.Float { Width: 64 }
        || expression is SemanticExpression.Constant { Value: double }
            ? 64
            : 32;

    private static SemanticStatement RewriteStatement(
        SemanticStatement statement,
        IAbiLayoutClassifier? abi,
        IReadOnlyDictionary<int, TypeConstraint> locals,
        TypeConstraint returnType,
        IValueTypePartLookup? parts,
        IReadOnlyDictionary<int, SemanticExpression>? definitions,
        ConstructedState state)
    {
        switch (statement)
        {
            case SemanticStatement.Assign assign:
                var target = Rewrite(assign.Target, abi, locals, state, parts: parts, definitions: definitions);
                var value = Rewrite(assign.Value, abi, locals, state, target.Type, parts, definitions);
                // `str s` / 字段是 float 时，机器只用 ext 结果的 lane 0。
                // imm 是按 float 滑过的字节数：ext(a, b, 4) 的 lane 0 是 a 的第二分量。
                if (target.Type is TypeConstraint.Float { Width: <= 32 })
                {
                    var defined = SemanticDefinitions.Deref(value, definitions);
                    var lane = ScalarizeVectorOperand(defined, abi, locals, parts, definitions);
                    if (!ReferenceEquals(lane, defined))
                    {
                        value = lane;
                    }
                }

                if (target is SemanticExpression.Local zeroed
                    && state.LostZeroLanes.Contains(zeroed.Id)
                    && IsLostHomogeneousSeed(assign.Value, definitions))
                {
                    value = Zero(FloatLaneType(zeroed, locals, assign.Evidence), assign.Evidence);
                }
                if (value.Type is TypeConstraint.Float { Width: <= 32 }
                    && target is SemanticExpression.Local local
                    && local.Type is TypeConstraint.Float { Width: > 32 }
                    && value is not SemanticExpression.RuntimeIntrinsic
                    {
                        Name: "insert.compound_part" or "load.compound" or "load.unknown"
                    }
                    && WideAccessEvidence.Read(value.Evidence) is not { Width: > 4 })
                {
                    target = local with { Type = value.Type };
                }

                // 标量写进内存里的 HFA：只写 lane 0 那几个字节，别的分量不动（写寄存器才把高位清零）。按整颗写就把它们清了。
                if (target is SemanticExpression.Field or SemanticExpression.ArrayElement
                    && target.Type is TypeConstraint.ManagedValue { Type: var memoryType } memory
                    && HomogeneousCount(memory, abi) > 1
                    && !IsPackedValue(value, memory, abi)
                    && value is not SemanticExpression.Constant // 常量 0 是整颗清零（`str xzr, [x, #off]`，8 字节的 Vector2），不是 lane 0。
                && IsFirstLaneScalar(value, locals)
                    && parts?.FindInstanceFieldByLayoutIndex(memoryType, 0) is { Type: TypeConstraint.Float } leading)
                {
                    target = new SemanticExpression.Field(leading.Key, target, false, leading.Type, assign.Evidence);
                }

                if (TrySplatScalarStore(target, value, abi, assign.Evidence, locals, state.DoubledSplatLocals) is { } splat)
                {
                    value = splat;
                }
                else if (TryFirstLaneScalarStore(target, value, abi, locals, assign.Evidence) is { } firstLane)
                {
                    value = firstLane;
                }
                else if (TryRetypeHomogeneousConstruction(target, value, abi, assign.Evidence) is { } retyped)
                {
                    value = retyped;
                }

                return ReferenceEquals(target, assign.Target) && ReferenceEquals(value, assign.Value)
                    ? assign
                    : assign with { Target = target, Value = value };
            case SemanticStatement.Expression expression:
                var rewritten = Rewrite(expression.Value, abi, locals, state, parts: parts, definitions: definitions);
                return ReferenceEquals(rewritten, expression.Value)
                    ? expression
                    : expression with { Value = rewritten };
            case SemanticStatement.Return { Value: { } returned } ret:
                var next = Rewrite(returned, abi, locals, state, returnType, parts, definitions);
                return ReferenceEquals(next, returned) ? ret : ret with { Value = next };
            case SemanticStatement.ConditionalBranch branch:
                var condition = Rewrite(branch.Condition, abi, locals, state, parts: parts, definitions: definitions);
                return ReferenceEquals(condition, branch.Condition)
                    ? branch
                    : branch with { Condition = condition };
            case SemanticStatement.StoreIntrinsic store:
                var arguments = RewriteAll(store.Arguments, abi, locals, state, parts: parts, definitions: definitions);
                return arguments == store.Arguments
                    ? store
                    : store with { Arguments = arguments };
            default:
                return statement;
        }
    }

    private static ImmutableArray<SemanticExpression> RewriteAll(
        ImmutableArray<SemanticExpression> arguments,
        IAbiLayoutClassifier? abi,
        IReadOnlyDictionary<int, TypeConstraint> locals,
        ConstructedState state,
        ImmutableArray<TypeConstraint> expectedTypes = default,
        IValueTypePartLookup? parts = null,
        IReadOnlyDictionary<int, SemanticExpression>? definitions = null,
        int rewriteDepth = 0)
    {
        if (arguments.IsDefaultOrEmpty)
        {
            return arguments;
        }

        ImmutableArray<SemanticExpression>.Builder? builder = null;
        for (var index = 0; index < arguments.Length; index++)
        {
            var expected = !expectedTypes.IsDefault && index < expectedTypes.Length
                ? expectedTypes[index]
                : null;
            var next = Rewrite(arguments[index], abi, locals, state, expected, parts, definitions, rewriteDepth);
            if (ReferenceEquals(next, arguments[index]))
            {
                continue;
            }

            builder ??= arguments.ToBuilder();
            builder[index] = next;
        }

        return builder?.ToImmutable() ?? arguments;
    }

    private static SemanticExpression Rewrite(
        SemanticExpression expression,
        IAbiLayoutClassifier? abi,
        IReadOnlyDictionary<int, TypeConstraint> locals,
        ConstructedState state,
        TypeConstraint? expected = null,
        IValueTypePartLookup? parts = null,
        IReadOnlyDictionary<int, SemanticExpression>? definitions = null,
        int rewriteDepth = 0,
        bool isBinaryOperand = false)
    {
        // insert.compound_part ↔ 加减互相生成时，剥 lane 再 Rewrite 会绕回去。
        // SplineMesh.Stretch 这类网格拉伸会留下这种环。
        if (rewriteDepth > 64)
        {
            return expression;
        }

        var nextDepth = rewriteDepth + 1;
        SemanticExpression current = expression switch
        {
            SemanticExpression.Local local => RetypeLocal(local, locals),
            SemanticExpression.Constant constant => NarrowConstant(constant, expected),
            SemanticExpression.Call call => RewriteCall(call, abi, locals, parts, definitions, expected, state, nextDepth),
            SemanticExpression.RuntimeIntrinsic intrinsic =>
                RewriteIntrinsic(intrinsic, abi, locals, expected, parts, definitions, state, nextDepth),
            SemanticExpression.NewObject created =>
                RewriteNewObject(created, abi, locals, parts, definitions, state, nextDepth),
            SemanticExpression.Binary binary =>
                RewriteBinary(binary, abi, locals, expected, parts, definitions, state, nextDepth),
            SemanticExpression.Field field => RewriteField(field, abi, locals, parts, definitions, state, nextDepth),
            SemanticExpression.Lambda lambda => RewriteLambda(lambda, abi, locals, parts, definitions, state),
            // 转换 / 取负的操作数里同样有 lane 读（`scvtf v0.2s` 逐 lane 之后是 `(float)lane0(v)`）；操作数的期望类型与结果无关。
            SemanticExpression.Unary unary when Rewrite(unary.Operand, abi, locals, state, parts: parts, definitions: definitions, rewriteDepth: nextDepth) is var operand
                && !ReferenceEquals(operand, unary.Operand) => unary with { Operand = operand },
            _ => expression
        };

        // 运算的操作数位置上，成对读的令牌不是向量（见 TryLiftFirstLane）：赋给值类型局部、传给值类型形参的第 0 路才代表整颗值。
        if (expected is not null
            && HomogeneousCount(expected, abi) > 1
            && TryLiftFirstLane(current, definitions, expected, abi) is { } lifted
            && !(isBinaryOperand && lifted.Type is TypeConstraint.ManagedReference))
        {
            return lifted;
        }

        return PeelIfScalarExpected(current, expected, abi, locals, parts);
    }

    private static SemanticExpression RetypeLocal(
        SemanticExpression.Local local,
        IReadOnlyDictionary<int, TypeConstraint> locals) =>
        locals.TryGetValue(local.Id, out var type)
        && !TypeConstraintShape.Same(type, local.Type)
            ? local with { Type = type }
            : local;

    private static SemanticExpression RewriteNewObject(
        SemanticExpression.NewObject created,
        IAbiLayoutClassifier? abi,
        IReadOnlyDictionary<int, TypeConstraint> locals,
        IValueTypePartLookup? parts,
        IReadOnlyDictionary<int, SemanticExpression>? definitions,
        ConstructedState state,
        int rewriteDepth)
    {
        // 引用类型的 new 是一次真分配：`new Material(source)` 是拷贝构造出的另一个对象，不是 ABI 摊开的同类型值
        // （以前按值类型收成了 `source` 本身，Car 的材质克隆就成了改原材质）。只改写实参。
        if (created.Type is TypeConstraint.ManagedReference)
        {
            var rewrittenArguments = RewriteAll(created.Arguments, abi, locals, state, parts: parts, definitions: definitions, rewriteDepth: rewriteDepth);
            return rewrittenArguments == created.Arguments ? created : created with { Arguments = rewrittenArguments };
        }

        var arguments = PeelLeadingHomogeneousArgument(
            RewriteAll(created.Arguments, abi, locals, state, parts: parts, definitions: definitions, rewriteDepth: rewriteDepth),
            parts as IInstanceFieldLookup,
            parts);
        var constructed = created.Type is TypeConstraint.ManagedValue
            ? created.Type
            : new TypeConstraint.ManagedValue(created.ObjectType, created.Evidence);
        if (abi is not null && HomogeneousCount(constructed, abi) > 1)
        {
            arguments = NarrowHomogeneousArguments(arguments);
        }

        var next = arguments == created.Arguments
            ? created
            : created with { Arguments = arguments };
        next = TryFillLostHomogeneousLane(next, parts, definitions) ?? next;
        var simplified = SimplifyConstructed(next, abi, definitions, parts, state);
        if (simplified is not SemanticExpression.NewObject packed)
        {
            return simplified;
        }

        return TryShareMissingLaneFactor(packed)
            ?? simplified;
    }

    /// <summary>
    /// HFA 构造里 N-1 路已经是同一颗值的分量，剩下一路是
    /// <c>load.unknown(default, fpOff)</c>：sp 丢了之后 z/w 常打在丢失栈槽上。
    /// 构造参数顺序就是 AAPCS64 分量顺序，缺的那路补回对应字段。
    /// </summary>
    private static SemanticExpression.NewObject? TryFillLostHomogeneousLane(
        SemanticExpression.NewObject created,
        IValueTypePartLookup? parts,
        IReadOnlyDictionary<int, SemanticExpression>? definitions)
    {
        if (created.Arguments.Length is < 2 or > 4)
        {
            return null;
        }

        var lost = -1;
        SemanticExpression? receiver = null;
        for (var index = 0; index < created.Arguments.Length; index++)
        {
            var argument = created.Arguments[index];
            if (LostLoadCount(argument, definitions) == 1)
            {
                if (lost >= 0)
                {
                    return null;
                }

                lost = index;
                continue;
            }

            if (!TryPeelLaneReceiver(argument, index, definitions, out var aggregate))
            {
                return null;
            }

            if (receiver is null)
            {
                receiver = aggregate;
            }
            else if (!SameSource(receiver, aggregate))
            {
                return null;
            }
        }

        if (lost < 0
            || receiver is null
            || LostLaneField(created.ObjectType, lost, parts, created.Evidence)
                is not { } component
            || ReplaceLostLoad(
                created.Arguments[lost],
                new SemanticExpression.Field(
                    component.Key,
                    receiver,
                    false,
                    component.Type,
                    created.Evidence),
                definitions) is not { } filled)
        {
            return null;
        }

        return created with { Arguments = created.Arguments.SetItem(lost, filled) };
    }

    private static InstanceFieldBinding? LostLaneField(
        TypeKey owner,
        int index,
        IValueTypePartLookup? parts,
        EvidenceSet evidence)
    {
        if (parts?.FindInstanceFieldByLayoutIndex(owner, index) is { } bound)
        {
            return bound;
        }

        var name = index switch
        {
            0 => "x",
            1 => "y",
            2 => "z",
            3 => "w",
            _ => null
        };
        return name is null
            ? null
            : new InstanceFieldBinding(
                new FieldKey(owner, name),
                new TypeConstraint.Float(32, evidence));
    }

    private static bool TryPeelLaneReceiver(
        SemanticExpression expression,
        int index,
        IReadOnlyDictionary<int, SemanticExpression>? definitions,
        out SemanticExpression aggregate)
    {
        if (TryLaneAggregate(expression, index, definitions, out aggregate))
        {
            return true;
        }

        var current = DeepLane(expression, definitions);
        return current is SemanticExpression.Binary binary
            && (TryLaneAggregate(binary.Left, index, definitions, out aggregate)
                || TryLaneAggregate(binary.Right, index, definitions, out aggregate));
    }

    private static SemanticExpression DeepLane(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression>? definitions)
    {
        var current = expression;
        for (var depth = 0; depth < 8; depth++)
        {
            var next = LaneArgument(current, definitions);
            if (ReferenceEquals(next, current))
            {
                break;
            }

            current = next;
        }

        return current;
    }

    private static int LostLoadCount(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression>? definitions,
        HashSet<int>? visiting = null,
        int depth = 0)
    {
        if (depth > 64)
        {
            return 0;
        }

        visiting ??= [];
        if (expression is SemanticExpression.Local local && !visiting.Add(local.Id))
        {
            return 0;
        }

        var current = DeepLane(expression, definitions);
        if (IsLostUnknownLoad(current, definitions))
        {
            return 1;
        }

        return current switch
        {
            SemanticExpression.Binary binary =>
                LostLoadCount(binary.Left, definitions, visiting, depth + 1)
                + LostLoadCount(binary.Right, definitions, visiting, depth + 1),
            SemanticExpression.Unary unary =>
                LostLoadCount(unary.Operand, definitions, visiting, depth + 1),
            SemanticExpression.RuntimeIntrinsic intrinsic =>
                intrinsic.Arguments.Sum(argument =>
                    LostLoadCount(argument, definitions, visiting, depth + 1)),
            _ => 0
        };
    }

    private static bool IsLostUnknownLoad(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression>? definitions)
    {
        if (expression is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown" or "load.compound",
                Arguments.Length: >= 2
            } load
            || !SemanticConstants.TryInt64(load.Arguments[1], out var offset)
            || offset is < 1 or > 4096)
        {
            return false;
        }

        var basis = DeepLane(load.Arguments[0], definitions);
        return FramePointerAddressFolding.IsZeroLikeBase(basis)
            || basis is SemanticExpression.Constant { Value: null or 0 or 0L or 0UL or 0u }
            || basis is SemanticExpression.Local local
                && definitions is not null
                && !definitions.ContainsKey(local.Id);
    }

    private static SemanticExpression? ReplaceLostLoad(
        SemanticExpression expression,
        SemanticExpression replacement,
        IReadOnlyDictionary<int, SemanticExpression>? definitions)
    {
        var current = DeepLane(expression, definitions);
        if (IsLostUnknownLoad(current, definitions))
        {
            return replacement;
        }

        switch (current)
        {
            case SemanticExpression.Binary binary:
                var leftCount = LostLoadCount(binary.Left, definitions);
                var rightCount = LostLoadCount(binary.Right, definitions);
                if (leftCount == 1 && rightCount == 0)
                {
                    return binary with
                    {
                        Left = ReplaceLostLoad(binary.Left, replacement, definitions) ?? binary.Left
                    };
                }

                if (rightCount == 1 && leftCount == 0)
                {
                    return binary with
                    {
                        Right = ReplaceLostLoad(binary.Right, replacement, definitions) ?? binary.Right
                    };
                }

                return null;
            case SemanticExpression.Unary unary
                when LostLoadCount(unary.Operand, definitions) == 1:
                return unary with
                {
                    Operand = ReplaceLostLoad(unary.Operand, replacement, definitions)
                        ?? unary.Operand
                };
            default:
                return null;
        }
    }

    private static ImmutableArray<SemanticExpression> NarrowHomogeneousArguments(
        ImmutableArray<SemanticExpression> arguments)
    {
        if (arguments.IsDefaultOrEmpty)
        {
            return arguments;
        }

        var builder = arguments.ToBuilder();
        var changed = false;
        for (var index = 0; index < builder.Count; index++)
        {
            var next = NarrowExactFloatConstant(builder[index]);
            changed |= !ReferenceEquals(next, builder[index]);
            builder[index] = next;
        }

        return changed ? builder.ToImmutable() : arguments;
    }

    /// <summary>
    /// AAPCS64 把 HFA 第一 lane 留在整颗结构体上，后面几路已经是
    /// <c>.g / .y</c> 这种实例字段。构造函数要的是第一字段，不是整颗。
    /// 字段查找对不上时，用同构聚合的 lane 名约定（<c>r/g/b/a</c>、<c>x/y/z/w</c>）
    /// 补第一分量——这是 ABI 字段名，不是某个游戏的 IR。
    /// </summary>
    public static ImmutableArray<SemanticExpression> PeelLeadingHomogeneousArgument(
        ImmutableArray<SemanticExpression> arguments,
        IInstanceFieldLookup? lookup = null,
        IValueTypePartLookup? parts = null)
    {
        if (arguments.Length < 2
            || arguments[0].Type is not TypeConstraint.ManagedValue { Type: { } owner }
            || !TrailingAreLanesOf(arguments, owner))
        {
            return arguments;
        }

        var first = BindLeadingLane(arguments, owner, lookup, parts);
        if (first is null)
        {
            return arguments;
        }

        var peeled = arguments.ToBuilder();
        peeled[0] = new SemanticExpression.Field(
            first.Key,
            arguments[0],
            false,
            first.Type,
            arguments[0].Evidence);
        return peeled.ToImmutable();
    }

    private static bool TrailingAreLanesOf(
        ImmutableArray<SemanticExpression> arguments,
        TypeKey owner)
    {
        for (var index = 1; index < arguments.Length; index++)
        {
            if (!IsLaneOf(arguments[index], owner, index))
            {
                return false;
            }
        }

        return true;
    }

    private static bool IsLaneOf(SemanticExpression argument, TypeKey owner, int index) =>
        argument switch
        {
            SemanticExpression.Field { IsStatic: false, Key.DeclaringType: { } declaring }
                when TypeKey.SameDefinition(declaring, owner) =>
                true,
            SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.compound_part",
                Arguments.Length: 2
            } part
                when SemanticConstants.TryInt64(part.Arguments[1], out var lane)
                    && lane == index
                    && TypeKeyOf(part.Arguments[0].Type) is { } aggregate
                    && TypeKey.SameDefinition(aggregate, owner) =>
                true,
            _ => false
        };

    private static InstanceFieldBinding? BindLeadingLane(
        ImmutableArray<SemanticExpression> arguments,
        TypeKey owner,
        IInstanceFieldLookup? lookup,
        IValueTypePartLookup? parts)
    {
        // 闭合实例上直接按实例取（ValueTuple<int, int> 的 Item1 是 int）：下面按兄弟字段的声明类型找到的是定义上的字段，类型还是形参 T。
        if (owner.IsConstructed
            && (parts?.FindInstanceFieldByLayoutIndex(owner, 0, owner) ?? lookup?.FindInstanceField(owner, 0, owner)) is { } closed)
        {
            return closed;
        }

        parts ??= lookup as IValueTypePartLookup;
        // ARM64 HFA 裸值寄存器（arguments[0]）总是占据结构体偏移 0（第 0 号布局字段，如 Vector3.x / Color.r），
        // 绝不可直接从 arguments[1] 倒退一位猜测（否则 new Vector2(pos.x, pos.z) 会被错写成 new Vector2(pos.y, pos.z)）。
        var fromOwner = parts?.FindInstanceFieldByLayoutIndex(owner, 0, owner)
            ?? lookup?.FindInstanceField(owner, 0, owner);
        if (fromOwner is not null)
        {
            return fromOwner;
        }

        if (arguments[1] is SemanticExpression.Field { Key: var key })
        {
            var fromDeclared = parts?.FindInstanceFieldByLayoutIndex(
                key.DeclaringType,
                0,
                key.DeclaringType)
                ?? lookup?.FindInstanceField(key.DeclaringType, 0, key.DeclaringType);
            if (fromDeclared is not null)
            {
                return fromDeclared;
            }

            if (LeadingHomogeneousLaneName([key.Name]) is not null)
            {
                var adjacent = lookup?.FindAdjacentInstanceField(
                    key.DeclaringType,
                    key.Name,
                    -1,
                    key.DeclaringType);
                if (adjacent is not null)
                {
                    return adjacent;
                }
            }
        }

        return HomogeneousLaneFallback(arguments, owner);
    }

    /// <summary>
    /// 后续分量已经是 <c>g,b,a</c> / <c>y,z,w</c> 时，缺的那一格就是 <c>r</c> / <c>x</c>。
    /// </summary>
    private static InstanceFieldBinding? HomogeneousLaneFallback(
        ImmutableArray<SemanticExpression> arguments,
        TypeKey owner)
    {
        var names = new string[arguments.Length - 1];
        for (var index = 1; index < arguments.Length; index++)
        {
            if (arguments[index] is not SemanticExpression.Field { Key.Name: { } name })
            {
                return null;
            }

            names[index - 1] = name;
        }

        var leading = LeadingHomogeneousLaneName(names);
        if (leading is null)
        {
            return null;
        }

        var declaring = arguments[1] is SemanticExpression.Field { Key.DeclaringType: { } fieldOwner }
            ? fieldOwner
            : owner;
        return new InstanceFieldBinding(
            new FieldKey(declaring, leading),
            arguments[1].Type);
    }

    internal static string? LeadingHomogeneousLaneName(IReadOnlyList<string> subsequent) =>
        MatchesLaneSuffix(["r", "g", "b", "a"], subsequent)
        ?? MatchesLaneSuffix(["x", "y", "z", "w"], subsequent);

    private static string? MatchesLaneSuffix(
        string[] lanes,
        IReadOnlyList<string> subsequent)
    {
        if (subsequent.Count == 0 || subsequent.Count >= lanes.Length)
        {
            return null;
        }

        for (var index = 0; index < subsequent.Count; index++)
        {
            if (!string.Equals(subsequent[index], lanes[index + 1], StringComparison.Ordinal))
            {
                return null;
            }
        }

        return lanes[0];
    }

    private static SemanticExpression RewriteField(
        SemanticExpression.Field field,
        IAbiLayoutClassifier? abi,
        IReadOnlyDictionary<int, TypeConstraint> locals,
        IValueTypePartLookup? parts,
        IReadOnlyDictionary<int, SemanticExpression>? definitions,
        ConstructedState state,
        int rewriteDepth)
    {
        if (field.Receiver is null)
        {
            return field;
        }

        var receiver = Rewrite(field.Receiver, abi, locals, state, parts: parts, definitions: definitions, rewriteDepth: rewriteDepth);
        if (TryLaneOfConstructed(receiver, field, parts) is { } lane)
        {
            return Rewrite(lane, abi, locals, state, field.Type, parts, definitions, rewriteDepth);
        }

        if (TryLaneOfScalar(receiver, field, locals) is { } scalar)
        {
            return scalar;
        }

        if (TryRealignComponentBinary(receiver, field) is { } realigned)
        {
            return Rewrite(realigned, abi, locals, state, field.Type, parts, definitions, rewriteDepth);
        }

        if (TryLaneOfPermute(receiver, field, locals, definitions, state) is { } permuted)
        {
            return Rewrite(permuted, abi, locals, state, field.Type, parts, definitions, rewriteDepth);
        }

        var next = ReferenceEquals(receiver, field.Receiver)
            ? field
            : ReprojectFieldReceiver(field, receiver, parts);
        return next;
    }

    /// <summary>
    /// 替换值类型字段读的接收者（寄存器混用拆分或 HFA 重定型把 <c>v:Vector2</c> 换成 <c>t:Color</c>）时，
    /// 若原字段所属类型与新接收者不同，按同字节偏移重新投影到新接收者的字段（例如 <c>Vector2.y</c>@4 → <c>Color.g</c>@4），
    /// 避免产出非法的跨类型成员访问（<c>Color.y</c>）。
    /// </summary>
    private static SemanticExpression.Field ReprojectFieldReceiver(
        SemanticExpression.Field field,
        SemanticExpression receiver,
        IValueTypePartLookup? parts)
    {
        if (field.IsStatic
            || parts is null
            || receiver.Type is not TypeConstraint.ManagedValue { Type: var actualOwner }
            || TypeKey.SameDefinition(actualOwner, field.Key.DeclaringType))
        {
            return field with { Receiver = receiver };
        }

        if (parts is IInstanceFieldLookup instanceLookup
            && instanceLookup.ValueTypeInstanceFields(field.Key.DeclaringType) is { IsDefaultOrEmpty: false } oldFields
            && instanceLookup.ValueTypeInstanceFields(actualOwner) is { IsDefaultOrEmpty: false } newFields)
        {
            foreach (var oldField in oldFields)
            {
                if (!FieldKey.SameDefinition(oldField.Key, field.Key))
                {
                    continue;
                }

                foreach (var newField in newFields)
                {
                    if (newField.Offset == oldField.Offset && SameFieldScalarShape(newField.Type, field.Type))
                    {
                        return field with
                        {
                            Key = newField.Key,
                            Receiver = receiver,
                            Type = newField.Type
                        };
                    }
                }

                break;
            }
        }
        else
        {
            for (var index = 0; index < 8; index++)
            {
                var oldField = parts.FindInstanceFieldByLayoutIndex(field.Key.DeclaringType, index);
                if (oldField is null)
                {
                    break;
                }

                if (FieldKey.SameDefinition(oldField.Key, field.Key))
                {
                    if (parts.FindInstanceFieldByLayoutIndex(actualOwner, index) is { } newField
                        && SameFieldScalarShape(newField.Type, field.Type))
                    {
                        return field with
                        {
                            Key = newField.Key,
                            Receiver = receiver,
                            Type = newField.Type
                        };
                    }

                    break;
                }
            }
        }

        return field with { Receiver = receiver };
    }

    private static bool SameFieldScalarShape(TypeConstraint left, TypeConstraint right) =>
        TypeConstraintShape.Same(left, right)
        || (left is TypeConstraint.Float { Width: var lw } && right is TypeConstraint.Float { Width: var rw } && lw == rw)
        || (left is TypeConstraint.Integer { Width: var li } && right is TypeConstraint.Integer { Width: var ri } && li == ri);

    /// <summary>
    /// 值类型在 GPR/SIMD 里的 64/128 位视图上，<c>&gt;&gt;u 32</c> 取出字节位移 4
    /// 上的那一格 32 位：<c>Vector3</c> 是 <c>.y</c>，<c>Nullable&lt;Vector3&gt;</c>
    /// 是 <c>Value.x</c>（hasValue 在 0、Value 从 4 起）。这是布局位图，不是脚本。
    /// </summary>
    private static SemanticExpression? TryHomogeneousWordShift(
        SemanticExpression.Binary binary,
        IAbiLayoutClassifier? abi,
        IReadOnlyDictionary<int, TypeConstraint> locals,
        IValueTypePartLookup? parts)
    {
        if (binary.Operator is not (">>u" or ">>" or "lsr" or "ushr" or "logical_shift_right")
            || !SemanticConstants.TryInt64(binary.Right, out var bits)
            || bits is not (32 or 64 or 96)
            || TypeOf(binary.Left, locals) is not TypeConstraint.ManagedValue { Type: { } owner } managed)
        {
            return null;
        }

        var byteOffset = (int)(bits / 8);
        var host = binary.Left;
        if (parts is IInstanceFieldLookup lookup
            && lookup.FindInstanceField(owner, byteOffset) is { } exact
            && IsWordLaneType(exact.Type))
        {
            return new SemanticExpression.Field(
                exact.Key,
                host,
                false,
                exact.Type,
                binary.Evidence);
        }

        if (parts is IInstanceFieldLookup enclosingLookup
            && enclosingLookup.FindInstanceField(owner, byteOffset) is
            {
                Type: TypeConstraint.ManagedValue { Type: { } nested }
            } enclosing
            && parts.FindInstanceFieldByLayoutIndex(nested, 0) is { } first
            && IsWordLaneType(first.Type))
        {
            var outer = new SemanticExpression.Field(
                enclosing.Key,
                host,
                false,
                enclosing.Type,
                binary.Evidence);
            // 移出来的是一格 32 位。首字段更窄、嵌套值本身正好 4 字节（Range { short lower, higher }）时这 4 个字节整颗就是它：
            // 以前一律取首字段，AreaIndexes 的 `>>u 32` 成了 `y.lower`，丢了 `y.higher`。
            if (LaneBytes(first.Type) != 4 && enclosingLookup.UnboxedInstanceSize(nested) == 4)
            {
                return outer;
            }

            return new SemanticExpression.Field(
                first.Key,
                outer,
                false,
                first.Type,
                binary.Evidence);
        }

        if (HomogeneousCount(managed, abi) > 1
            && parts?.FindInstanceFieldByLayoutIndex(owner, byteOffset / 4) is { } lane
            && IsWordLaneType(lane.Type))
        {
            return new SemanticExpression.Field(
                lane.Key,
                host,
                false,
                lane.Type,
                binary.Evidence);
        }

        if (IsNullableKey(owner)
            && owner.Arguments.Length == 1
            && byteOffset >= 4)
        {
            var inner = owner.Arguments[0];
            var innerType = new TypeConstraint.ManagedValue(inner, binary.Evidence);
            if (HomogeneousCount(innerType, abi) > 1
                && parts?.FindInstanceFieldByLayoutIndex(inner, (byteOffset - 4) / 4) is { } innerLane
                && IsWordLaneType(innerLane.Type))
            {
                var value = new SemanticExpression.Field(
                    new FieldKey(owner, "Value"),
                    host,
                    false,
                    innerType,
                    binary.Evidence);
                return new SemanticExpression.Field(
                    innerLane.Key,
                    value,
                    false,
                    innerLane.Type,
                    binary.Evidence);
            }
        }

        return null;
    }

    private static bool IsWordLaneType(TypeConstraint type) =>
        type is TypeConstraint.Float { Width: <= 32 }
            or TypeConstraint.Integer { Width: <= 32 };

    /// <summary>
    /// 浮点加减 0 是空操作。<c>v.x - Vector3.zero.y</c> 先被收成 <c>v.x - 0f</c>。
    /// </summary>
    private static SemanticExpression? TryFloatZeroIdentity(
        SemanticExpression.Binary binary,
        IReadOnlyDictionary<int, TypeConstraint> locals)
    {
        if (binary.Operator is not ("+" or "+f" or "-" or "-f")
            || (!IsFloatConstraint(TypeOf(binary, locals))
                && !IsFloatConstraint(TypeOf(binary.Left, locals))
                && !IsFloatConstraint(TypeOf(binary.Right, locals))))
        {
            return null;
        }

        if (IsFloatZero(binary.Right))
        {
            return binary.Left;
        }

        if (binary.Operator is "+" or "+f" && IsFloatZero(binary.Left))
        {
            return binary.Right;
        }

        return null;
    }

    private static bool IsFloatZero(SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.Constant { Value: 0 or 0L or 0UL or 0f or 0d } => true,
            SemanticExpression.Constant { Value: float number } => number == 0f,
            SemanticExpression.Constant { Value: double number } => number == 0d,
            _ => false
        };

    /// <summary>
    /// 分量减法已经是 float，NEON 却仍写成 <c>(a.x - b.x).x</c>。首 lane
    /// 对标量就是它自己。
    ///
    /// <c>dup</c> 把一颗 float32 立即数铺进 q 寄存器后，每个 lane 读回来都是
    /// 那颗数。32 位位型装不下一颗 Vector3，所以 .y/.z 不是另一个字段。
    /// </summary>
    private static SemanticExpression? TryLaneOfScalar(
        SemanticExpression receiver,
        SemanticExpression.Field field,
        IReadOnlyDictionary<int, TypeConstraint> locals)
    {
        if (field.Key.Name is not ("x" or "y" or "z" or "w" or "r" or "g" or "b" or "a"))
        {
            return null;
        }

        if (TryFloatImmediateSplat(receiver) is { } splat)
        {
            return splat;
        }

        if (field.Key.Name is not ("x" or "r"))
        {
            return null;
        }

        if (TypeOf(receiver, locals) is TypeConstraint.Float)
        {
            return receiver;
        }

        return receiver is SemanticExpression.Binary binary
            && IsScalarFloat32(binary.Left, locals)
            && IsScalarFloat32(binary.Right, locals)
                ? receiver
                : null;
    }

    /// <summary>
    /// 逐 lane 拼出来的 HFA 局部上的一条 lane（<c>m.x</c>，<c>m = new Vector4(fcmgt(a.x, b.x), …)</c>）：那条 lane 的构造实参。
    /// 掩码寄存器拆 lane 之后，按 lane 的选择要看穿这一层才认得出比较（<see cref="Arm64IeeeFloatFolding"/>）。
    /// </summary>
    internal static SemanticExpression? ConstructedLane(
        SemanticExpression.Field field,
        IReadOnlyDictionary<int, SemanticExpression> definitions) =>
        TryProjectConstructorLane(field, definitions);

    /// <summary>
    /// <c>new Quaternion(x, y, z, w).z</c> 就是构造实参 z。分量序是这些 HFA 的 ABI，
    /// 和 Unity 版本无关。局部上的构造如果实参里还有调用，就不展开，避免算两遍。
    /// </summary>
    private static SemanticExpression? TryProjectConstructorLane(
        SemanticExpression.Field field,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (!TryHomogeneousLaneIndex(field.Key.Name, out var index)
            || field.Receiver is not { } receiver)
        {
            return null;
        }

        var host = SemanticDefinitions.Deref(receiver, definitions);
        if (host is not SemanticExpression.NewObject created
            || created.Arguments.Length != HomogeneousConstructorCount(created.ObjectType.Name)
            || index >= created.Arguments.Length)
        {
            return null;
        }

        var lane = created.Arguments[index];
        if (receiver is SemanticExpression.Local
            && SemanticExpressionWalk.All(lane).Any(expression => expression is SemanticExpression.Call))
        {
            return null;
        }

        return lane;
    }

    /// <summary>
    /// NEON <c>fmul</c>/<c>fadd</c> 是按 lane 做的。<c>(q * p.y).x</c> 是
    /// <c>q.x * p.y</c>，<c>(q * p).x</c> 是 <c>q.x * p.x</c>。不是 Hamilton 的 <c>op_Multiply</c>。
    /// </summary>
    private static SemanticExpression RewriteProjected(
        SemanticExpression projected,
        IAbiLayoutClassifier? abi,
        IReadOnlyDictionary<int, TypeConstraint> locals,
        IValueTypePartLookup? parts,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        LeftoverState state,
        int projectDepth) =>
        SemanticExpressionRewrite.Expression(
            projected,
            expression => FoldLeftoverExpression(expression, abi, locals, parts, definitions, state, projectDepth));

    private static SemanticExpression? TryProjectVectorBinaryLane(
        SemanticExpression.Field field,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, TypeConstraint> locals)
    {
        if (!TryHomogeneousLaneIndex(field.Key.Name, out var index)
            || field.Receiver is not { } receiver)
        {
            return null;
        }

        var host = SemanticDefinitions.Deref(receiver, definitions);
        if (host is not SemanticExpression.Binary
            {
                Operator: "+f" or "-f" or "*f" or "/f"
            } binary
            || (IsScalarFloat32(binary.Left, locals) && IsScalarFloat32(binary.Right, locals)))
        {
            return null;
        }

        var left = VectorLane(binary.Left, index, field.Evidence, locals);
        var right = VectorLane(binary.Right, index, field.Evidence, locals);
        if (left is null || right is null)
        {
            return null;
        }

        return new SemanticExpression.Binary(
            binary.Operator,
            left,
            right,
            new TypeConstraint.Float(32, field.Evidence),
            field.Evidence);
    }

    private static SemanticExpression? VectorLane(
        SemanticExpression expression,
        int index,
        EvidenceSet evidence,
        IReadOnlyDictionary<int, TypeConstraint> locals)
    {
        if (IsScalarFloat32(expression, locals))
        {
            return expression;
        }

        if (TypeOf(expression, locals) is TypeConstraint.ManagedValue { Type: { } key }
            && LaneName(key.Name, index) is { } name)
        {
            return new SemanticExpression.Field(
                new FieldKey(key, name),
                expression,
                false,
                new TypeConstraint.Float(32, evidence),
                evidence);
        }

        if (TypeOf(expression, locals) is TypeConstraint.Float { Width: >= 128 })
        {
            return new SemanticExpression.RuntimeIntrinsic(
                "load.compound_part",
                [
                    expression,
                    new SemanticExpression.Constant(
                        (long)index,
                        new TypeConstraint.Integer(32, Signedness.Signed, evidence),
                        evidence)
                ],
                new TypeConstraint.Float(32, evidence),
                evidence);
        }

        return null;
    }

    private static string? LaneName(string typeName, int index) => (typeName, index) switch
    {
        ("Color", 0) => "r",
        ("Color", 1) => "g",
        ("Color", 2) => "b",
        ("Color", 3) => "a",
        ("Vector2", 0) or ("Vector3", 0) or ("Vector4", 0) or ("Quaternion", 0) => "x",
        ("Vector2", 1) or ("Vector3", 1) or ("Vector4", 1) or ("Quaternion", 1) => "y",
        ("Vector3", 2) or ("Vector4", 2) or ("Quaternion", 2) => "z",
        ("Vector4", 3) or ("Quaternion", 3) => "w",
        _ => null
    };

    private static int HomogeneousConstructorCount(string name) => name switch
    {
        "Vector2" => 2,
        "Vector3" => 3,
        "Vector4" or "Quaternion" or "Color" => 4,
        _ => 0
    };

    /// <summary>
    /// 只认能无损看成源码字面量的 32 位位型。<c>5</c> 这种小整数、以及
    /// 64 位里并排的两颗 float，都不是 <c>dup</c>。
    /// </summary>
    private static SemanticExpression? TryFloatImmediateSplat(SemanticExpression receiver)
    {
        if (receiver is SemanticExpression.Constant { Value: float } already)
        {
            return already;
        }

        if (receiver is SemanticExpression.Constant { Value: double value } asDouble
            && CanNarrowToFloat(value))
        {
            return Float32(asDouble, (float)value);
        }

        if (receiver is not SemanticExpression.Constant constant
            || !SemanticConstants.TryInt64(constant.Value, out var bits)
            || bits is < int.MinValue or > uint.MaxValue
            || ConstantPoolFolding.TryNiceFloat(unchecked((uint)bits)) is not { } decoded)
        {
            return null;
        }

        return Float32(constant, decoded);
    }

    /// <summary>
    /// 向量加减是按 lane 做的。<c>(a.x + b.x).z</c> 是 lowering 把 x 的和
    /// 又套了一层字段；对应分量是 <c>a.z + b.z</c>，不是把 x 的和再取 .z。
    /// </summary>
    private static SemanticExpression? TryRealignComponentBinary(
        SemanticExpression receiver,
        SemanticExpression.Field field)
    {
        if (receiver is not SemanticExpression.Binary binary
            || binary.Operator is not ("+" or "+f" or "-" or "-f" or "*" or "*f" or "/" or "/f")
            || !TryComponentField(binary.Left, out var left)
            || !TryComponentField(binary.Right, out var right)
            || !SameLaneFamily(left.Key.Name, field.Key.Name)
            || !SameLaneFamily(right.Key.Name, field.Key.Name)
            || left.Key.Name != right.Key.Name
            || !TypeKey.SameDefinition(left.Key.DeclaringType, field.Key.DeclaringType)
            || !TypeKey.SameDefinition(right.Key.DeclaringType, field.Key.DeclaringType))
        {
            return null;
        }

        if (left.Key.Name == field.Key.Name)
        {
            return binary;
        }

        return binary with
        {
            Left = RetargetLane(left, field),
            Right = RetargetLane(right, field),
            Type = field.Type
        };
    }

    private static SemanticExpression.Field RetargetLane(
        SemanticExpression.Field source,
        SemanticExpression.Field requested) =>
        source with
        {
            Key = new FieldKey(source.Key.DeclaringType, requested.Key.Name, requested.Key.Token),
            Type = requested.Type
        };

    private static bool TryComponentField(
        SemanticExpression expression,
        out SemanticExpression.Field field)
    {
        if (expression is SemanticExpression.Field candidate
            && candidate.Key.Name is "x" or "y" or "z" or "w" or "r" or "g" or "b" or "a")
        {
            field = candidate;
            return true;
        }

        field = null!;
        return false;
    }

    private static bool SameLaneFamily(string left, string right)
    {
        var xyzw = left is "x" or "y" or "z" or "w" && right is "x" or "y" or "z" or "w";
        var rgba = left is "r" or "g" or "b" or "a" && right is "r" or "g" or "b" or "a";
        return xyzw || rgba;
    }

    /// <summary>
    /// <c>(a + b) * k</c> 是逐 lane 的。三路里两路已经乘上同一个 k，
    /// 剩下一路还是裸的加法，就是那一路的乘法被字段投影吃掉了。
    /// </summary>
    private static SemanticExpression? TryShareMissingLaneFactor(SemanticExpression.NewObject created)
    {
        if (created.Arguments.Length is < 3 or > 4)
        {
            return null;
        }

        SemanticExpression? factor = null;
        string? mul = null;
        string? innerOp = null;
        SemanticExpression? leftReceiver = null;
        SemanticExpression? rightReceiver = null;
        var factored = 0;
        var bare = -1;
        foreach (var (index, argument) in created.Arguments.Index())
        {
            if (TryFactoredLane(argument, out var inner, out var laneFactor, out var laneMul))
            {
                if (!TryComponentAdd(inner, out var add, out var left, out var right))
                {
                    return null;
                }

                if (factor is null)
                {
                    factor = laneFactor;
                    mul = laneMul;
                    innerOp = add;
                    leftReceiver = left.Receiver;
                    rightReceiver = right.Receiver;
                }
                else if (mul != laneMul
                    || innerOp != add
                    || !SameFactor(factor, laneFactor)
                    || !SameReceiver(leftReceiver, left.Receiver)
                    || !SameReceiver(rightReceiver, right.Receiver))
                {
                    return null;
                }

                factored++;
                continue;
            }

            if (TryComponentAdd(argument, out var bareOp, out var bareLeft, out var bareRight))
            {
                if (bare >= 0)
                {
                    return null;
                }

                if (innerOp is null)
                {
                    innerOp = bareOp;
                    leftReceiver = bareLeft.Receiver;
                    rightReceiver = bareRight.Receiver;
                }
                else if (innerOp != bareOp
                    || !SameReceiver(leftReceiver, bareLeft.Receiver)
                    || !SameReceiver(rightReceiver, bareRight.Receiver))
                {
                    return null;
                }

                bare = index;
                continue;
            }

            return null;
        }

        if (factored < 2 || bare < 0 || factor is null || mul is null)
        {
            return null;
        }

        var bareBinary = (SemanticExpression.Binary)created.Arguments[bare];
        var scaled = new SemanticExpression.Binary(
            mul,
            bareBinary,
            factor,
            bareBinary.Type,
            bareBinary.Evidence);
        return created with { Arguments = created.Arguments.SetItem(bare, scaled) };
    }

    private static bool TryFactoredLane(
        SemanticExpression argument,
        out SemanticExpression inner,
        out SemanticExpression factor,
        out string mul)
    {
        inner = null!;
        factor = null!;
        mul = "";
        if (argument is not SemanticExpression.Binary binary
            || binary.Operator is not ("*" or "*f" or "/" or "/f"))
        {
            return false;
        }

        if (binary.Right is SemanticExpression.Constant && binary.Left is SemanticExpression.Binary)
        {
            inner = binary.Left;
            factor = binary.Right;
            mul = binary.Operator;
            return true;
        }

        if (binary.Operator is "*" or "*f"
            && binary.Left is SemanticExpression.Constant
            && binary.Right is SemanticExpression.Binary)
        {
            inner = binary.Right;
            factor = binary.Left;
            mul = binary.Operator;
            return true;
        }

        return false;
    }

    private static bool TryComponentAdd(
        SemanticExpression expression,
        out string op,
        out SemanticExpression.Field left,
        out SemanticExpression.Field right)
    {
        op = "";
        left = null!;
        right = null!;
        if (expression is not SemanticExpression.Binary binary
            || binary.Operator is not ("+" or "+f" or "-" or "-f")
            || !TryComponentField(binary.Left, out left)
            || !TryComponentField(binary.Right, out right)
            || left.Key.Name != right.Key.Name
            || !SameLaneFamily(left.Key.Name, right.Key.Name))
        {
            return false;
        }

        op = binary.Operator;
        return true;
    }

    private static bool SameFactor(SemanticExpression left, SemanticExpression right)
    {
        if (left is SemanticExpression.Constant leftConstant
            && right is SemanticExpression.Constant rightConstant)
        {
            return Equals(leftConstant.Value, rightConstant.Value);
        }

        return SameReceiver(left, right);
    }

    private static bool SameReceiver(SemanticExpression? left, SemanticExpression? right) =>
        (left, right) switch
        {
            (null, null) => true,
            (SemanticExpression.Local a, SemanticExpression.Local b) => a.Id == b.Id,
            (SemanticExpression.Parameter a, SemanticExpression.Parameter b) => a.Index == b.Index,
            (SemanticExpression.Field a, SemanticExpression.Field b) =>
                a.Key.Name == b.Key.Name
                && TypeKey.SameDefinition(a.Key.DeclaringType, b.Key.DeclaringType)
                && SameReceiver(a.Receiver, b.Receiver),
            _ => false
        };

    /// <summary>
    /// <c>new Vector3(a, b, c).x</c> 就是 <c>a</c>。NEON 残余常先拼一颗 HFA 再取首 lane。
    /// </summary>
    private static SemanticExpression? TryLaneOfConstructed(
        SemanticExpression receiver,
        SemanticExpression.Field field,
        IValueTypePartLookup? parts)
    {
        if (receiver is not SemanticExpression.NewObject created
            || created.Arguments.IsDefaultOrEmpty
            || !TypeKey.SameDefinition(created.ObjectType, field.Key.DeclaringType)
            || LaneIndex(field, parts) is not { } index
            || index < 0
            || index >= created.Arguments.Length)
        {
            return null;
        }

        return created.Arguments[index];
    }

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
                (!IsFloatConstraint(TypeOf(value, locals))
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
            && UnknownStoreFolding.TryAddress(interior, out var owner, out var inside)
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
                rightExpected = IsScalarArithmetic(binary.Right) ? null : leftType;
            }

            if (IsOperatorOverloadType(rightType))
            {
                leftExpected = IsScalarArithmetic(binary.Left) ? null : rightType;
            }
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
    private static bool IsScalarFloat32(
        SemanticExpression expression,
        IReadOnlyDictionary<int, TypeConstraint> locals)
    {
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
        var leftHfa = IsHomogeneousLaneType(leftType, abi)
            && (binary.Left is not SemanticExpression.Parameter lp || !ByRefParameterAccessFolding.IsByRef(lp));
        var rightHfa = IsHomogeneousLaneType(rightType, abi)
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
        if (!IsHomogeneousLaneType(leftType, abi))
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
            || !IsHomogeneousLaneType(TypeOf(expression, locals), abi)
            || expression is SemanticExpression.Parameter parameter && ByRefParameterAccessFolding.IsByRef(parameter)
            || expression is SemanticExpression.RuntimeIntrinsic { Name: "load.compound_part" }
            || expression is SemanticExpression.Binary)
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
        IReadOnlyDictionary<int, SemanticExpression>? definitions)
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

        return FramePointerAddressFolding.IsLostStackAllocation(basis)
            || FramePointerAddressFolding.IsFrameAddress(basis)
            || basis is SemanticExpression.Local
            {
                PreferredName: "sp" or "wsp" or "fp" or "x29"
            };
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
            ? new SemanticExpression.Constant((float)number, element, evidence)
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
                SemanticExpression.Call call => call.Arguments.Any(argument => roots.Any(root => SameRoot(root, argument))),
                SemanticExpression.RuntimeIntrinsic intrinsic => intrinsic.Arguments.Any(argument => roots.Any(root => SameRoot(root, argument))),
                _ => false
            });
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
        || expression is SemanticExpression.Binary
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
