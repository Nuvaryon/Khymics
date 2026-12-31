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

    private static bool IsUnityVector(TypeKey type, string name) =>
        type.Namespace == "UnityEngine"
        && type.Name == name
        && type.Assembly is "UnityEngine.CoreModule.dll" or "UnityEngine.dll" or "";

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
        var readLocalIds = new HashSet<int>();
        foreach (var st in method.Blocks.SelectMany(b => b.Statements))
        {
            foreach (var root in SemanticExpressionWalk.Roots(st))
            {
                foreach (var l in SemanticExpressionWalk.All(root).OfType<SemanticExpression.Local>())
                {
                    readLocalIds.Add(l.Id);
                }
            }
        }

        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var changed = false;
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            for (var index = 0; index < block.Statements.Length; index++)
            {
                var statement = block.Statements[index];
                if (statement is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local unreadSplatLoc,
                        Value: SemanticExpression.RuntimeIntrinsic { Name: "arm64.lane_splat" or "arm64.dup" }
                    }
                    && !readLocalIds.Contains(unreadSplatLoc.Id)
                    && index < block.Statements.Length - 1)
                {
                    statements.Add(statement);
                    continue;
                }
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

        var targetAbi = TargetAbiDescriptor.For(method.Abi);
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
                    && IsFrameCompoundLoad(assign.Value, definitions, targetAbi))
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
            || insert.AccessWidth > 4
            || insert.Type is TypeConstraint.Integer)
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
                        && !IsUnityVector(customPair, "Vector2")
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
        if (IsIntegerBitwiseOrShift(expression) || IsBitCastOfNonFloat(expression, locals))
        {
            return false;
        }

        if (expression.Type is TypeConstraint.Float { Width: <= 32 })
        {
            return true;
        }

        switch (expression)
        {
            case SemanticExpression.Field field:
                return field.Type is TypeConstraint.Float { Width: <= 32 } or TypeConstraint.Unknown;
            case SemanticExpression.Constant constant:
                return constant.Type is TypeConstraint.Float { Width: <= 32 }
                    || constant.Value is float or 0d or 0f
                    || (SemanticConstants.TryInt64(constant.Value, out var zeroBits) && zeroBits == 0);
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
            if (FieldKey.TokenCompatibleEquals(binding.Key, first.Key))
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

        // `dup v.2s/4s, wN` 把通用寄存器里的 IEEE-754 float32 位型（如 0x3F333333 = 0.7f）直接铺进浮点向量通道：
        // 仅当目标向量类型为 Float 且位型是正规有限 float32（排除 1、2 等非正规小整数与 NaN/Inf）时还原为精确 float 常量。
        if (current.Type is TypeConstraint.Float
            && broadcast is SemanticExpression.Constant { Type: TypeConstraint.Integer or TypeConstraint.Conflict or TypeConstraint.Unknown } bitConst
            && SemanticConstants.TryInt64(bitConst, out var rawBits)
            && unchecked((ulong)rawBits) <= uint.MaxValue)
        {
            var bits = unchecked((uint)rawBits);
            if (bits == 0u || (bits & 0x7F80_0000u) is > 0u and < 0x7F80_0000u)
            {
                return new SemanticExpression.Constant(
                    BitConverter.UInt32BitsToSingle(bits),
                    new TypeConstraint.Float(32, evidence),
                    evidence);
            }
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
        var readLocalIds = new HashSet<int>();
        foreach (var st in method.Blocks.SelectMany(b => b.Statements))
        {
            foreach (var root in SemanticExpressionWalk.Roots(st))
            {
                foreach (var l in SemanticExpressionWalk.All(root).OfType<SemanticExpression.Local>())
                {
                    readLocalIds.Add(l.Id);
                }
            }
        }

        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var changed = false;
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            for (var index = 0; index < block.Statements.Length; index++)
            {
                var statement = block.Statements[index];
                if (statement is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local unreadSplatLoc,
                        Value: SemanticExpression.RuntimeIntrinsic { Name: "arm64.lane_splat" or "arm64.dup" }
                    }
                    && !readLocalIds.Contains(unreadSplatLoc.Id)
                    && index < block.Statements.Length - 1)
                {
                    statements.Add(statement);
                    continue;
                }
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
}
