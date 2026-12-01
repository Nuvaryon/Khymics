using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics.JointSolver;

/// <summary>
/// 位切片寄存器与小结构体格（Phase 2C）：
/// <list type="number">
/// <item><b>标量 <c>load.compound_part(scalar, 0)</c> 归约</b>：当源表达式已归约为 32/64 位标量或引用
/// （不再是未解开的宽读令牌）时，位切片 <c>[0, width)</c> 恒等于源本身（根治 <c>ItemCardComponentUpgradeProgress</c> 等残留）。</item>
/// <item><b>打包 <c>Nullable&lt;T&gt;</c> 精确位切片投影</b>：当 64 位寄存器中打包的 <c>Nullable&lt;float&gt;</c> / <c>Nullable&lt;int&gt;</c>
/// 直接参与浮点取负或算术运算（如 <c>-nullableFloat</c>）时，按字段布局精确投影高 32 位 <c>value</c> 字段，
/// 防止错投偏移 0 的 <c>bool hasValue</c>（根治 <c>EnemyAiming.cs:192</c> <c>-(float_.HasValue)</c> 静默错码）。</item>
/// <item><b>单不动点耦合编排</b>：统一调度寄存器值构造、位切片字段投影、移位字段提取与首寄存器字投影，
/// 替代原先在 <see cref="Pipeline.DefaultSemanticAnalysisStage"/> 中散落重复调用 14 次的瀑布流。</item>
/// </list>
/// </summary>
public static class BitSliceRegisterLattice
{
    public static (SemanticMethod Method, int Folded) Apply(
        SemanticMethod method,
        IInstanceFieldLookup? fields,
        bool includeFirstWord = true,
        bool hasNewRegisterReturns = false)
    {
        ArgumentNullException.ThrowIfNull(method);
        var current = method;
        var totalFolded = 0;

        // 第 1 步：归约已标量化的 load.compound_part(scalar, 0) 与打包 Nullable<T> 的算术位切片投影（严格幂等）
        var (cleaned, cleanFolded) = FoldScalarCompoundPartsAndPackedNullableSlices(current, fields);
        if (cleanFolded > 0)
        {
            current = cleaned;
            totalFolded += cleanFolded;
        }

        if (fields is null)
        {
            return (current, totalFolded);
        }

        // 第 2 步：仅当本轮新接回了调用结果寄存器/第二返回字时，对新暴露的寄存器字跑构造与位切片字段投影，
        // 绝不对已定型的打包小结构体（如 WorldSystem<T>.AreaIndexes / Range）盲目重复二次投影。
        if (hasNewRegisterReturns)
        {
            var constructed = RegisterValueConstructionFolding.Apply(current, fields);
            var projected = RegisterWordFieldFolding.Apply(constructed.Method, fields);
            var laneDelta = constructed.Folded + projected.Folded;
            if (laneDelta > 0)
            {
                current = DeadLocalElimination.Apply(projected.Method).Method;
                totalFolded += laneDelta;
            }
        }

        // 第 3 步：首寄存器字投影 + 掩码切片提取（仅在主联立轮执行一次）
        if (includeFirstWord)
        {
            // 先修正打包 Nullable<float>/Nullable<int> 在算术位置上的高半字投影，防止 FirstRegisterWordFolding 错投偏移 0 的 hasValue。
            var (guarded, guardFolded) = FoldScalarCompoundPartsAndPackedNullableSlices(current, fields);
            if (guardFolded > 0)
            {
                current = guarded;
                totalFolded += guardFolded;
            }

            var firstWords = FirstRegisterWordFolding.Apply(current, fields);
            if (firstWords.Folded > 0)
            {
                current = DeadLocalElimination.Apply(FloatClampFolding.Apply(firstWords.Method, exactMinMax: true).Method).Method;
                totalFolded += firstWords.Folded;

                // 接收者从整颗值类型投影到首引用字段后，仅当仍存在 load.register_lane 时再做一次字段投影。
                if (HasRegisterLaneLoad(current))
                {
                    var projectedAfterWords = RegisterWordFieldFolding.Apply(current, fields);
                    if (projectedAfterWords.Folded > 0)
                    {
                        current = DeadLocalElimination.Apply(projectedAfterWords.Method).Method;
                        totalFolded += projectedAfterWords.Folded;
                    }
                }
            }

            var masked = RegisterWordFieldFolding.FoldMaskedFields(current, fields);
            if (masked.Folded > 0)
            {
                current = LocalTypeUnification.Apply(LocalTypeSolver.Apply(masked.Method, fields).Method).Method;
                totalFolded += masked.Folded;
            }
        }

        return (current, totalFolded);
    }

    private static bool HasRegisterLaneLoad(SemanticMethod method) =>
        method.Blocks
            .SelectMany(block => block.Statements)
            .SelectMany(SemanticExpressionWalk.All)
            .Any(node => node is SemanticExpression.RuntimeIntrinsic { Name: RegisterLanes.Load });

    /// <summary>
    /// 纯局部规则：
    /// 1) <c>load.compound_part(expr, 0)</c> 当 <c>expr</c> 是已定型的标量/引用（且不是未解开 <c>load.compound</c> 令牌）时直接归约成 <c>expr</c>。
    /// 2) 打包 <c>Nullable&lt;T&gt;</c> 直接出现在浮点/数值一元或二元运算中时投影到其 <c>value</c> 字段而非偏移 0 的 <c>hasValue</c>。
    /// </summary>
    public static (SemanticMethod Method, int Folded) FoldScalarCompoundPartsAndPackedNullableSlices(
        SemanticMethod method,
        IInstanceFieldLookup? fields)
    {
        ArgumentNullException.ThrowIfNull(method);
        var definitions = SemanticDefinitions.Collect(method);
        var context = method.Method.DeclaringType;
        var folded = 0;

        // 收集所有被 load.compound 定义的令牌局部 ID（不能盲目把真正的 128 位 ldp 令牌归约掉）
        var compoundTokenLocals = new HashSet<int>();
        foreach (var block in method.Blocks)
        {
            foreach (var stmt in block.Statements)
            {
                if (stmt is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local target,
                        Value: SemanticExpression.RuntimeIntrinsic { Kind: SemanticIntrinsicKind.LoadCompound }
                    })
                {
                    compoundTokenLocals.Add(target.Id);
                }
            }
        }

        var rewrittenBlocks = new Dictionary<int, SemanticBlock>();

        foreach (var block in method.Blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            var changed = false;

            foreach (var stmt in block.Statements)
            {
                var before = folded;
                var next = SemanticExpressionRewrite.Statement(stmt, expr =>
                {
                    // 规则 1：load.compound_part(scalar, 0) -> scalar
                    if (expr is SemanticExpression.RuntimeIntrinsic
                        {
                            Kind: SemanticIntrinsicKind.LoadCompoundPart,
                            Arguments: [var source, var partIndex, ..]
                        }
                        && SemanticConstants.TryInt64(partIndex, out var index)
                        && index == 0
                        && IsAlreadyScalarValue(source, compoundTokenLocals, definitions, fields, context))
                    {
                        folded++;
                        return source;
                    }

                    // 规则 1b：load.compound_part(owner.field, k)（k >= 1）当源已收成值类型/类的标量字段，
                    // 按精确字节步长查找紧邻的第 k 个同宽字段（如 Color.b 的 lane 1 -> Color.a）。
                    if (fields is not null
                        && expr is SemanticExpression.RuntimeIntrinsic
                        {
                            Kind: SemanticIntrinsicKind.LoadCompoundPart,
                            Arguments: [var laneSource, var laneArg, ..]
                        }
                        && SemanticConstants.TryInt64(laneArg, out var laneDelta)
                        && laneDelta is >= 1 and <= 8
                        && TryResolveAdjacentCompoundField(laneSource, (int)laneDelta, expr.Evidence, definitions, fields, context) is { } adjacentField)
                    {
                        folded++;
                        return adjacentField;
                    }

                    // 规则 2：一元浮点/算术取负作用在打包的 Nullable<float>/Nullable<int> 上 -> -(nullable.value)
                    if (fields is not null
                        && expr is SemanticExpression.Unary { Operator: "-" or "+", Operand: var operand } unary
                        && TryProjectNullablePayloadForArithmetic(operand, unary.Type, fields, context) is { } projectedUnary)
                    {
                        folded++;
                        return unary with { Operand = projectedUnary };
                    }

                    // 规则 3：浮点二元算术作用在打包的 Nullable<float> 上 -> nullable.value op rhs
                    if (fields is not null
                        && expr is SemanticExpression.Binary
                        {
                            Operator: "+" or "-" or "*" or "/" or "<" or "<=" or ">" or ">=",
                            Left: var left,
                            Right: var right
                        } binary
                        && (binary.Type is TypeConstraint.Float || left.Type is TypeConstraint.Float || right.Type is TypeConstraint.Float))
                    {
                        var expected = binary.Type is TypeConstraint.Float
                            ? binary.Type
                            : left.Type is TypeConstraint.Float ? left.Type : right.Type;
                        var nextLeft = TryProjectNullablePayloadForArithmetic(left, expected, fields, context) ?? left;
                        var nextRight = TryProjectNullablePayloadForArithmetic(right, expected, fields, context) ?? right;
                        if (!ReferenceEquals(nextLeft, left) || !ReferenceEquals(nextRight, right))
                        {
                            folded++;
                            return binary with { Left = nextLeft, Right = nextRight };
                        }
                    }

                    return expr;
                });

                if (folded != before || !ReferenceEquals(next, stmt))
                {
                    changed = true;
                }

                statements.Add(next);
            }

            if (changed)
            {
                rewrittenBlocks[block.Id] = block with { Statements = statements.MoveToImmutable() };
            }
        }

        return folded == 0
            ? (method, 0)
            : (SemanticReachability.KeepReachable(method, rewrittenBlocks), folded);
    }

    private static bool IsAlreadyScalarValue(
        SemanticExpression source,
        HashSet<int> compoundTokenLocals,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup? fields,
        TypeKey context)
    {
        if (source is SemanticExpression.RuntimeIntrinsic { Kind: SemanticIntrinsicKind.LoadCompound })
        {
            return false;
        }

        if (source is SemanticExpression.Local local)
        {
            if (compoundTokenLocals.Contains(local.Id))
            {
                return false;
            }

            if (definitions.TryGetValue(local.Id, out var def)
                && def is SemanticExpression.RuntimeIntrinsic { Kind: SemanticIntrinsicKind.LoadCompound })
            {
                return false;
            }
        }

        return source.Type switch
        {
            TypeConstraint.Integer { Width: > 0 and <= 64 } => true,
            TypeConstraint.Float { Width: 32 or 64 } => true,
            TypeConstraint.ManagedReference => true,
            TypeConstraint.ManagedValue { Type: var valType } =>
                fields?.UnboxedInstanceSize(valType, context) is > 0 and <= 4
                || valType is { Namespace: "System", Name: "Boolean" or "Byte" or "SByte" or "Int16" or "UInt16" or "Int32" or "UInt32" or "Single" or "Char" },
            _ => false
        };
    }

    private static SemanticExpression? TryProjectNullablePayloadForArithmetic(
        SemanticExpression operand,
        TypeConstraint expectedType,
        IInstanceFieldLookup fields,
        TypeKey context)
    {
        if (operand.Type is not TypeConstraint.ManagedValue
            {
                Type: { Namespace: "System", Name: "Nullable`1", Arguments: [var payloadType] } nullableType
            })
        {
            return null;
        }

        // 只在期望类型为浮点或数值类型（绝非 bool）时将 Nullable<T> 投影到其 value 字段
        var expectsFloat = expectedType is TypeConstraint.Float;
        var expectsNumericInt = expectedType is TypeConstraint.Integer { Width: >= 8 };
        if (!expectsFloat && !expectsNumericInt)
        {
            return null;
        }

        // 查找 Nullable<T> 中偏移 > 0 且类型与预期兼容的负载字段
        if (fields.ValueTypeInstanceFields(nullableType, context) is { IsDefaultOrEmpty: false } members)
        {
            foreach (var member in members)
            {
                if (member.Offset <= 0)
                {
                    continue;
                }

                if (expectsFloat && member.Type is TypeConstraint.Float)
                {
                    return new SemanticExpression.Field(member.Key, operand, IsStatic: false, member.Type, operand.Evidence);
                }

                if (expectsNumericInt && member.Type is TypeConstraint.Integer { Width: >= 8 })
                {
                    return new SemanticExpression.Field(member.Key, operand, IsStatic: false, member.Type, operand.Evidence);
                }
            }
        }

        // 若测试桩只注册了 FindInstanceField 偏移 4 且负载为 float/int
        if (fields.FindInstanceField(nullableType, 4, context) is { } atFour
            && ((expectsFloat && atFour.Type is TypeConstraint.Float)
                || (expectsNumericInt && atFour.Type is TypeConstraint.Integer { Width: >= 8 })))
        {
            return new SemanticExpression.Field(atFour.Key, operand, IsStatic: false, atFour.Type, operand.Evidence);
        }

        _ = payloadType;
        return null;
    }

    /// <summary>
    /// 当宽寄存器/打包字段的第 0 路已被定型为具体标量字段（如 <c>target.TargetColor.b</c>），
    /// 同一包的第 <paramref name="laneDelta"/> 路 <c>load.compound_part(field, laneDelta)</c>
    /// 按精确字节步长映射至宿主类型的紧邻第 <paramref name="laneDelta"/> 个同宽字段（如 <c>target.TargetColor.a</c>）。
    /// </summary>
    private static SemanticExpression? TryResolveAdjacentCompoundField(
        SemanticExpression source,
        int laneDelta,
        Khymics.Decompiler.Evidence.EvidenceSet evidence,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup fields,
        TypeKey context)
    {
        var resolved = source;
        for (var depth = 0; depth < 4 && resolved is SemanticExpression.Local loc && definitions.TryGetValue(loc.Id, out var def); depth++)
        {
            resolved = def;
        }

        if (resolved is not SemanticExpression.Field { IsStatic: false, Receiver: { } receiver } baseField)
        {
            return null;
        }

        var ownerType = receiver.Type switch
        {
            TypeConstraint.ManagedValue { Type: var v } => (TypeKey?)v,
            TypeConstraint.ManagedReference { Type: { } r } => r,
            _ => baseField.Key.DeclaringType
        };
        if (ownerType is not { } owner || string.IsNullOrEmpty(owner.Name))
        {
            return null;
        }

        if (fields.FindAdjacentInstanceField(owner, baseField.Key.Name, laneDelta, context) is not { } adjacent)
        {
            return null;
        }

        return new SemanticExpression.Field(adjacent.Key, receiver, IsStatic: false, adjacent.Type, evidence);
    }
}
