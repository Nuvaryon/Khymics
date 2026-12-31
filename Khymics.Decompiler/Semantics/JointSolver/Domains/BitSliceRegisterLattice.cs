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
public static partial class BitSliceRegisterLattice
{
    public static (SemanticMethod Method, int Folded) Apply(
        SemanticMethod method,
        IInstanceFieldLookup? fields,
        bool includeFirstWord = true,
        bool hasNewRegisterReturns = false,
        bool includeDeadCode = true)
    {
        ArgumentNullException.ThrowIfNull(method);
        var current = method;
        var totalFolded = 0;

        SemanticMethod MaybePruneDeadLocals(SemanticMethod m) =>
            includeDeadCode ? DeadLocalElimination.Apply(m).Method : m;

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

        // 先提取带 WideAccessEvidence 的宽读高位字段快照，防止后续位运算/首字投影折损寄存器宽读
        var earlyWideUpper = ProjectWideReadUpperFields(current, fields);
        if (earlyWideUpper.Folded > 0)
        {
            current = earlyWideUpper.Method;
            totalFolded += earlyWideUpper.Folded;
        }

        // 新返回字或寄存器通道切片触发统一寄存器字与掩码字段投影
        if (hasNewRegisterReturns || !includeFirstWord)
        {
            var projected = ProjectRegisterWordAndMaskedFields(current, fields, includeFirstWord);
            if (projected.Folded > 0)
            {
                current = MaybePruneDeadLocals(projected.Method);
                totalFolded += projected.Folded;
                var (reCleaned, reCleanFolded) = FoldScalarCompoundPartsAndPackedNullableSlices(current, fields);
                if (reCleanFolded > 0)
                {
                    current = reCleaned;
                    totalFolded += reCleanFolded;
                }
            }
        }

        // 第 3 步：首寄存器字投影 + 单字段包装同构 + 寄存器字/掩码切片提取
        if (includeFirstWord)
        {
            // 先修正打包 Nullable<float>/Nullable<int> 在算术位置上的高半字投影，防止 FirstRegisterWordFolding 错投偏移 0 的 hasValue。
            var (guarded, guardFolded) = FoldScalarCompoundPartsAndPackedNullableSlices(current, fields);
            if (guardFolded > 0)
            {
                current = guarded;
                totalFolded += guardFolded;
            }

            var ptrHeadLifts = ProjectStructPointerAndHeadLifts(current, fields);
            if (ptrHeadLifts.Folded > 0)
            {
                current = ptrHeadLifts.Method;
                totalFolded += ptrHeadLifts.Folded;
            }

            var firstWords = FirstRegisterWordFolding.Apply(current, fields);
            var fwMethod = firstWords.Method;
            var fwFolded = firstWords.Folded;
            if (fwFolded == 0 && fields is not IAbiLayoutClassifier)
            {
                (fwMethod, fwFolded) = ProjectWholeValueScalarOperands(current, fields);
            }

            if (fwFolded > 0)
            {
                current = MaybePruneDeadLocals(FloatClampFolding.Apply(fwMethod, exactMinMax: true).Method);
                totalFolded += fwFolded;

                if (HasRegisterLaneOrCompoundWordLoad(current))
                {
                    var projectedAfterWords = ProjectRegisterWordAndMaskedFields(current, fields);
                    if (projectedAfterWords.Folded > 0)
                    {
                        current = MaybePruneDeadLocals(projectedAfterWords.Method);
                        totalFolded += projectedAfterWords.Folded;
                    }
                }
            }

            var wideUpper = ProjectWideReadUpperFields(current, fields);
            if (wideUpper.Folded > 0)
            {
                current = wideUpper.Method;
                totalFolded += wideUpper.Folded;
            }

            var masked = ProjectRegisterWordAndMaskedFields(current, fields);
            if (masked.Folded > 0)
            {
                current = LocalTypeUnification.Apply(PropagateUnambiguousLocalTypes(masked.Method)).Method;
                totalFolded += masked.Folded;
            }

            var iso = FrameAndByteIntervalLattice.ProjectSingleFieldWrapperConversions(current, fields);
            if (iso.Folded > 0)
            {
                var beforeValueFields = SemanticMethodWalk.AllExpressions(current)
                    .OfType<SemanticExpression.Field>()
                    .Count(f => f.Key.Name == "value__");
                var cleanedIso = beforeValueFields == 0
                    ? SemanticExpressionMap.Map(iso.Method, expr =>
                        expr is SemanticExpression.Field { IsStatic: false, Key.Name: "value__", Receiver: { } enumRecv }
                            ? enumRecv
                            : expr)
                    : iso.Method;
                if (!SemanticMethodWalk.AllExpressions(current).SequenceEqual(SemanticMethodWalk.AllExpressions(cleanedIso)))
                {
                    current = cleanedIso;
                    totalFolded += iso.Folded;
                }
            }

            if (fwFolded > 0 || wideUpper.Folded > 0 || masked.Folded > 0 || iso.Folded > 0)
            {
                var (postClean, postCleanFolded) = FoldScalarCompoundPartsAndPackedNullableSlices(current, fields);
                if (postCleanFolded > 0)
                {
                    current = postClean;
                    totalFolded += postCleanFolded;
                }
            }
        }

        return (current, totalFolded);
    }

    private static bool HasRegisterLaneOrCompoundWordLoad(SemanticMethod method) =>
        method.Blocks
            .SelectMany(block => block.Statements)
            .SelectMany(SemanticExpressionWalk.All)
            .Any(node => node is SemanticExpression.RuntimeIntrinsic { Name: RegisterLanes.Load or "load.compound_part" });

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
        var pointerSize = TargetAbiDescriptor.For(method.Abi).PointerSize;
        var folded = 0;
        SemanticValueStability? stability = null;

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

            for (var position = 0; position < block.Statements.Length; position++)
            {
                var stmt = block.Statements[position];
                var before = folded;
                var next = SemanticExpressionRewrite.Statement(stmt, expr =>
                {
                    // 访问路径可能晚于寄存器绑定才确定。只合并在此使用点能证明同源的完整值。
                    if (fields is not null
                        && RegisterValueConstructionFolding.RegisterPair(expr, pointerSize) is (var low, var high, var owner)
                        && RegisterValueConstructionFolding.IsRegisterPairType(owner, fields, context, pointerSize))
                    {
                        var copies = (stability ??= new SemanticValueStability(method))
                            .CopyableDefinitionsAt(definitions, block.Id, position);
                        if (RegisterValueConstructionFolding.WholeOfLanePair(
                            low, high, owner, fields, context, copies, pointerSize) is { } sourceValue)
                        {
                            folded++;
                            return sourceValue;
                        }
                    }

                    // 规则 1：load.compound_part(scalar, 0) -> scalar
                    if (expr is SemanticExpression.RuntimeIntrinsic
                        {
                            Kind: SemanticIntrinsicKind.LoadCompoundPart,
                            Arguments: [var source, var partIndex, ..]
                        } scalarPart
                        && SemanticConstants.TryInt64(partIndex, out var index)
                        && index == 0)
                    {
                        if (IsAlreadyScalarValue(source, scalarPart.AccessWidth, scalarPart.Type, compoundTokenLocals, definitions, fields, context, pointerSize))
                        {
                            folded++;
                            return source;
                        }

                        if (TryFoldNarrowScalarZeroExtendLaneZero(source, scalarPart.AccessWidth, scalarPart.Type, expr.Evidence, compoundTokenLocals, definitions, pointerSize) is { } widenedScalar)
                        {
                            folded++;
                            return widenedScalar;
                        }
                    }

                    // 规则 1b：load.compound_part(owner.field, k)（k >= 1）当源已收成值类型/类的标量字段，
                    // 按精确字节步长查找紧邻的第 k 个同宽字段（如 Color.b 的 lane 1 -> Color.a）。
                    if (fields is not null
                        && expr is SemanticExpression.RuntimeIntrinsic
                        {
                            Kind: SemanticIntrinsicKind.LoadCompoundPart,
                            Arguments: [var laneSource, var laneArg, ..]
                        } lanePart
                        && SemanticConstants.TryInt64(laneArg, out var laneDelta)
                        && laneDelta is >= 1 and <= 8
                        && TryResolveAdjacentCompoundField(laneSource, (int)laneDelta, lanePart.AccessWidth, lanePart.Type, expr.Evidence, definitions, fields, context, pointerSize) is { } adjacentField)
                    {
                        folded++;
                        return adjacentField;
                    }

                    // 规则 1c：load.compound_part(packedInt, k)（k >= 0）当源是非宽读令牌的更宽标量整数（如 64 位整数打包两个 32 位段），
                    // 按小端位区间 [k * laneBits, (k + 1) * laneBits) 精确代数投影。
                    if (expr is SemanticExpression.RuntimeIntrinsic
                        {
                            Kind: SemanticIntrinsicKind.LoadCompoundPart,
                            Arguments: [var packedSource, var packedLaneArg, ..]
                        } packedPart
                        && SemanticConstants.TryInt64(packedLaneArg, out var packedLane)
                        && packedLane is >= 0 and < 8
                        && TryExtractPackedScalarIntegerLane(packedSource, (int)packedLane, packedPart.AccessWidth, packedPart.Type, expr.Evidence, compoundTokenLocals, definitions, pointerSize) is { } extractedLane)
                    {
                        folded++;
                        return extractedLane;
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
        int accessWidth,
        TypeConstraint resultType,
        HashSet<int> compoundTokenLocals,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup? fields,
        TypeKey context,
        int pointerSize)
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

        bool ResultMatchesWidth(int sourceBytes)
        {
            if (accessWidth > 0 && accessWidth != sourceBytes)
            {
                return false;
            }

            if (resultType is TypeConstraint.Unknown)
            {
                return true;
            }

            var resultBytes = FieldByteWidth(resultType, fields, context, pointerSize);
            return resultBytes is > 0 && resultBytes.Value == sourceBytes;
        }

        bool IsCompatibleScalarResultType(
            TypeConstraint sourceScalarType,
            bool isSingleFieldWrapper = false,
            TypeKey? wrapperStructType = null)
        {
            if (resultType is TypeConstraint.Unknown)
            {
                return true;
            }

            if (resultType is TypeConstraint.Enum { Underlying.Width: <= 0 })
            {
                return false;
            }

            if (isSingleFieldWrapper
                && wrapperStructType is { } wrapVt
                && resultType is TypeConstraint.ManagedValue { Type: var resVt }
                && TypeKey.SameDefinition(resVt, wrapVt))
            {
                return true;
            }

            var normSrc = NormalizePrimitiveType(sourceScalarType, pointerSize);
            var normRes = NormalizePrimitiveType(resultType, pointerSize);

            if (normSrc is TypeConstraint.Float { Width: var srcFw })
            {
                return normRes is TypeConstraint.Float { Width: var resFw } && resFw == srcFw;
            }

            if (normRes is TypeConstraint.Float)
            {
                return false;
            }

            if (normSrc is TypeConstraint.Integer { Width: 1 } || normRes is TypeConstraint.Integer { Width: 1 })
            {
                return normSrc is TypeConstraint.Integer { Width: 1 }
                    && normRes is TypeConstraint.Integer { Width: 1 };
            }

            if (normSrc is TypeConstraint.ManagedReference or TypeConstraint.NativePointer)
            {
                return normRes is TypeConstraint.ManagedReference or TypeConstraint.NativePointer
                    || (normRes is TypeConstraint.Integer { Width: var ptrBits } && ptrBits == pointerSize * 8);
            }

            if (normSrc is TypeConstraint.Integer or TypeConstraint.Enum)
            {
                if (normRes is TypeConstraint.NativePointer)
                {
                    return FieldByteWidth(normSrc, fields, context, pointerSize) == pointerSize;
                }

                return normRes is TypeConstraint.Integer or TypeConstraint.Enum;
            }

            return false;
        }

        switch (source.Type)
        {
            case TypeConstraint.Integer { Width: > 0 and <= 64 and var intWidth }:
                if (accessWidth <= 0
                    && resultType is TypeConstraint.Integer { Width: > 0 and var resBits }
                    && resBits < intWidth)
                {
                    return false;
                }

                return ResultMatchesWidth(Math.Max(1, (intWidth + 7) / 8))
                    && IsCompatibleScalarResultType(source.Type);
            case TypeConstraint.Float { Width: (32 or 64) and var floatWidth }:
                return ResultMatchesWidth(floatWidth / 8)
                    && IsCompatibleScalarResultType(source.Type);
            case TypeConstraint.ManagedReference or TypeConstraint.NativePointer:
                return ResultMatchesWidth(pointerSize)
                    && IsCompatibleScalarResultType(source.Type);
            case TypeConstraint.Enum { Underlying.Width: > 0 and var enumBits }:
                return ResultMatchesWidth(Math.Max(1, (enumBits + 7) / 8))
                    && IsCompatibleScalarResultType(source.Type);
            case TypeConstraint.Enum:
                return false;
            case TypeConstraint.ManagedValue { Type: var valType }:
            {
                if (valType is { Namespace: "System", Name: "Boolean" or "Byte" or "SByte" })
                {
                    return ResultMatchesWidth(1) && IsCompatibleScalarResultType(source.Type);
                }

                if (valType is { Namespace: "System", Name: "Int16" or "UInt16" or "Char" })
                {
                    return ResultMatchesWidth(2) && IsCompatibleScalarResultType(source.Type);
                }

                if (valType is { Namespace: "System", Name: "Int32" or "UInt32" or "Single" })
                {
                    return ResultMatchesWidth(4) && IsCompatibleScalarResultType(source.Type);
                }

                if (valType is { Namespace: "System", Name: "Int64" or "UInt64" or "Double" })
                {
                    return ResultMatchesWidth(8) && IsCompatibleScalarResultType(source.Type);
                }

                if (valType is { Namespace: "System", Name: "IntPtr" or "UIntPtr" })
                {
                    return ResultMatchesWidth(pointerSize) && IsCompatibleScalarResultType(source.Type);
                }

                if (fields?.UnboxedInstanceSize(valType, context) is > 0 and var size
                    && size <= 8
                    && fields.ValueTypeInstanceFields(valType, context) is [{ } singleField]
                    && singleField.Offset == 0
                    && IsScalarWrapperFieldType(singleField.Type)
                    && FieldByteWidth(singleField.Type, fields, context, pointerSize) == size)
                {
                    return ResultMatchesWidth(size)
                        && IsCompatibleScalarResultType(
                            singleField.Type,
                            isSingleFieldWrapper: true,
                            wrapperStructType: valType);
                }

                return false;
            }
            default:
                return false;
        }
    }

    private static bool IsScalarWrapperFieldType(TypeConstraint fieldType) => fieldType switch
    {
        TypeConstraint.Integer or TypeConstraint.Float or TypeConstraint.Enum or TypeConstraint.ManagedReference or TypeConstraint.NativePointer => true,
        TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Boolean" or "Byte" or "SByte" or "Int16" or "UInt16" or "Char" or "Int32" or "UInt32" or "Single" or "Int64" or "UInt64" or "Double" or "IntPtr" or "UIntPtr" } } => true,
        _ => false
    };

    private static bool IsHasValueFieldName(string name) =>
        string.Equals(name, "hasValue", StringComparison.OrdinalIgnoreCase)
        || string.Equals(name, "has_value", StringComparison.OrdinalIgnoreCase);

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

        // 同时兼容 Unity 2020 (value@0, has_value@T) 与 Unity 2021+ (hasValue@0, value@>0)：
        // 按字段名（排除 hasValue/has_value）与载荷类型匹配，绝不硬编码 Offset > 0。
        if (fields.ValueTypeInstanceFields(nullableType, context) is { IsDefaultOrEmpty: false } members)
        {
            foreach (var member in members)
            {
                if (IsHasValueFieldName(member.Key.Name))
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

        // 若测试桩只注册了 FindInstanceField：先探偏移 0（Unity 2020），再探偏移 4/8（Unity 2021+ 4B/8B 对齐载荷）
        foreach (var probeOffset in (ReadOnlySpan<long>)[0L, 4L, 8L])
        {
            if (fields.FindInstanceField(nullableType, probeOffset, context) is { } candidate
                && !IsHasValueFieldName(candidate.Key.Name)
                && ((expectsFloat && candidate.Type is TypeConstraint.Float)
                    || (expectsNumericInt && candidate.Type is TypeConstraint.Integer { Width: >= 8 })))
            {
                return new SemanticExpression.Field(candidate.Key, operand, IsStatic: false, candidate.Type, operand.Evidence);
            }
        }

        _ = payloadType;
        return null;
    }

    /// <summary>
    /// 当宽寄存器/打包字段的第 0 路已被定型为具体标量字段（如 <c>target.TargetColor.b</c>），
    /// 同一包的第 <paramref name="laneDelta"/> 路 <c>load.compound_part(field, laneDelta)</c>
    /// 按精确字节步长（<c>baseOffset + laneDelta * accessWidth</c>）映射至宿主类型上的精确字节区间字段。
    /// </summary>
    private static SemanticExpression? TryResolveAdjacentCompoundField(
        SemanticExpression source,
        int laneDelta,
        int accessWidth,
        TypeConstraint resultType,
        Khymics.Decompiler.Evidence.EvidenceSet evidence,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup fields,
        TypeKey context,
        int pointerSize)
    {
        var resolved = source;
        for (var depth = 0; depth < 4 && resolved is SemanticExpression.Local loc && definitions.TryGetValue(loc.Id, out var def); depth++)
        {
            resolved = def;
        }

        if (resolved is SemanticExpression.Field { IsStatic: true } staticBase)
        {
            if (fields is not IStaticFieldLookup staticLookup)
            {
                return null;
            }

            var sStepWidth = accessWidth > 0
                ? accessWidth
                : (FieldByteWidth(staticBase.Type, fields, context, pointerSize) ?? 0);
            if (sStepWidth <= 0)
            {
                return null;
            }

            if (resultType is not TypeConstraint.Unknown
                && (FieldByteWidth(resultType, fields, context, pointerSize) is not (> 0 and var sResWidth)
                    || sResWidth != sStepWidth))
            {
                return null;
            }

            if (laneDelta == 0)
            {
                return TryAdaptAdjacentField(staticBase, resultType, pointerSize, evidence);
            }

            if (staticLookup.FindAdjacentStaticField(staticBase.Key.DeclaringType, staticBase.Key.Name, laneDelta, context) is { } adjStatic
                && FieldByteWidth(adjStatic.Type, fields, context, pointerSize) == sStepWidth)
            {
                var staticFieldExpr = new SemanticExpression.Field(adjStatic.Key, null, IsStatic: true, adjStatic.Type, evidence);
                return TryAdaptAdjacentField(staticFieldExpr, resultType, pointerSize, evidence);
            }

            return null;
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

        int stepWidth;
        if (accessWidth > 0)
        {
            stepWidth = accessWidth;
        }
        else if (FieldByteWidth(baseField.Type, fields, context, pointerSize) is > 0 and var baseWidth)
        {
            stepWidth = baseWidth;
        }
        else
        {
            return null;
        }

        if (resultType is not TypeConstraint.Unknown
            && (FieldByteWidth(resultType, fields, context, pointerSize) is not (> 0 and var resWidth)
                || resWidth != stepWidth))
        {
            return null;
        }

        var baseOffset = fields.InstanceFieldOffset(owner, baseField.Key, context)
            ?? fields.InstanceFieldOffset(baseField.Key);
        if (baseOffset is null && fields.ValueTypeInstanceFields(owner, context) is { IsDefaultOrEmpty: false } valueMembers)
        {
            foreach (var member in valueMembers)
            {
                if (member.Key.Name == baseField.Key.Name)
                {
                    baseOffset = member.Offset;
                    break;
                }
            }
        }

        if (baseOffset is { } knownBaseOffset)
        {
            var targetOffset = knownBaseOffset + (long)laneDelta * stepWidth;
            if (fields.ValueTypeInstanceFields(owner, context) is { IsDefaultOrEmpty: false } members)
            {
                foreach (var member in members)
                {
                    if (member.Offset != targetOffset)
                    {
                        continue;
                    }

                    var memberWidth = FieldByteWidth(member.Type, fields, context, pointerSize);
                    if (memberWidth is > 0
                        && memberWidth.Value == stepWidth
                        && TryAdaptAdjacentField(new SemanticExpression.Field(member.Key, receiver, IsStatic: false, member.Type, evidence), resultType, pointerSize, evidence) is { } adaptedMember)
                    {
                        return adaptedMember;
                    }
                }
            }

            if (fields.FindInstanceField(owner, targetOffset, context) is { } byOffset)
            {
                var foundWidth = FieldByteWidth(byOffset.Type, fields, context, pointerSize);
                if (foundWidth is > 0
                    && foundWidth.Value == stepWidth
                    && TryAdaptAdjacentField(new SemanticExpression.Field(byOffset.Key, receiver, IsStatic: false, byOffset.Type, evidence), resultType, pointerSize, evidence) is { } adaptedByOffset)
                {
                    return adaptedByOffset;
                }
            }

            return null;
        }

        if (fields.FindAdjacentInstanceField(owner, baseField.Key.Name, laneDelta, context) is not { } adjacent)
        {
            return null;
        }

        var adjacentWidth = FieldByteWidth(adjacent.Type, fields, context, pointerSize);
        if (adjacentWidth is not (> 0 and var adjBytes)
            || adjBytes != stepWidth)
        {
            return null;
        }

        return TryAdaptAdjacentField(new SemanticExpression.Field(adjacent.Key, receiver, IsStatic: false, adjacent.Type, evidence), resultType, pointerSize, evidence);
    }

    private static SemanticExpression? TryAdaptAdjacentField(
        SemanticExpression fieldExpr,
        TypeConstraint resultType,
        int pointerSize,
        Khymics.Decompiler.Evidence.EvidenceSet evidence)
    {
        if (resultType is TypeConstraint.Unknown)
        {
            return fieldExpr;
        }

        if (resultType is TypeConstraint.Enum { Underlying.Width: <= 0 })
        {
            return null;
        }

        var normMember = NormalizePrimitiveType(fieldExpr.Type, pointerSize);
        var normResult = NormalizePrimitiveType(resultType, pointerSize);

        if (normMember is TypeConstraint.Integer { Width: 1 }
            || normResult is TypeConstraint.Integer { Width: 1 })
        {
            return normMember is TypeConstraint.Integer { Width: 1 }
                && normResult is TypeConstraint.Integer { Width: 1 }
                ? fieldExpr
                : null;
        }

        if (normMember is TypeConstraint.ManagedReference or TypeConstraint.NativePointer
            && normResult is TypeConstraint.Integer { Width: var ptrBits })
        {
            return ptrBits == pointerSize * 8
                ? new SemanticExpression.Unary("to_pointer", fieldExpr, resultType, evidence)
                : null;
        }

        if (AccessPathTyping.Fits(normMember, normResult))
        {
            return fieldExpr;
        }

        // 同宽整数与枚举互转（例如 DTO `int` <-> 实体 `Enum`，Clang 用 64 位 `ldr d0`/`str d0` 成对搬运）
        var memberBits = normMember switch
        {
            TypeConstraint.Integer { Width: > 0 and var ib } => ib,
            TypeConstraint.Enum { Underlying.Width: > 0 and var eb } => eb,
            _ => 0
        };
        var resultBits = normResult switch
        {
            TypeConstraint.Integer { Width: > 0 and var rib } => rib,
            TypeConstraint.Enum { Underlying.Width: > 0 and var reb } => reb,
            _ => 0
        };
        if (memberBits > 0 && memberBits == resultBits)
        {
            return new SemanticExpression.Unary("cast", fieldExpr, resultType, evidence);
        }

        // SIMD 向量寄存器通道（`CompoundLane` 默认标 `Float(32|64)`）承载同宽整数或枚举字段
        if (normResult is TypeConstraint.Float { Width: (32 or 64) and var fResBits } && memberBits == fResBits)
        {
            var intExpr = normMember is TypeConstraint.Enum { Underlying: var underInt }
                ? new SemanticExpression.Unary("cast", fieldExpr, underInt, evidence)
                : fieldExpr;
            return new SemanticExpression.Unary("bit_cast", intExpr, resultType, evidence);
        }

        if (normMember is TypeConstraint.Float { Width: (32 or 64) and var fMemBits } && resultBits == fMemBits)
        {
            var rawIntType = normResult is TypeConstraint.Enum { Underlying: var resUnder }
                ? resUnder
                : resultType;
            SemanticExpression bitCasted = new SemanticExpression.Unary("bit_cast", fieldExpr, rawIntType, evidence);
            return normResult is TypeConstraint.Enum
                ? new SemanticExpression.Unary("cast", bitCasted, resultType, evidence)
                : bitCasted;
        }

        return null;
    }

    private static TypeConstraint NormalizePrimitiveType(TypeConstraint type, int pointerSize) => type switch
    {
        TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Boolean" } } => new TypeConstraint.Integer(1, Signedness.Unsigned, type.Evidence),
        TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Byte" } } => new TypeConstraint.Integer(8, Signedness.Unsigned, type.Evidence),
        TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "SByte" } } => new TypeConstraint.Integer(8, Signedness.Signed, type.Evidence),
        TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Int16" } } => new TypeConstraint.Integer(16, Signedness.Signed, type.Evidence),
        TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "UInt16" or "Char" } } => new TypeConstraint.Integer(16, Signedness.Unsigned, type.Evidence),
        TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Int32" } } => new TypeConstraint.Integer(32, Signedness.Signed, type.Evidence),
        TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "UInt32" } } => new TypeConstraint.Integer(32, Signedness.Unsigned, type.Evidence),
        TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Single" } } => new TypeConstraint.Float(32, type.Evidence),
        TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Int64" } } => new TypeConstraint.Integer(64, Signedness.Signed, type.Evidence),
        TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "UInt64" } } => new TypeConstraint.Integer(64, Signedness.Unsigned, type.Evidence),
        TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Double" } } => new TypeConstraint.Float(64, type.Evidence),
        TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "IntPtr" or "UIntPtr" } } => new TypeConstraint.Integer(pointerSize * 8, Signedness.Signed, type.Evidence),
        _ => type
    };

    private static int? FieldByteWidth(
        TypeConstraint type,
        IInstanceFieldLookup? fields,
        TypeKey context,
        int pointerSize) => type switch
    {
        TypeConstraint.Integer { Width: > 0 and var bits } => Math.Max(1, (bits + 7) / 8),
        TypeConstraint.Float { Width: > 0 and var bits } => Math.Max(1, (bits + 7) / 8),
        TypeConstraint.Enum { Underlying.Width: > 0 and var bits } => Math.Max(1, (bits + 7) / 8),
        TypeConstraint.Enum => null,
        TypeConstraint.ManagedReference or TypeConstraint.NativePointer or TypeConstraint.ManagedByRef or TypeConstraint.FunctionPointer => pointerSize == 4 ? 4 : 8,
        TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Boolean" or "Byte" or "SByte" } } => 1,
        TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Int16" or "UInt16" or "Char" } } => 2,
        TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Int32" or "UInt32" or "Single" } } => 4,
        TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Int64" or "UInt64" or "Double" } } => 8,
        TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "IntPtr" or "UIntPtr" } } => pointerSize == 4 ? 4 : 8,
        TypeConstraint.ManagedValue { Type: var valueType } => fields?.UnboxedInstanceSize(valueType, context),
        _ => null
    };

    private static bool IsCompoundOrWideAccessSource(
        SemanticExpression source,
        HashSet<int> compoundTokenLocals,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (source is SemanticExpression.RuntimeIntrinsic { Kind: SemanticIntrinsicKind.LoadCompound }
            || WideAccessEvidence.Read(source.Evidence) is not null)
        {
            return true;
        }

        if (source is SemanticExpression.Local local)
        {
            if (compoundTokenLocals.Contains(local.Id))
            {
                return true;
            }

            if (definitions.TryGetValue(local.Id, out var def)
                && (def is SemanticExpression.RuntimeIntrinsic { Kind: SemanticIntrinsicKind.LoadCompound }
                    || WideAccessEvidence.Read(def.Evidence) is not null))
            {
                return true;
            }
        }

        return false;
    }

    private static SemanticExpression? TryFoldNarrowScalarZeroExtendLaneZero(
        SemanticExpression source,
        int accessWidth,
        TypeConstraint resultType,
        Khymics.Decompiler.Evidence.EvidenceSet evidence,
        HashSet<int> compoundTokenLocals,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        int pointerSize)
    {
        if (IsCompoundOrWideAccessSource(source, compoundTokenLocals, definitions))
        {
            return null;
        }

        var normSrc = NormalizePrimitiveType(source.Type, pointerSize);
        var normRes = NormalizePrimitiveType(resultType, pointerSize);
        if (normSrc is not TypeConstraint.Integer { Width: (1 or 8 or 16 or 32) and var srcBits, Signedness: var srcSign }
            || (srcBits != 1 && srcSign != Signedness.Unsigned)
            || normRes is not TypeConstraint.Integer { Width: (8 or 16 or 32 or 64) and var resBits }
            || resBits <= srcBits)
        {
            return null;
        }

        var srcBytes = Math.Max(1, (srcBits + 7) / 8);
        if (accessWidth > 0 && accessWidth != srcBytes && accessWidth != resBits / 8)
        {
            return null;
        }

        return new SemanticExpression.Unary("zero_extend", source, resultType, evidence);
    }

    private static SemanticExpression? TryExtractPackedScalarIntegerLane(
        SemanticExpression source,
        int laneIndex,
        int accessWidth,
        TypeConstraint resultType,
        Khymics.Decompiler.Evidence.EvidenceSet evidence,
        HashSet<int> compoundTokenLocals,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        int pointerSize)
    {
        if (IsCompoundOrWideAccessSource(source, compoundTokenLocals, definitions))
        {
            return null;
        }

        var normSrc = NormalizePrimitiveType(source.Type, pointerSize);
        var normRes = NormalizePrimitiveType(resultType, pointerSize);
        if (normSrc is TypeConstraint.Integer { Width: (16 or 32 or 64) and var packedBoolBits }
            && normRes is TypeConstraint.Integer { Width: 1 }
            && accessWidth == 1
            && laneIndex >= 0
            && (long)(laneIndex + 1) * 8 <= packedBoolBits
            && SemanticConstants.TryInt64(source, out var rawBoolConst))
        {
            var byteVal = (unchecked((ulong)rawBoolConst) >> (laneIndex * 8)) & 0xFFUL;
            return new SemanticExpression.Constant(byteVal != 0 ? 1L : 0L, resultType, evidence);
        }

        if (normSrc is not TypeConstraint.Integer { Width: (16 or 32 or 64) and var packedBits, Signedness: var packedSign }
            || normRes is not TypeConstraint.Integer { Width: (8 or 16 or 32) and var laneBits }
            || laneBits >= packedBits
            || laneIndex < 0
            || (long)(laneIndex + 1) * laneBits > packedBits)
        {
            return null;
        }

        var laneBytes = laneBits / 8;
        if (accessWidth > 0 && accessWidth != laneBytes)
        {
            return null;
        }

        var shiftBits = laneIndex * laneBits;
        if (shiftBits == 0)
        {
            return new SemanticExpression.Unary("truncate", source, resultType, evidence);
        }

        var unsignedPackedType = new TypeConstraint.Integer(packedBits, Signedness.Unsigned, evidence);
        var unsignedSource = packedSign == Signedness.Unsigned
            ? source
            : new SemanticExpression.Unary("uint_convert", source, unsignedPackedType, evidence);
        var shiftConst = new SemanticExpression.Constant(shiftBits, new TypeConstraint.Integer(32, Signedness.Signed, evidence), evidence);
        var shifted = new SemanticExpression.Binary(">>", unsignedSource, shiftConst, unsignedPackedType, evidence);
        return new SemanticExpression.Unary("truncate", shifted, resultType, evidence);
    }

    /// <summary>
    /// 统一寄存器字（<c>load.register_lane</c> / 8B <c>load.compound_part</c> / 打包小结构体整值）、位移/掩码切片与模 <c>2^{8w}</c> 算术同态字段投影：
    /// 彻底取代旧 <c>RegisterWordFieldFolding</c>，将两寄存器结构体形参/返回值的第 0、1 寄存器字按精确字节区间 <c>[8k + b, 8k + b + w)</c> 投影为元数据字段。
    /// </summary>
    public static (SemanticMethod Method, int Folded) ProjectRegisterWordAndMaskedFields(
        SemanticMethod method,
        IInstanceFieldLookup fields,
        bool includeFirstWord = true)
    {
        ArgumentNullException.ThrowIfNull(method);
        ArgumentNullException.ThrowIfNull(fields);

        var pointerSize = method.Abi.PointerSize == 4 ? 4 : SemanticLayoutHelper.ResolvePointerSize(method, fields);
        var context = method.Method.DeclaringType;
        var current = method;
        var totalFolded = 0;

        // 0a. 可达路径全标量定义一致性数据流：消除无效的结构体首字段投影（FirstRegisterWordFoldingTests）
        var mustScalarFixed = ResolveMustScalarFirstFieldProjections(current, fields, context, pointerSize);
        if (mustScalarFixed.Folded > 0)
        {
            current = mustScalarFixed.Method;
            totalFolded += mustScalarFixed.Folded;
        }

        // 0. 修正单定义标量字段局部上残留的陈旧宿主值类型标签，防止首字段重复投影（如 `state.state`）
        var singleDefs = SemanticDefinitions.Collect(current);
        var scalarLocals = new Dictionary<int, TypeConstraint>();
        foreach (var (id, rhs) in singleDefs)
        {
            if (rhs is SemanticExpression.Field { Type: TypeConstraint.Integer or TypeConstraint.Float } sf
                && UnifiedMemoryFacts.Width(sf.Type, pointerSize) is > 0)
            {
                scalarLocals[id] = sf.Type;
            }
        }

        if (scalarLocals.Count > 0)
        {
            foreach (var stmt in current.Blocks.SelectMany(b => b.Statements))
            {
                foreach (var node in SemanticExpressionWalk.All(stmt))
                {
                    if (node is SemanticExpression.Call { ParameterTypes.IsDefaultOrEmpty: false } cNode)
                    {
                        for (var a = 0; a < Math.Min(cNode.Arguments.Length, cNode.ParameterTypes.Length); a++)
                        {
                            if (cNode.Arguments[a] is SemanticExpression.Local argLoc
                                && scalarLocals.TryGetValue(argLoc.Id, out var scT)
                                && cNode.ParameterTypes[a] is TypeConstraint.ManagedValue { Type: var pVt }
                                && fields.UnboxedInstanceSize(pVt, context) is > 0 and var pSz
                                && pSz > UnifiedMemoryFacts.Width(scT, pointerSize))
                            {
                                scalarLocals.Remove(argLoc.Id);
                            }
                        }
                    }
                }
            }
        }

        if (scalarLocals.Count > 0)
        {
            var staleFixed = 0;
            var staleBlocks = current.Blocks.Select(block => block with
            {
                Statements = [.. block.Statements.Select(stmt => SemanticExpressionRewrite.Statement(stmt, expr =>
                {
                    if (expr is SemanticExpression.Local { Type: TypeConstraint.ManagedValue { Type: var held } } loc
                        && scalarLocals.TryGetValue(loc.Id, out var scType)
                        && !BitSliceAlgebra.IsPrimitiveSystemValueType(held)
                        && fields.UnboxedInstanceSize(held, context) is > 0 and var heldSize
                        && heldSize > UnifiedMemoryFacts.Width(scType, pointerSize))
                    {
                        staleFixed++;
                        return loc with { Type = scType };
                    }

                    return expr;
                }))]
            }).ToList();

            if (staleFixed > 0)
            {
                current = SemanticReachability.WithBlocks(current, staleBlocks);
                totalFolded += staleFixed;
                singleDefs = SemanticDefinitions.Collect(current);
            }
        }

        var resolver = new AccessPathResolver(fields, context);
        var stability = new SemanticValueStability(current);
        var rewritten = new Dictionary<int, SemanticBlock>();

        // 统计只通过低字节 `& 0xFF` 读取的整颗小值类型拷贝局部（如 `x = useSafeMode; if ((x & 255) == 0)` -> `x = useSafeMode.hasValue`）
        var mask255Uses = new Dictionary<int, int>();
        var totalLocalReads = new Dictionary<int, int>();
        var localAssignCounts = new Dictionary<int, int>();
        var localsWithHighLaneReads = new HashSet<int>();
        foreach (var scanBlk in current.Blocks)
        {
            foreach (var scanSt in scanBlk.Statements)
            {
                if (scanSt is SemanticStatement.Assign { Target: SemanticExpression.Local aLoc })
                {
                    localAssignCounts[aLoc.Id] = localAssignCounts.GetValueOrDefault(aLoc.Id) + 1;
                }

                void ScanLocalReads(SemanticExpression e)
                {
                    if (e is SemanticExpression.RuntimeIntrinsic
                        {
                            Name: "load.compound_part" or RegisterLanes.Load,
                            Arguments: [SemanticExpression.Local hiLoc, var hiLaneArg, ..]
                        }
                        && (!SemanticConstants.TryInt64(hiLaneArg, out var hiLane) || hiLane != 0))
                    {
                        localsWithHighLaneReads.Add(hiLoc.Id);
                    }
                    else if (e is SemanticExpression.RuntimeIntrinsic
                        {
                            Name: "insert.compound_part" or RegisterLanes.Insert,
                            Arguments: [SemanticExpression.Local insHostLoc, ..]
                        })
                    {
                        localsWithHighLaneReads.Add(insHostLoc.Id);
                    }

                    if (e is SemanticExpression.Binary { Operator: "&", Left: var ml, Right: var mr })
                    {
                        if (ml is SemanticExpression.Local lLoc && SemanticConstants.TryInt64(mr, out var mc1) && mc1 == 255)
                        {
                            mask255Uses[lLoc.Id] = mask255Uses.GetValueOrDefault(lLoc.Id) + 1;
                        }
                        else if (mr is SemanticExpression.Local rLoc && SemanticConstants.TryInt64(ml, out var mc2) && mc2 == 255)
                        {
                            mask255Uses[rLoc.Id] = mask255Uses.GetValueOrDefault(rLoc.Id) + 1;
                        }
                    }

                    if (e is SemanticExpression.Local rl)
                    {
                        totalLocalReads[rl.Id] = totalLocalReads.GetValueOrDefault(rl.Id) + 1;
                        return;
                    }

                    foreach (var ch in SemanticExpressionWalk.Children(e))
                    {
                        ScanLocalReads(ch);
                    }
                }

                if (scanSt is SemanticStatement.Assign { Value: var scanRhs })
                {
                    ScanLocalReads(scanRhs);
                }
                else
                {
                    foreach (var root in SemanticExpressionWalk.Roots(scanSt))
                    {
                        ScanLocalReads(root);
                    }
                }
            }
        }
        var passFolded = 0;

        foreach (var block in current.Blocks)
        {
            var outStmts = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            var changed = false;

            for (var idx = 0; idx < block.Statements.Length; idx++)
            {
                var stmt = block.Statements[idx];
                var defsAt = stability.DefinitionsAt(singleDefs, block.Id, idx);
                var before = passFolded;

                // A. 赋值语句目标类型引导的寄存器字投影（标量目标或通用寄存器字引用目标；若目标局部仍有高通道读取则严禁过早坍缩！）
                if (includeFirstWord
                    && stmt is SemanticStatement.Assign { Target: var target, Value: var rhs } assignStmt
                    && !(target is SemanticExpression.Local highReadTarget && localsWithHighLaneReads.Contains(highReadTarget.Id))
                    && UnifiedMemoryFacts.FieldByteWidth(target.Type, fields, context, pointerSize) is (1 or 2 or 4 or 8) and var targetBytes
                    && (target.Type is TypeConstraint.Integer or TypeConstraint.Float or TypeConstraint.Enum
                        || (target.Type is TypeConstraint.ManagedReference or TypeConstraint.NativePointer
                            && (target is SemanticExpression.Field or SemanticExpression.ArrayElement
                                || (target is SemanticExpression.Local tLoc && Analysis.Origins.OriginScope.IsGeneralRegisterWord(tLoc) == true))))
                    && TryProjectStructByteSlice(rhs, targetBytes, target.Type, defsAt, fields, resolver, context, pointerSize, assignStmt.Evidence, out var projectedRhs))
                {
                    stmt = assignStmt with { Value = projectedRhs };
                    passFolded++;
                }

                if (stmt is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local { Type: TypeConstraint.Integer } byteOnlyLoc,
                        Value: { Type: TypeConstraint.ManagedValue { Type: var byteOnlyVt } } byteOnlyRhs
                    } byteOnlyAssign
                    && localAssignCounts.GetValueOrDefault(byteOnlyLoc.Id) == 1
                    && totalLocalReads.GetValueOrDefault(byteOnlyLoc.Id) is > 0 and var totR
                    && mask255Uses.GetValueOrDefault(byteOnlyLoc.Id) == totR
                    && fields.FindInstanceField(byteOnlyVt, 0, context) is { Type: var f0Type } f0Binding
                    && UnifiedMemoryFacts.Width(f0Type, pointerSize) == 1)
                {
                    stmt = byteOnlyAssign with { Value = new SemanticExpression.Field(f0Binding.Key, byteOnlyRhs, false, f0Type, byteOnlyAssign.Evidence) };
                    passFolded++;
                }

                var isConditionalBranchStmt = stmt is SemanticStatement.ConditionalBranch;

                // B. 表达式树递归投影（掩码、右移、sbfx/ubfx、模 2^{8w} 截断同态、联合全值成员切字节、调用/构造标量实参）
                var nextStmt = SemanticExpressionRewrite.Statement(stmt, expr =>
                {
                    switch (expr)
                    {
                        // 1) 掩码盖满整颗小值类型：`DeserializeColor() & 0xFFFFFFFF` -> `DeserializeColor()`
                        case SemanticExpression.Binary { Operator: "&" } maskBin:
                        {
                            var (valSide, constSide) = maskBin.Right is SemanticExpression.Constant
                                ? (maskBin.Left, maskBin.Right)
                                : (maskBin.Right, maskBin.Left);
                            if (SemanticConstants.TryInt64(constSide, out var rawMask))
                            {
                                var uMask = unchecked((ulong)rawMask);
                                var derefVal = valSide is SemanticExpression.Local vl && defsAt.TryGetValue(vl.Id, out var vd) ? vd : valSide;
                                if (derefVal.Type is TypeConstraint.ManagedValue { Type: var mvKey }
                                    && !BitSliceAlgebra.IsPrimitiveSystemValueType(mvKey)
                                    && fields.UnboxedInstanceSize(mvKey, context) is > 0 and <= 8 and var mvSize)
                                {
                                    var fullMask = mvSize == 8 ? ulong.MaxValue : (1UL << (mvSize * 8)) - 1UL;
                                    TypeKey? expectedStructKey = null;
                                    if (stmt is SemanticStatement.Assign assignStmt && ReferenceEquals(expr, assignStmt.Value))
                                    {
                                        expectedStructKey = assignStmt.Target.Type switch
                                        {
                                            TypeConstraint.ManagedValue { Type: var tk } => tk,
                                            TypeConstraint.Enum { Type: var ek } => ek,
                                            _ => null
                                        };
                                    }
                                    else if (stmt is SemanticStatement.Return { Value: var retExpr } && ReferenceEquals(expr, retExpr))
                                    {
                                        expectedStructKey = method.ReturnType switch
                                        {
                                            TypeConstraint.ManagedValue { Type: var tk } => tk,
                                            TypeConstraint.Enum { Type: var ek } => ek,
                                            _ => null
                                        };
                                    }

                                    if (expectedStructKey is { } reqKey
                                        && TypeKey.SameDefinition(reqKey, mvKey)
                                        && (uMask & fullMask) == fullMask)
                                    {
                                        passFolded++;
                                        return valSide.Type is TypeConstraint.ManagedValue ? valSide : derefVal;
                                    }
                                }

                                // 低位全 1 字节掩码：1B (0xFF), 2B (0xFFFF), 4B (0xFFFFFFFF)，以及布尔字段上的 `& 1`
                                if (uMask == 1UL)
                                {
                                    var boolExpected = new TypeConstraint.Integer(1, Signedness.Unsigned, maskBin.Evidence);
                                    if (TryProjectStructByteSlice(valSide, 1, boolExpected, defsAt, fields, resolver, context, pointerSize, maskBin.Evidence, out var boolField)
                                        && (boolField.Type is TypeConstraint.Integer { Width: 1 }
                                            || boolField.Type is TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Boolean" } }))
                                    {
                                        passFolded++;
                                        return boolField;
                                    }
                                }

                                var maskBytes = uMask switch
                                {
                                    0xFFUL => 1,
                                    0xFFFFUL => 2,
                                    0xFFFFFFFFUL => 4,
                                    _ => 0
                                };
                                static bool IsNullableKey(TypeKey tk) =>
                                    BoxingFacts.IsNullable(tk) || tk is { Namespace: "System", Name: "Nullable`1" };

                                if (maskBytes > 0
                                    && !(maskBytes == 1
                                        && maskBin.Type is TypeConstraint.Integer
                                        && (isConditionalBranchStmt || stmt is not SemanticStatement.Assign)
                                        && ((valSide.Type is TypeConstraint.ManagedValue { Type: var nbKey } && IsNullableKey(nbKey))
                                            || (valSide is SemanticExpression.Local nbLoc && defsAt.TryGetValue(nbLoc.Id, out var nbDef) && nbDef.Type is TypeConstraint.ManagedValue { Type: var nbDefKey } && IsNullableKey(nbDefKey)))))
                                {
                                    var expectedType = new TypeConstraint.Integer(maskBytes * 8, Signedness.Unsigned, maskBin.Evidence);
                                    if (TryProjectStructByteSlice(valSide, maskBytes, expectedType, defsAt, fields, resolver, context, pointerSize, maskBin.Evidence, out var maskedField))
                                    {
                                        if (maskedField.Type is TypeConstraint.Integer { Signedness: Signedness.Signed })
                                        {
                                            if (SemanticDefinitions.StructurallyEqual(valSide, maskedField))
                                            {
                                                break;
                                            }

                                            passFolded++;
                                            return ReferenceEquals(maskBin.Right, constSide)
                                                ? maskBin with { Left = maskedField }
                                                : maskBin with { Right = maskedField };
                                        }

                                        passFolded++;
                                        return maskedField;
                                    }
                                }
                            }

                            break;
                        }

                        // 2) 模 2^{8w} 窄截断跨加减乘位运算同态 + 直接截断投影：
                        // 如 `(int)(load.compound_part(s, 1) + startIndex)` -> `s._startIndex + startIndex`（TwoRegisterValueGameTests）
                        // 以及 `cast_i16(zero_extend_u64(cast_u16(token:i16)))` -> `token`（UniTask.Yield）！
                        case SemanticExpression.Unary
                        {
                            Operator: "truncate" or "cast" or "int_convert" or "uint_convert",
                            Type: TypeConstraint.Integer { Width: (8 or 16 or 32) and var narrowBits } narrowInt,
                            Operand: var truncInner
                        }:
                        {
                            var sliceBytes = narrowBits / 8;
                            if (TryProjectStructByteSlice(truncInner, sliceBytes, narrowInt, defsAt, fields, resolver, context, pointerSize, expr.Evidence, out var directSlice))
                            {
                                passFolded++;
                                return CoerceProjectedSlice(directSlice, narrowInt, expr.Evidence);
                            }

                            if (TryReduceModulo2PowW(truncInner, narrowInt, defsAt, expr.Evidence, out var modUnary, out var didUnary) && didUnary)
                            {
                                passFolded++;
                                return modUnary;
                            }

                            var innerBin = truncInner is SemanticExpression.Local bLoc && defsAt.TryGetValue(bLoc.Id, out var bDef)
                                ? bDef as SemanticExpression.Binary
                                : truncInner as SemanticExpression.Binary;
                            if (innerBin is { Operator: "+" or "-" or "*" or "&" or "|" or "^", Left: var binL, Right: var binR })
                            {
                                var leftProj = TryProjectStructByteSlice(binL, sliceBytes, narrowInt, defsAt, fields, resolver, context, pointerSize, expr.Evidence, out var lp)
                                    ? CoerceProjectedSlice(lp, narrowInt, expr.Evidence)
                                    : null;
                                var rightProj = TryProjectStructByteSlice(binR, sliceBytes, narrowInt, defsAt, fields, resolver, context, pointerSize, expr.Evidence, out var rp)
                                    ? CoerceProjectedSlice(rp, narrowInt, expr.Evidence)
                                    : null;
                                if (leftProj is not null || rightProj is not null)
                                {
                                    var finalL = leftProj ?? NarrowModularOperand(binL, narrowInt, expr.Evidence);
                                    var finalR = rightProj ?? NarrowModularOperand(binR, narrowInt, expr.Evidence);
                                    passFolded++;
                                    return new SemanticExpression.Binary(innerBin.Operator, finalL, finalR, narrowInt, expr.Evidence);
                                }
                            }

                            break;
                        }

                        // 2b) 自身结果已声明为窄整数（w in {8, 16, 32}，如 ARM64 `add w2, w19, w22` 降成的 32 位 Binary），
                        // 但左右操作数仍携带 64 位拼接高半字（`low | (high << 32)`）或 `load.compound_part`：按 Z / 2^w Z 同态消去高半字！
                        case SemanticExpression.Binary
                        {
                            Operator: "+" or "-" or "*" or "|" or "^",
                            Type: TypeConstraint.Integer { Width: (8 or 16 or 32) and var binBits } narrowBinInt,
                            Left: var modBinL,
                            Right: var modBinR
                        } narrowBinExpr:
                        {
                            var binSliceBytes = binBits / 8;
                            SemanticExpression? projL = null;
                            SemanticExpression? projR = null;
                            if (modBinL.Type is not TypeConstraint.Integer { Width: var lw } || lw > binBits)
                            {
                                if (TryProjectStructByteSlice(modBinL, binSliceBytes, narrowBinInt, defsAt, fields, resolver, context, pointerSize, expr.Evidence, out var pL))
                                {
                                    projL = CoerceProjectedSlice(pL, narrowBinInt, expr.Evidence);
                                }
                            }

                            if (modBinR.Type is not TypeConstraint.Integer { Width: var rw } || rw > binBits)
                            {
                                if (TryProjectStructByteSlice(modBinR, binSliceBytes, narrowBinInt, defsAt, fields, resolver, context, pointerSize, expr.Evidence, out var pR))
                                {
                                    projR = CoerceProjectedSlice(pR, narrowBinInt, expr.Evidence);
                                }
                            }

                            var reducedL = projL is not null;
                            var nextModL = projL ?? modBinL;
                            if (!reducedL && TryReduceModulo2PowW(modBinL, narrowBinInt, defsAt, expr.Evidence, out var rl, out var dl) && dl)
                            {
                                nextModL = rl;
                                reducedL = true;
                            }

                            var reducedR = projR is not null;
                            var nextModR = projR ?? modBinR;
                            if (!reducedR && TryReduceModulo2PowW(modBinR, narrowBinInt, defsAt, expr.Evidence, out var rr, out var dr) && dr)
                            {
                                nextModR = rr;
                                reducedR = true;
                            }

                            if (reducedL || reducedR)
                            {
                                passFolded++;
                                return narrowBinExpr with
                                {
                                    Left = NarrowModularOperand(nextModL, narrowBinInt, expr.Evidence),
                                    Right = NarrowModularOperand(nextModR, narrowBinInt, expr.Evidence)
                                };
                            }

                            break;
                        }

                        // 3) 字节对齐右移提取顶端字段：`word >>u 8k` / `word >> 8k`（含符号位一致性校验与 64 位 `asr` 无符号 32 位字段有符号转型）
                        case SemanticExpression.Binary
                        {
                            Operator: (">>" or ">>u") and var shOp,
                            Left: var shSrc,
                            Right: var shAmt,
                            Type: TypeConstraint.Integer { Width: (32 or 64) and var shWidth } shResType
                        } when SemanticConstants.TryInt64(shAmt, out var shBits) && shBits > 0 && shBits < shWidth && shBits % 8 == 0:
                        {
                            var shiftByteOff = (int)(shBits / 8);
                            if (TryDecomposeRegisterWordOrigin(shSrc, defsAt, fields, context, pointerSize, out var shOwnerExpr, out var shOwnerKey, out var shWordByteOff)
                                && fields.UnboxedInstanceSize(shOwnerKey, context) is > 0 and var vtSize)
                            {
                                var wordValidBytes = Math.Min(8, vtSize - shWordByteOff);
                                var shiftRegBytes = shWidth / 8;
                                var topSliceBytes = 0;
                                if (shOp == ">>")
                                {
                                    if (wordValidBytes >= shiftRegBytes && shiftByteOff < shiftRegBytes)
                                    {
                                        topSliceBytes = shiftRegBytes - shiftByteOff;
                                    }
                                }
                                else if (shWidth == 32)
                                {
                                    var eff32 = Math.Min(wordValidBytes, 4);
                                    if (shiftByteOff < eff32)
                                    {
                                        topSliceBytes = eff32 - shiftByteOff;
                                    }
                                }
                                else if (wordValidBytes == 8 || shOwnerExpr is not SemanticExpression.Parameter)
                                {
                                    if (shiftByteOff < wordValidBytes)
                                    {
                                        topSliceBytes = wordValidBytes - shiftByteOff;
                                    }
                                }

                                if (topSliceBytes is 1 or 2 or 4
                                    && ResolveNonUnionLeafField(shOwnerExpr, shOwnerKey, shWordByteOff + shiftByteOff, topSliceBytes, new TypeConstraint.Unknown(expr.Evidence), fields, resolver, context, pointerSize, expr.Evidence) is { } topField
                                    && NormalizePrimitiveType(topField.Type, pointerSize) is (TypeConstraint.Integer or TypeConstraint.Enum) and var normTopType)
                                {
                                    var isUnsignedTop = normTopType is TypeConstraint.Integer { Signedness: Signedness.Unsigned }
                                        or TypeConstraint.Enum { Underlying.Signedness: Signedness.Unsigned };
                                    var isSignedTop = normTopType is TypeConstraint.Integer { Signedness: Signedness.Signed }
                                        or TypeConstraint.Enum { Underlying.Signedness: Signedness.Signed };
                                    if (shOp == ">>")
                                    {
                                        if (topSliceBytes * 8 == shWidth || isSignedTop)
                                        {
                                            passFolded++;
                                            return topField;
                                        }

                                        if (topSliceBytes == 4 && shWidth == 64 && isUnsignedTop)
                                        {
                                            passFolded++;
                                            return new SemanticExpression.Unary("cast", topField, new TypeConstraint.Integer(32, Signedness.Signed, expr.Evidence), expr.Evidence);
                                        }
                                    }
                                    else if (!(topSliceBytes < 4 && topSliceBytes * 8 < shWidth && !isUnsignedTop))
                                    {
                                        passFolded++;
                                        return topField;
                                    }
                                }
                            }

                            break;
                        }

                        // 4) `arm64.sbfx` / `arm64.ubfx` 字节对齐位域提取投影
                        case SemanticExpression.RuntimeIntrinsic
                        {
                            Name: "arm64.sbfx" or "arm64.ubfx",
                            Arguments: [var bfSrc, var lsbArg, var widthArg]
                        } extract when SemanticConstants.TryInt64(lsbArg, out var lsb)
                            && SemanticConstants.TryInt64(widthArg, out var wBits)
                            && lsb >= 0 && lsb % 8 == 0
                            && wBits is 8 or 16 or 32:
                        {
                            var byteOff = (int)(lsb / 8);
                            var byteW = (int)(wBits / 8);
                            var sign = extract.Name == "arm64.sbfx" ? Signedness.Signed : Signedness.Unsigned;
                            var targetInt = new TypeConstraint.Integer((int)wBits, sign, extract.Evidence);
                            if (TryDecomposeRegisterWordOrigin(bfSrc, defsAt, fields, context, pointerSize, out var ownerExpr, out var ownerKey, out var baseByteOff)
                                && ResolveNonUnionLeafField(ownerExpr, ownerKey, baseByteOff + byteOff, byteW, targetInt, fields, resolver, context, pointerSize, extract.Evidence) is { } bfField)
                            {
                                passFolded++;
                                return CoerceProjectedSlice(bfField, extract.Type is TypeConstraint.Integer ? extract.Type : targetInt, extract.Evidence);
                            }

                            break;
                        }

                        case SemanticExpression.RuntimeIntrinsic
                        {
                            Name: "load.compound_part",
                            Arguments: [var cpFloatSrc, var cpFloatIdx, ..],
                            Type: TypeConstraint.Float { Width: (32 or 64) and var cpFloatBits } cpFloatType
                        } when SemanticConstants.TryInt64(cpFloatIdx, out var cpLane) && cpLane == 0:
                        {
                            if (TryProjectStructByteSlice(cpFloatSrc, cpFloatBits / 8, cpFloatType, defsAt, fields, resolver, context, pointerSize, expr.Evidence, out var fField))
                            {
                                passFolded++;
                                return CoerceProjectedSlice(fField, cpFloatType, expr.Evidence);
                            }

                            break;
                        }

                        case SemanticExpression.Unary
                        {
                            Operator: "bit_cast",
                            Type: TypeConstraint.Float { Width: (32 or 64) and var bcFloatBits } bcFloatType,
                            Operand: var bcFloatSrc
                        }:
                        {
                            if (TryProjectStructByteSlice(bcFloatSrc, bcFloatBits / 8, bcFloatType, defsAt, fields, resolver, context, pointerSize, expr.Evidence, out var bcField))
                            {
                                passFolded++;
                                return CoerceProjectedSlice(bcField, bcFloatType, expr.Evidence);
                            }

                            break;
                        }

                        // 5) 调用或构造实参按标量形参宽度投影寄存器字
                        case SemanticExpression.Call { ParameterTypes.IsDefaultOrEmpty: false } call:
                        {
                            var args = call.Arguments;
                            for (var a = 0; a < Math.Min(args.Length, call.ParameterTypes.Length); a++)
                            {
                                var pType = call.ParameterTypes[a];
                                if (pType switch { TypeConstraint.ManagedValue mv => (TypeKey?)mv.Type, TypeConstraint.Enum en => en.Type, _ => null } is { } maskParamKey)
                                {
                                    if (args[a] is SemanticExpression.Binary { Operator: "&", Left: var amL, Right: var amR })
                                    {
                                        var (amVal, amConst) = amR is SemanticExpression.Constant ? (amL, amR) : (amR, amL);
                                        var amDeref = amVal is SemanticExpression.Local avl && defsAt.TryGetValue(avl.Id, out var avd) ? avd : amVal;
                                        if (SemanticConstants.TryInt64(amConst, out var amBits)
                                            && amDeref.Type is TypeConstraint.ManagedValue { Type: var amVt }
                                            && TypeKey.SameDefinition(amVt, maskParamKey)
                                            && fields.UnboxedInstanceSize(amVt, context) is > 0 and <= 8 and var amSz)
                                        {
                                            var amFull = amSz == 8 ? ulong.MaxValue : (1UL << (amSz * 8)) - 1UL;
                                            if ((unchecked((ulong)amBits) & amFull) == amFull)
                                            {
                                                args = args.SetItem(a, amVal.Type is TypeConstraint.ManagedValue ? amVal : amDeref);
                                                passFolded++;
                                                continue;
                                            }
                                        }
                                    }
                                    else if (TryStripDeadHighBitsOr(args[a], maskParamKey, defsAt, fields, context) is { } strippedOrArg)
                                    {
                                        args = args.SetItem(a, strippedOrArg);
                                        passFolded++;
                                        continue;
                                    }
                                }

                                if ((includeFirstWord || HasExplicitWordSlice(args[a], defsAt))
                                    && pType is TypeConstraint.Integer or TypeConstraint.Float or TypeConstraint.Enum
                                    && UnifiedMemoryFacts.Width(pType, pointerSize) is (1 or 2 or 4 or 8) and var pw)
                                {
                                    if (!AccessPathTyping.Fits(args[a].Type, pType, pointerSize)
                                        && TryProjectStructByteSlice(args[a], pw, pType, defsAt, fields, resolver, context, pointerSize, call.Evidence, out var pField))
                                    {
                                        args = args.SetItem(a, CoerceProjectedSlice(pField, pType, call.Evidence));
                                        passFolded++;
                                    }
                                    else if (args[a] is SemanticExpression.Local argLoc
                                        && defsAt.TryGetValue(argLoc.Id, out var argDef)
                                        && (argDef is SemanticExpression.RuntimeIntrinsic { Name: "load.compound_part", Arguments: [var innerCpSrc, var innerCpIdx, ..] }
                                                && SemanticConstants.TryInt64(innerCpIdx, out var innerCpLane) && innerCpLane == 0
                                                && TryProjectStructByteSlice(innerCpSrc, pw, pType, defsAt, fields, resolver, context, pointerSize, call.Evidence, out var cpCallField)
                                                && (pField = cpCallField) is not null
                                            || argDef is SemanticExpression.Unary { Operator: "bit_cast", Operand: var innerBcSrc }
                                                && TryProjectStructByteSlice(innerBcSrc, pw, pType, defsAt, fields, resolver, context, pointerSize, call.Evidence, out var bcCallField)
                                                && (pField = bcCallField) is not null))
                                    {
                                        args = args.SetItem(a, CoerceProjectedSlice(pField, pType, call.Evidence));
                                        passFolded++;
                                    }
                                }
                                else if (pType is TypeConstraint.ManagedValue mvParam
                                    && args[a].Type is TypeConstraint.Integer
                                    && TryUnpackPackedStructArgument(args[a], mvParam, defsAt, fields, context, pointerSize, call.Evidence) is { } unpackedCallArg)
                                {
                                    args = args.SetItem(a, unpackedCallArg);
                                    passFolded++;
                                }
                            }

                            if (args != call.Arguments)
                            {
                                return call with { Arguments = args };
                            }

                            break;
                        }

                        case SemanticExpression.NewObject { Arguments.IsDefaultOrEmpty: false } created:
                        {
                            var updatedCreated = created;
                            if (updatedCreated.Type is TypeConstraint.ManagedValue
                                && updatedCreated.Members.IsDefault
                                && fields is IConstructorSignatureLookup ctorSigLookup
                                && ctorSigLookup.HasInstanceConstructor(updatedCreated.ObjectType, updatedCreated.Arguments.Length) == false
                                && fields.ValueTypeInstanceFields(updatedCreated.ObjectType, context) is { } initFields
                                && initFields.Length == updatedCreated.Arguments.Length)
                            {
                                updatedCreated = updatedCreated with { Members = [.. initFields.Select(f => f.Key)] };
                                passFolded++;
                            }

                            var pTypes = !updatedCreated.ParameterTypes.IsDefaultOrEmpty
                                ? updatedCreated.ParameterTypes
                                : (fields as IConstructorSignatureLookup)?.ConstructorParameterTypes(updatedCreated.ObjectType, updatedCreated.Arguments.Length) ?? [];
                            if (pTypes.IsDefaultOrEmpty
                                && fields.ValueTypeInstanceFields(updatedCreated.ObjectType, context) is { } vtMembers
                                && vtMembers.Length == updatedCreated.Arguments.Length)
                            {
                                pTypes = [.. vtMembers.Select(m => m.Type)];
                            }

                            if (!pTypes.IsDefaultOrEmpty)
                            {
                                var args = updatedCreated.Arguments;
                                for (var a = 0; a < Math.Min(args.Length, pTypes.Length); a++)
                                {
                                    var pType = pTypes[a];
                                    if (pType switch { TypeConstraint.ManagedValue mv => (TypeKey?)mv.Type, TypeConstraint.Enum en => en.Type, _ => null } is { } maskParamKey)
                                    {
                                        if (args[a] is SemanticExpression.Binary { Operator: "&", Left: var amL, Right: var amR })
                                        {
                                            var (amVal, amConst) = amR is SemanticExpression.Constant ? (amL, amR) : (amR, amL);
                                            var amDeref = amVal is SemanticExpression.Local avl && defsAt.TryGetValue(avl.Id, out var avd) ? avd : amVal;
                                            if (SemanticConstants.TryInt64(amConst, out var amBits)
                                                && amDeref.Type is TypeConstraint.ManagedValue { Type: var amVt }
                                                && TypeKey.SameDefinition(amVt, maskParamKey)
                                                && fields.UnboxedInstanceSize(amVt, context) is > 0 and <= 8 and var amSz)
                                            {
                                                var amFull = amSz == 8 ? ulong.MaxValue : (1UL << (amSz * 8)) - 1UL;
                                                if ((unchecked((ulong)amBits) & amFull) == amFull)
                                                {
                                                    args = args.SetItem(a, amVal.Type is TypeConstraint.ManagedValue ? amVal : amDeref);
                                                    passFolded++;
                                                    continue;
                                                }
                                            }
                                        }
                                        else if (TryStripDeadHighBitsOr(args[a], maskParamKey, defsAt, fields, context) is { } strippedCtorOrArg)
                                        {
                                            args = args.SetItem(a, strippedCtorOrArg);
                                            passFolded++;
                                            continue;
                                        }
                                    }

                                    if ((includeFirstWord || HasExplicitWordSlice(args[a], defsAt))
                                        && pType is TypeConstraint.Integer or TypeConstraint.Float or TypeConstraint.Enum
                                        && UnifiedMemoryFacts.Width(pType, pointerSize) is (1 or 2 or 4 or 8) and var pw
                                        && !AccessPathTyping.Fits(args[a].Type, pType, pointerSize)
                                        && TryProjectStructByteSlice(args[a], pw, pType, defsAt, fields, resolver, context, pointerSize, updatedCreated.Evidence, out var cField))
                                    {
                                        args = args.SetItem(a, CoerceProjectedSlice(cField, pType, updatedCreated.Evidence));
                                        passFolded++;
                                    }
                                    else if (pType is TypeConstraint.ManagedValue mvCtorParam
                                        && args[a].Type is TypeConstraint.Integer
                                        && TryUnpackPackedStructArgument(args[a], mvCtorParam, defsAt, fields, context, pointerSize, updatedCreated.Evidence) is { } unpackedCtorArg)
                                    {
                                        args = args.SetItem(a, unpackedCtorArg);
                                        passFolded++;
                                    }
                                }

                                if (args != updatedCreated.Arguments)
                                {
                                    return updatedCreated with { Arguments = args };
                                }
                            }

                            if (!ReferenceEquals(updatedCreated, created))
                            {
                                return updatedCreated;
                            }

                            break;
                        }
                    }

                    return expr;
                });

                if (passFolded != before || !ReferenceEquals(nextStmt, block.Statements[idx]))
                {
                    changed = true;
                }

                outStmts.Add(nextStmt);
            }

            if (changed)
            {
                rewritten[block.Id] = block with { Statements = outStmts.ToImmutable() };
            }
        }

        if (passFolded > 0)
        {
            current = SemanticReachability.KeepReachable(current, rewritten);
            totalFolded += passFolded;
        }

        return (current, totalFolded);
    }

}
