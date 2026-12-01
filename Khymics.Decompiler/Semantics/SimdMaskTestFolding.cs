using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// <c>if (v.x &lt; 0f || v.y &lt; 0f)</c> 的 NEON 写法：<c>fcmlt v1.2s, v0.2s, #0; dup v2.2s, v1.s[1]; orr v1.8b, v1.8b, v2.8b; fmov w9, s1; tbz w9, #0, …</c>。
/// 每条 lane 的比较结果是全 1 / 全 0 的掩码，掩码按位或、与之后只测最低位，就是这几个比较的或、与。
/// 掩码局部只赋值一次、只被测最低位时，定义改成布尔值（还在原处求值），测试改成读它。
/// </summary>
public static class SimdMaskTestFolding
{
    public static SemanticMethod Apply(SemanticMethod method, IConstantMemoryReader? memory = null)
    {
        ArgumentNullException.ThrowIfNull(method);
        method = ScalarizeIntegerCompareMasks(method, memory);
        var definitions = SemanticDefinitions.Collect(method);
        var candidates = new Dictionary<int, SemanticExpression>();
        var counts = new Dictionary<int, int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value })
            {
                counts[target.Id] = counts.GetValueOrDefault(target.Id) + 1;
                if (Condition(value, definitions) is { } condition)
                {
                    candidates[target.Id] = condition;
                }
            }
        }

        foreach (var (id, count) in counts)
        {
            if (count != 1)
            {
                candidates.Remove(id);
            }
        }

        // 还有别的读法（整颗当值用）就不是布尔。
        if (candidates.Count > 0)
        {
            foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
            {
                foreach (var root in SemanticExpressionWalk.Roots(statement))
                {
                    if (statement is not SemanticStatement.Assign { Target: SemanticExpression.Local target } || !ReferenceEquals(root, target))
                    {
                        Visit(root);
                    }
                }
            }
        }

        var locals = new Dictionary<int, SemanticExpression.Local>();
        var rewritten = new Dictionary<int, SemanticBlock>();
        if (candidates.Count > 0)
        {
            foreach (var block in method.Blocks)
            {
                ImmutableArray<SemanticStatement>.Builder? statements = null;
                for (var index = 0; index < block.Statements.Length; index++)
                {
                    if (block.Statements[index] is SemanticStatement.Assign { Target: SemanticExpression.Local target } assign
                        && candidates.TryGetValue(target.Id, out var condition))
                    {
                        var typed = target with { Type = condition.Type };
                        locals[target.Id] = typed;
                        statements ??= block.Statements.ToBuilder();
                        statements[index] = assign with { Target = typed, Value = condition };
                    }
                }

                if (statements is not null)
                {
                    rewritten[block.Id] = block with { Statements = statements.ToImmutable() };
                }
            }
        }

        var intermediate = rewritten.Count == 0 ? method : SemanticReachability.KeepReachable(method, rewritten);
        var currentDefinitions = rewritten.Count == 0 ? definitions : SemanticDefinitions.Collect(intermediate);
        var foldedInline = false;
        var mapped = SemanticExpressionMap.Map(intermediate, expression =>
        {
            if (TestedBit(expression) is var (id, positive) && locals.TryGetValue(id, out var local))
            {
                return positive ? local : new SemanticExpression.Unary("!", local, local.Type, expression.Evidence);
            }

            if (MaskedBit(expression) is SemanticExpression.Local maskedLocal && locals.TryGetValue(maskedLocal.Id, out var boolLocal))
            {
                return boolLocal;
            }

            if (expression is SemanticExpression.Binary { Operator: "==" or "!=", Left: var testLeft, Right: var testRight } bitTest
                && SemanticConstants.TryInt64(testRight, out var zeroVal) && zeroVal == 0
                && MaskedBit(testLeft) is { } inlineMask
                && Boolean(inlineMask, currentDefinitions, depth: 0) is { } inlineBitCond)
            {
                foldedInline = true;
                return bitTest.Operator == "!="
                    ? inlineBitCond
                    : new SemanticExpression.Unary("!", inlineBitCond, inlineBitCond.Type, expression.Evidence);
            }

            if (MaskedBit(expression) is { } rawMask
                && Boolean(rawMask, currentDefinitions, depth: 0) is { } inlineCondition)
            {
                foldedInline = true;
                return inlineCondition;
            }

            if (TrySignBitSplatTest(expression, currentDefinitions) is { } splatCond)
            {
                foldedInline = true;
                return splatCond;
            }

            if (TryMaskedCompareSelect(expression, currentDefinitions) is { } maskedSelect)
            {
                foldedInline = true;
                return maskedSelect;
            }

            return expression;
        });

        var standaloneFolded = false;
        var afterStandalone = FoldStandaloneScalarCompares(mapped, ref standaloneFolded);
        return rewritten.Count == 0 && !foldedInline && !standaloneFolded ? method : afterStandalone;

        void Visit(SemanticExpression expression)
        {
            if (TestedBit(expression) is not null || MaskedBit(expression) is SemanticExpression.Local)
            {
                return;
            }

            if (expression is SemanticExpression.Local local)
            {
                candidates.Remove(local.Id);
            }

            foreach (var child in SemanticExpressionWalk.Children(expression))
            {
                Visit(child);
            }
        }
    }

    /// <summary>
    /// 按位掩码择零：`(~cmp(a, b)) &amp; mask` / `cmp(a, b) &amp; mask`（如 Clang 向量化多个 bool 拼位掩码生成的
    /// `(~arm64.cmeq(flag, 0)) &amp; 16`）：ARM64 比较指令产出全 1（-1）或全 0 掩码，
    /// 与常量/标量 `mask` 按位与严格等价于 `cond ? mask : 0`。
    /// </summary>
    private static SemanticExpression? TryMaskedCompareSelect(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (expression is not SemanticExpression.Binary { Operator: "&", Left: var left, Right: var right } binary)
        {
            return null;
        }

        SemanticExpression? cond = TryScalarCompareCondition(left, definitions);
        SemanticExpression mask = right;
        if (cond is null)
        {
            cond = TryScalarCompareCondition(right, definitions);
            mask = left;
        }

        if (cond is null || !IsPureMaskOperand(mask))
        {
            return null;
        }

        var resultType = binary.Type is TypeConstraint.Integer or TypeConstraint.Enum
            ? binary.Type
            : mask.Type is TypeConstraint.Integer or TypeConstraint.Enum
                ? mask.Type
                : new TypeConstraint.Integer(32, Signedness.Signed, binary.Evidence);
        var typedMask = mask;
        if (typedMask is SemanticExpression.Constant { Value: float or double } floatMask
            && SemanticConstants.TryInt64(floatMask, out var intMask))
        {
            typedMask = new SemanticExpression.Constant((int)intMask, resultType, floatMask.Evidence);
        }
        else if (typedMask.Type is TypeConstraint.Float)
        {
            typedMask = new SemanticExpression.Unary("cast", typedMask, resultType, typedMask.Evidence);
        }

        var zero = new SemanticExpression.Constant(0, resultType, binary.Evidence);
        return new SemanticExpression.RuntimeIntrinsic("cselect", [cond, typedMask, zero], resultType, binary.Evidence);
    }

    private static SemanticExpression? TryScalarCompareCondition(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        bool negated = false,
        int depth = 0)
    {
        if (depth > 8)
        {
            return null;
        }

        expression = PeelMaskCasts(expression);
        if (expression is SemanticExpression.Local local && definitions.TryGetValue(local.Id, out var defined))
        {
            return TryScalarCompareCondition(defined, definitions, negated, depth + 1);
        }

        if (expression is SemanticExpression.Unary { Operator: "~", Operand: var inner })
        {
            return TryScalarCompareCondition(inner, definitions, !negated, depth + 1);
        }

        if (expression is not SemanticExpression.RuntimeIntrinsic compare)
        {
            return null;
        }

        var evidence = compare.Evidence;
        SemanticExpression? cond = null;
        if (Relation(compare.Name) is { } floatRel)
        {
            if (compare.Arguments.Length == 1 && IsScalarCompareOperand(compare.Arguments[0]))
            {
                var zero = new SemanticExpression.Constant(0f, new TypeConstraint.Float(32, evidence), evidence);
                cond = new SemanticExpression.Binary(floatRel, compare.Arguments[0], zero, Bool(evidence), evidence);
            }
            else if (compare.Arguments.Length == 2
                && IsScalarCompareOperand(compare.Arguments[0])
                && IsScalarCompareOperand(compare.Arguments[1]))
            {
                cond = new SemanticExpression.Binary(
                    floatRel,
                    DecodeFloatConstant(compare.Arguments[0], compare.Arguments[1].Type),
                    DecodeFloatConstant(compare.Arguments[1], compare.Arguments[0].Type),
                    Bool(evidence),
                    evidence);
            }
        }
        else if (IntegerVectorRelation(compare.Name) is var (intOp, unsigned, compareZero))
        {
            if (compare.Arguments.Length == 1 && (compareZero || intOp is ">=" or ">" or "==") && IsScalarCompareOperand(compare.Arguments[0]))
            {
                var lhs = compare.Arguments[0];
                if (intOp == "==" && lhs.Type is TypeConstraint.Integer { Width: 1 })
                {
                    cond = new SemanticExpression.Unary("!", lhs, Bool(evidence), evidence);
                }
                else
                {
                    var zero = new SemanticExpression.Constant(0, lhs.Type is TypeConstraint.Integer ? lhs.Type : new TypeConstraint.Integer(32, unsigned ? Signedness.Unsigned : Signedness.Signed, evidence), evidence);
                    cond = new SemanticExpression.Binary(intOp, lhs, zero, Bool(evidence), evidence);
                }
            }
            else if (compare.Arguments.Length == 2
                && IsScalarCompareOperand(compare.Arguments[0])
                && IsScalarCompareOperand(compare.Arguments[1]))
            {
                var lhs = compare.Arguments[0];
                var rhs = compare.Arguments[1];
                if (intOp == "==" && lhs.Type is TypeConstraint.Integer { Width: 1 } && IsNumericZero(rhs))
                {
                    cond = new SemanticExpression.Unary("!", lhs, Bool(evidence), evidence);
                }
                else if (intOp == "==" && rhs.Type is TypeConstraint.Integer { Width: 1 } && IsNumericZero(lhs))
                {
                    cond = new SemanticExpression.Unary("!", rhs, Bool(evidence), evidence);
                }
                else if (intOp == "&!=0")
                {
                    var masked = new SemanticExpression.Binary("&", lhs, rhs, lhs.Type, evidence);
                    cond = new SemanticExpression.Binary("!=", masked, new SemanticExpression.Constant(0, lhs.Type, evidence), Bool(evidence), evidence);
                }
                else
                {
                    if (unsigned && intOp is ">" or ">=" or "<" or "<=")
                    {
                        var width = lhs.Type is TypeConstraint.Integer { Width: 64 }
                            || rhs.Type is TypeConstraint.Integer { Width: 64 }
                            ? 64
                            : 32;
                        var unsignedType = new TypeConstraint.Integer(width, Signedness.Unsigned, evidence);
                        lhs = EnsureUnsignedCompareOperand(lhs, unsignedType);
                        rhs = EnsureUnsignedCompareOperand(rhs, unsignedType);
                    }

                    cond = new SemanticExpression.Binary(intOp, lhs, rhs, Bool(evidence), evidence);
                }
            }
        }

        if (cond is null)
        {
            return null;
        }

        return negated ? NegateBoolean(cond, evidence) : cond;
    }

    private static SemanticExpression EnsureUnsignedCompareOperand(SemanticExpression operand, TypeConstraint.Integer unsignedType)
    {
        if (operand.Type is TypeConstraint.Integer { Signedness: Signedness.Unsigned } existing
            && existing.Width == unsignedType.Width)
        {
            return operand;
        }

        if (operand is SemanticExpression.Constant constant && SemanticConstants.TryInt64(constant.Value, out var raw))
        {
            object converted = unsignedType.Width <= 32 ? unchecked((uint)raw) : unchecked((ulong)raw);
            return constant with { Value = converted, Type = unsignedType };
        }

        return new SemanticExpression.Unary("cast", operand, unsignedType, operand.Evidence);
    }

    private static bool IsScalarCompareOperand(SemanticExpression operand) =>
        operand.Type is TypeConstraint.Float { Width: 32 or 64 }
            or TypeConstraint.Integer { Width: <= 64 }
            or TypeConstraint.Enum
        && operand is not SemanticExpression.RuntimeIntrinsic { Name: "load.compound_part" or "insert.compound_part" or "arm64.ushll" or "arm64.sshll" or "arm64.xtn" or "arm64.xtn2" }
        && IsPureMaskOperand(operand);

    /// <summary>
    /// 独立标量比较掩码（如内联 `Mathf.Floor` 的 `num9 + arm64.fcmgt((float)num9, num8)`）：
    /// 未被向量归约（uminv/umaxv/xtn/insert）消费且操作数均为精确标量的 `arm64.fcm*` / `arm64.cm*`，
    /// 按 ARM64 架构语义精确等价于 `(a &lt;op&gt; b) ? -1 : 0`。
    /// </summary>
    private static SemanticMethod FoldStandaloneScalarCompares(SemanticMethod method, ref bool folded)
    {
        var vectorConsumed = new HashSet<SemanticExpression>(ReferenceEqualityComparer.Instance);
        foreach (var expr in method.Blocks.SelectMany(block => block.Statements).SelectMany(SemanticExpressionWalk.All))
        {
            if (expr is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "arm64.uminv" or "arm64.umaxv" or "arm64.xtn" or "arm64.xtn2"
                        or "arm64.cmlt" or "arm64.shl" or "insert.compound_part" or "load.compound_part"
                } vecOp)
            {
                foreach (var arg in vecOp.Arguments)
                {
                    foreach (var child in SemanticExpressionWalk.All(arg))
                    {
                        vectorConsumed.Add(child);
                    }
                }
            }
        }

        var defs = SemanticDefinitions.Collect(method);
        var changed = false;
        var mapped = SemanticExpressionMap.Map(method, expr =>
        {
            if (expr is not SemanticExpression.RuntimeIntrinsic cmp
                || vectorConsumed.Contains(cmp)
                || (Relation(cmp.Name) is null && IntegerVectorRelation(cmp.Name) is null)
                || cmp.Type is not (TypeConstraint.Integer { Width: <= 64 } or TypeConstraint.Unknown)
                || TryScalarCompareCondition(cmp, defs) is not { } cond)
            {
                return expr;
            }

            changed = true;
            var outType = cmp.Type is TypeConstraint.Integer intType
                ? intType
                : new TypeConstraint.Integer(32, Signedness.Signed, cmp.Evidence);
            var allOnes = new SemanticExpression.Constant(-1, outType, cmp.Evidence);
            var zero = new SemanticExpression.Constant(0, outType, cmp.Evidence);
            return new SemanticExpression.RuntimeIntrinsic("cselect", [cond, allOnes, zero], outType, cmp.Evidence);
        });
        folded |= changed;
        return changed ? mapped : method;
    }

    private static SemanticExpression PeelMaskCasts(SemanticExpression expression)
    {
        while (expression is SemanticExpression.Unary
            {
                Operator: "cast" or "zero_extend" or "sign_extend" or "truncate" or "uint_convert" or "int_convert" or "float_convert" or "bit_cast"
            } unary)
        {
            expression = unary.Operand;
        }

        return expression;
    }

    /// <summary>
    /// NEON 条件符号位掩码测试：LLVM 将 <c>cond ? -v : v</c>（Vector2/3）降为
    /// <c>dup v, cond; shl v, v, #(laneBits - 1); cselect(load.compound_part(v, k) &lt; 0, ...)</c>。
    /// 布尔值（0/1）广播并左移到 lane 最高位后，每条 lane 仅可能是 0 或符号位 1，
    /// 其 <c>&lt; 0</c> / <c>!= 0</c> 等价于 <c>cond</c>，<c>&gt;= 0</c> / <c>== 0</c> 等价于 <c>!cond</c>。
    /// </summary>
    private static SemanticExpression? TrySignBitSplatTest(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (expression is not SemanticExpression.Binary { Operator: "<" or ">=" or ">" or "<=" or "==" or "!=", Left: var left, Right: var right } binary)
        {
            return null;
        }

        SemanticExpression partExpr;
        bool positive;
        if (SemanticConstants.TryInt64(right, out var rz) && rz == 0)
        {
            partExpr = PeelMaskCasts(left);
            switch (binary.Operator)
            {
                case "<":
                case "!=":
                    positive = true;
                    break;
                case ">=":
                case "==":
                    positive = false;
                    break;
                default:
                    return null;
            }
        }
        else if (SemanticConstants.TryInt64(left, out var lz) && lz == 0)
        {
            partExpr = PeelMaskCasts(right);
            switch (binary.Operator)
            {
                case ">":
                case "!=":
                    positive = true;
                    break;
                case "<=":
                case "==":
                    positive = false;
                    break;
                default:
                    return null;
            }
        }
        else
        {
            return null;
        }

        if (partExpr is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.compound_part",
                Arguments: [var vecArg, var laneArg]
            } part
            || !SemanticConstants.TryInt64(laneArg, out var lane)
            || lane < 0)
        {
            return null;
        }

        if (binary.Operator is "<" or ">=" or ">" or "<="
            && part.Type is TypeConstraint.Integer { Signedness: Signedness.Unsigned })
        {
            return null;
        }

        var laneBits = part.AccessWidth > 0
            ? part.AccessWidth * 8
            : part.Type is TypeConstraint.Integer { Width: var w and (8 or 16 or 32 or 64) }
                ? w
                : 32;

        var shifted = ChaseLocal(vecArg, definitions);
        if (shifted is not SemanticExpression.RuntimeIntrinsic { Name: "arm64.shl", Arguments: [var splatArg, var shiftArg] }
            || !SemanticConstants.TryInt64(shiftArg, out var shift)
            || shift != laneBits - 1)
        {
            return null;
        }

        var splat = ChaseLocal(splatArg, definitions);
        if (splat is not SemanticExpression.RuntimeIntrinsic { Name: "arm64.lane_splat" or "arm64.dup", Arguments: [var scalar] })
        {
            return null;
        }

        scalar = ChaseLocal(scalar, definitions);
        var isBool = scalar.Type is TypeConstraint.Integer { Width: 1 }
            || scalar is SemanticExpression.Binary { Operator: "==" or "!=" or "<" or "<=" or ">" or ">=" or "&&" or "||" }
            || scalar is SemanticExpression.Unary { Operator: "!" };
        if (!isBool || !IsPureMaskOperand(scalar))
        {
            return null;
        }

        return positive
            ? scalar
            : new SemanticExpression.Unary("!", scalar, Bool(binary.Evidence), binary.Evidence);

        static SemanticExpression ChaseLocal(SemanticExpression node, IReadOnlyDictionary<int, SemanticExpression> defs)
        {
            var cur = PeelMaskCasts(node);
            for (var step = 0; step < 4 && cur is SemanticExpression.Local loc && defs.TryGetValue(loc.Id, out var def); step++)
            {
                cur = PeelMaskCasts(def);
            }

            return cur;
        }
    }

    /// <summary><c>(x &amp; 1)</c> 或 <c>(1 &amp; x)</c>：提取被测最低位的掩码表达式。</summary>
    private static SemanticExpression? MaskedBit(SemanticExpression expression)
    {
        expression = PeelMaskCasts(expression);
        if (expression is not SemanticExpression.Binary { Operator: "&", Left: var left, Right: var right })
        {
            return null;
        }

        if (SemanticConstants.TryInt64(right, out var oneRight) && oneRight == 1)
        {
            return PeelMaskCasts(left);
        }

        if (SemanticConstants.TryInt64(left, out var oneLeft) && oneLeft == 1)
        {
            return PeelMaskCasts(right);
        }

        return null;
    }

    /// <summary><c>(x &amp; 1) != 0</c> / <c>(1 &amp; x) == 0</c>：x 和测到 1 是真还是假。</summary>
    private static (int Local, bool Positive)? TestedBit(SemanticExpression expression) =>
        expression is SemanticExpression.Binary
        {
            Operator: "==" or "!=",
            Left: var tested,
            Right: var zero
        } test
        && MaskedBit(tested) is SemanticExpression.Local mask
        && SemanticConstants.TryInt64(zero, out var nothing) && nothing == 0
            ? (mask.Id, test.Operator == "!=")
            : null;

    /// <summary>
    /// 掩码式子对应的布尔式子：比较，以及比较之间的按位或、与，或 NEON 跨 lane 规约（<c>arm64.uminv</c> / <c>arm64.umaxv</c>）。
    /// 单独一次比较归 <see cref="Arm64IeeeFloatFolding"/> 的掩码择一那些写法。
    /// </summary>
    private static SemanticExpression? Condition(SemanticExpression value, IReadOnlyDictionary<int, SemanticExpression> definitions) =>
        PeelMaskCasts(value) is SemanticExpression.Binary { Operator: "|" or "&" }
            or SemanticExpression.RuntimeIntrinsic { Name: "arm64.uminv" or "arm64.umaxv" or "insert.compound_part" }
            ? Boolean(value, definitions, depth: 0)
            : null;

    private static SemanticExpression? Boolean(
        SemanticExpression value,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        int depth)
    {
        if (depth > 24)
        {
            return null;
        }

        value = PeelMaskCasts(value);
        var evidence = value.Evidence;
        switch (value)
        {
            case SemanticExpression.Local local
                when definitions.TryGetValue(local.Id, out var defined)
                    && IsPureMaskSource(defined)
                    && Boolean(defined, definitions, depth + 1) is { } chased:
                return chased;
            case SemanticExpression.Unary { Operator: "~", Operand: var negated }
                when Boolean(negated, definitions, depth + 1) is { } innerBool:
                return NegateBoolean(innerBool, evidence);
            case SemanticExpression.Binary { Operator: "|" } orZero
                when IsNumericZero(orZero.Right) && Boolean(orZero.Left, definitions, depth + 1) is { } nonZeroLeft:
                return nonZeroLeft;
            case SemanticExpression.Binary { Operator: "|" } orZero
                when IsNumericZero(orZero.Left) && Boolean(orZero.Right, definitions, depth + 1) is { } nonZeroRight:
                return nonZeroRight;
            case SemanticExpression.Binary { Operator: "|" or "&" } binary
                when Boolean(binary.Left, definitions, depth + 1) is { } left
                    && Boolean(binary.Right, definitions, depth + 1) is { } right:
                return new SemanticExpression.Binary(binary.Operator == "|" ? "||" : "&&", left, right, Bool(evidence), evidence);
            // 按 lane 写入向量后只测试最低位（bit 0 = lane 0，如 `(DoubleToInt64Bits(insert(insert(0, 0, fcmgt(a, b)), 1, ...)) & 1) != 0`）：
            // 写非 0 lane 绝不影响 bit 0，写 lane 0 则 bit 0 完全等于被写入的比较掩码。
            case SemanticExpression.RuntimeIntrinsic { Name: "insert.compound_part", Arguments: [var container, var laneIndex, var inserted] }
                when SemanticConstants.TryInt64(laneIndex, out var lane) && lane >= 0
                    && Boolean(lane == 0 ? inserted : container, definitions, depth + 1) is { } insertedLaneBool:
                return insertedLaneBool;
            // ARM64 NEON 跨 lane 布尔规约：`uminv` 在所有 lane 掩码均为全 1 时返回非 0（逻辑与），
            // `umaxv` 在任意 lane 掩码非 0 时返回非 0（逻辑或）。
            case SemanticExpression.RuntimeIntrinsic { Name: "arm64.uminv" or "arm64.umaxv", Arguments: [var vector, ..] } reduce
                when ExtractVectorMaskLanes(vector, definitions, depth + 1) is { Count: >= 2 } lanes:
            {
                var op = reduce.Name == "arm64.uminv" ? "&&" : "||";
                var combined = lanes[0];
                for (var i = 1; i < lanes.Count; i++)
                {
                    combined = new SemanticExpression.Binary(op, combined, lanes[i], Bool(evidence), evidence);
                }

                return combined;
            }
            case SemanticExpression.RuntimeIntrinsic { Arguments: [var compared] } compare
                when Relation(compare.Name) is { } relation
                    && IsPureMaskOperand(compared):
                return new SemanticExpression.Binary(relation, compared, new SemanticExpression.Constant(0f, new TypeConstraint.Float(32, evidence), evidence), Bool(evidence), evidence);
            case SemanticExpression.RuntimeIntrinsic { Arguments: [var left2, var right2] } compare
                when Relation(compare.Name) is { } relation
                    && IsPureMaskOperand(left2)
                    && IsPureMaskOperand(right2):
                return new SemanticExpression.Binary(
                    relation,
                    DecodeFloatConstant(left2, right2.Type),
                    DecodeFloatConstant(right2, left2.Type),
                    Bool(evidence),
                    evidence);
            default:
                return null;
        }
    }

    /// <summary>
    /// 从 NEON 掩码向量表达式中按 lane 提取各标量布尔比较：
    /// 剥离 LLVM AArch64 规范的掩码收窄与符号扩展链（<c>xtn</c> / <c>shl #k</c> + <c>cmlt #0</c>），
    /// 并展开 <c>insert.compound_part</c> 构造链，要求每条 lane 均能还原为布尔条件且构成连续 [0..N-1] 槽位。
    /// </summary>
    private static List<SemanticExpression>? ExtractVectorMaskLanes(
        SemanticExpression vector,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        int depth)
    {
        if (depth > 24)
        {
            return null;
        }

        vector = PeelMaskCasts(vector);
        if (vector is SemanticExpression.Local local
            && definitions.TryGetValue(local.Id, out var defined))
        {
            return ExtractVectorMaskLanes(defined, definitions, depth + 1);
        }

        // `cmlt(shl(x, k), 0)` 是 AArch64 把 <N x i1> 掩码符号扩展为全 1 / 全 0 lane 的标准降层形。
        if (vector is SemanticExpression.RuntimeIntrinsic { Name: "arm64.cmlt", Arguments: [var shifted, var cmpZero] }
            && SemanticConstants.TryInt64(cmpZero, out var z) && z == 0)
        {
            var innerShifted = PeelMaskCasts(shifted);
            if (innerShifted is SemanticExpression.Local shiftLocal && definitions.TryGetValue(shiftLocal.Id, out var shiftDef))
            {
                innerShifted = PeelMaskCasts(shiftDef);
            }

            if (innerShifted is SemanticExpression.RuntimeIntrinsic { Name: "arm64.shl", Arguments: [var narrowed, _] })
            {
                return ExtractVectorMaskLanes(narrowed, definitions, depth + 1);
            }
        }

        if (vector is SemanticExpression.RuntimeIntrinsic { Name: "arm64.xtn", Arguments: [var wide] })
        {
            return ExtractVectorMaskLanes(wide, definitions, depth + 1);
        }

        var byLane = new SortedDictionary<int, SemanticExpression>();
        var cursor = vector;
        for (var step = 0; step < 16; step++)
        {
            cursor = PeelMaskCasts(cursor);
            if (cursor is SemanticExpression.Local curLocal && definitions.TryGetValue(curLocal.Id, out var curDef))
            {
                cursor = PeelMaskCasts(curDef);
            }

            if (cursor is not SemanticExpression.RuntimeIntrinsic
                {
                    Name: "insert.compound_part",
                    Arguments: [var prev, var laneIndexExpr, var laneValue]
                }
                || !SemanticConstants.TryInt64(laneIndexExpr, out var laneIndex)
                || laneIndex is < 0 or >= 16)
            {
                break;
            }

            if (!byLane.ContainsKey((int)laneIndex))
            {
                if (Boolean(laneValue, definitions, depth + 1) is not { } laneBool)
                {
                    return null;
                }

                byLane[(int)laneIndex] = laneBool;
            }

            cursor = prev;
        }

        if (byLane.Count < 2)
        {
            return null;
        }

        // 基底必须是零常量（0 / 0.0 / 0f）或 Default，并且填充的槽位是完整连续的 0..N-1。
        var isZeroSeed = cursor is SemanticExpression.RuntimeIntrinsic { Name: "Default" or "Uninitialized" }
            || cursor is SemanticExpression.Constant { Value: 0 or 0L or 0UL or 0f or 0d };
        if (!isZeroSeed)
        {
            return null;
        }

        var result = new List<SemanticExpression>(byLane.Count);
        for (var i = 0; i < byLane.Count; i++)
        {
            if (!byLane.TryGetValue(i, out var cond))
            {
                return null;
            }

            result.Add(cond);
        }

        return result;
    }

    private static bool IsPureMaskOperand(SemanticExpression expression) =>
        AsyncStateMachineGraph.IsSideEffectFree(expression)
        || expression is SemanticExpression.Call { Arguments.IsDefaultOrEmpty: true, Receiver: { } receiver } getter
            && (KnownPureCalls.IsPureValueGetter(getter) || InlinedAccessorPurity.IsPureLoad(getter))
            && IsPureMaskOperand(receiver);

    private static bool IsPureMaskSource(SemanticExpression expression) =>
        PeelMaskCasts(expression) switch
        {
            SemanticExpression.Local => true,
            SemanticExpression.Unary { Operator: "~", Operand: var inner } => IsPureMaskSource(inner),
            SemanticExpression.Binary { Operator: "|" or "&" } binary => IsPureMaskSource(binary.Left) && IsPureMaskSource(binary.Right),
            SemanticExpression.RuntimeIntrinsic { Name: "arm64.uminv" or "arm64.umaxv" or "arm64.cmlt" or "arm64.shl" or "arm64.xtn" or "insert.compound_part", Arguments: var args } =>
                args.All(IsPureMaskSource),
            SemanticExpression.RuntimeIntrinsic { Name: var name, Arguments: var args } when Relation(name) is not null =>
                args.All(IsPureMaskOperand),
            _ => IsPureMaskOperand(expression)
        };

    /// <summary>
    /// 按位取反的全 1 / 全 0 掩码（如 <c>~arm64.fcmeq(a, b)</c>）的 IEEE-754 NaN 精确逻辑取反：
    /// <c>!(a == b)</c> 严格等价于 <c>a != b</c>（对 NaN 同为真）；浮点有序比较（<c>&lt;</c> / <c>&lt;=</c> / <c>&gt;</c> / <c>&gt;=</c>）
    /// 保留 <c>!(...)</c> 以避免在 NaN 输入上反转语义。
    /// </summary>
    private static SemanticExpression NegateBoolean(SemanticExpression condition, EvidenceSet evidence) =>
        condition switch
        {
            SemanticExpression.Unary { Operator: "!", Operand: var inner } => inner,
            SemanticExpression.Binary { Operator: "==" } eq => eq with { Operator = "!=" },
            SemanticExpression.Binary { Operator: "!=" } ne => ne with { Operator = "==" },
            _ => new SemanticExpression.Unary("!", condition, Bool(evidence), evidence)
        };

    private static bool IsNumericZero(SemanticExpression expression) =>
        PeelMaskCasts(expression) switch
        {
            SemanticExpression.Constant { Value: 0 or 0L or 0U or 0UL or 0f or 0d } => true,
            SemanticExpression.RuntimeIntrinsic { Name: "load.compound_part", Arguments: [var container, _] } => IsNumericZero(container),
            _ => false
        };

    /// <summary>NEON 浮点比较里由常量池 / mov 传入的整数位型常数按对侧浮点宽度还原为 IEEE-754 浮点字面量。</summary>
    private static SemanticExpression DecodeFloatConstant(SemanticExpression operand, TypeConstraint peerType)
    {
        if (operand is not SemanticExpression.Constant constant
            || constant.Value is float or double
            || !SemanticConstants.TryInt64(constant.Value, out var raw))
        {
            return operand;
        }

        if (peerType is TypeConstraint.Float { Width: 32 })
        {
            var single = BitConverter.UInt32BitsToSingle(unchecked((uint)raw));
            if (float.IsFinite(single))
            {
                return constant with { Value = single, Type = new TypeConstraint.Float(32, constant.Evidence) };
            }
        }
        else if (peerType is TypeConstraint.Float { Width: 64 })
        {
            var wide = BitConverter.UInt64BitsToDouble(unchecked((ulong)raw));
            if (double.IsFinite(wide))
            {
                return constant with { Value = wide, Type = new TypeConstraint.Float(64, constant.Evidence) };
            }
        }

        return operand;
    }

    private static TypeConstraint.Integer Bool(EvidenceSet evidence) => new(1, Signedness.Unsigned, evidence);

    private static string? Relation(string name) => name switch
    {
        "arm64.fcmgt" => ">",
        "arm64.fcmge" => ">=",
        "arm64.fcmlt" => "<",
        "arm64.fcmle" => "<=",
        "arm64.fcmeq" => "==",
        _ => null
    };

    private static (string Operator, bool Unsigned, bool CompareZero)? IntegerVectorRelation(string name) => name switch
    {
        "arm64.cmhs" => (">=", true, false),
        "arm64.cmhi" => (">", true, false),
        "arm64.cmge" => (">=", false, false),
        "arm64.cmgt" => (">", false, false),
        "arm64.cmle" => ("<=", false, true),
        "arm64.cmlt" => ("<", false, true),
        "arm64.cmeq" => ("==", false, false),
        "arm64.cmtst" => ("&!=0", true, false),
        _ => null
    };

    private sealed record VectorInductionPlan(
        int LocalId,
        int ElementBytes,
        int LaneCount,
        SemanticStatement InitStatement,
        SemanticExpression[] InitLanes,
        SemanticStatement? StepTempStatement,
        int? StepTempLocalId,
        SemanticStatement UpdateStatement,
        SemanticExpression[] StepLanes,
        string StepOperator,
        SemanticExpression.Local[] ScalarLocals);

    /// <summary>
    /// 标量化 Clang 尾折叠向量循环（AArch64 LV）：
    /// <c>cmhs/cmhi/cmge/cmgt/cmeq/cmtst</c> → 零个或多个 <c>xtn/xtn2</c> 截窄 → <c>umov</c> 取第 k 条 lane → <c>(lane &amp; 1) == 0 / != 0</c>。
    /// 当比较的操作数是标量广播（<c>arm64.lane_splat</c>）、只读段常量向量（<c>.rodata</c> <c>load.compound</c>）或只用于这些比较的
    /// 向量归纳变量（初始为常量向量，每轮加/减常量步长向量）时，按 lane 标量化为普通整数归纳变量与逐条标量比较，
    /// 既消除 NEON 内建残留，也还原准确的按 lane 递增语义（避免 128 位向量加法退化成标量加法）。
    /// </summary>
    private static SemanticMethod ScalarizeIntegerCompareMasks(SemanticMethod method, IConstantMemoryReader? memory)
    {
        var hasIntCompare = method.Blocks
            .SelectMany(block => block.Statements)
            .SelectMany(SemanticExpressionWalk.All)
            .Any(expr => expr is SemanticExpression.RuntimeIntrinsic { Name: var name } && IntegerVectorRelation(name) is not null);
        if (!hasIntCompare)
        {
            return method;
        }

        var definitions = SemanticDefinitions.Collect(method);
        var writes = new Dictionary<int, List<(int BlockId, int Index, SemanticStatement.Assign Statement)>>();
        var maxLocal = -1;
        foreach (var block in method.Blocks)
        {
            for (var index = 0; index < block.Statements.Length; index++)
            {
                var statement = block.Statements[index];
                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target } assign)
                {
                    if (!writes.TryGetValue(target.Id, out var list))
                    {
                        writes[target.Id] = list = [];
                    }

                    list.Add((block.Id, index, assign));
                }

                foreach (var local in SemanticExpressionWalk.All(statement).OfType<SemanticExpression.Local>())
                {
                    if (local.Id > maxLocal)
                    {
                        maxLocal = local.Id;
                    }
                }
            }
        }

        var nextLocal = maxLocal + 1;

        // 1. 找出所有位 0 掩码测试：`(expr & 1) == 0` / `!= 0` 或裸 `expr & 1`，追穿 xtn/xtn2/load.compound_part 找到对应比较与 lane。
        var maskTests = new List<(SemanticExpression TargetExpr, bool Negate, SemanticExpression.RuntimeIntrinsic Compare, int Lane, int ElementBytes, int LaneCount)>();
        var compareExprs = new HashSet<SemanticExpression>(ReferenceEqualityComparer.Instance);
        var requiredInductions = new Dictionary<int, (int ElementBytes, int LaneCount, bool Unsigned)>();
        var usedIntermediates = new HashSet<int>();

        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            VisitForMaskTests(statement);
        }

        if (maskTests.Count == 0)
        {
            return method;
        }

        // 2. 为需要的向量归纳局部建标量化方案，并验证每个归纳局部除初始化、步进与上述已解析比较外没有任何其它用法。
        var inductionPlans = new Dictionary<int, VectorInductionPlan>();
        foreach (var (localId, (elemBytes, laneCount, unsigned)) in requiredInductions)
        {
            if (BuildInductionPlan(localId, elemBytes, laneCount, unsigned, writes, definitions, memory, ref nextLocal) is not { } plan)
            {
                continue;
            }

            if (InductionUsedOnlyByCompares(method, plan, compareExprs))
            {
                inductionPlans[localId] = plan;
            }
        }

        // 3. 把每个可解的掩码测试改写成精确的标量布尔比较。
        var exprReplacements = new Dictionary<SemanticExpression, SemanticExpression>(ReferenceEqualityComparer.Instance);
        var usedInductionIds = new HashSet<int>();
        foreach (var (targetExpr, negate, compare, lane, elemBytes, laneCount) in maskTests)
        {
            if (IntegerVectorRelation(compare.Name) is not var (op, unsigned, compareZero))
            {
                continue;
            }

            var elemType = new TypeConstraint.Integer(elemBytes * 8, unsigned ? Signedness.Unsigned : Signedness.Signed, compare.Evidence);
            var touched = new List<int>();
            SemanticExpression? condition = null;
            if (compare.Arguments.Length == 1 && (compareZero || op is ">=" or ">" or "=="))
            {
                if (EvaluateVectorLane(compare.Arguments[0], lane, elemBytes, laneCount, elemType, definitions, memory, inductionPlans, touched) is { } lhs)
                {
                    var zero = new SemanticExpression.Constant(0L, elemType, compare.Evidence);
                    condition = new SemanticExpression.Binary(op, CastLane(lhs, elemType), zero, Bool(compare.Evidence), compare.Evidence);
                }
            }
            else if (compare.Arguments.Length >= 2)
            {
                if (EvaluateVectorLane(compare.Arguments[0], lane, elemBytes, laneCount, elemType, definitions, memory, inductionPlans, touched) is { } lhs
                    && EvaluateVectorLane(compare.Arguments[1], lane, elemBytes, laneCount, elemType, definitions, memory, inductionPlans, touched) is { } rhs)
                {
                    if (op == "&!=0")
                    {
                        var masked = new SemanticExpression.Binary("&", CastLane(lhs, elemType), CastLane(rhs, elemType), elemType, compare.Evidence);
                        condition = new SemanticExpression.Binary("!=", masked, new SemanticExpression.Constant(0L, elemType, compare.Evidence), Bool(compare.Evidence), compare.Evidence);
                    }
                    else
                    {
                        condition = new SemanticExpression.Binary(op, CastLane(lhs, elemType), CastLane(rhs, elemType), Bool(compare.Evidence), compare.Evidence);
                    }
                }
            }

            if (condition is null)
            {
                continue;
            }

            if (negate)
            {
                condition = NegateCondition(condition);
            }

            exprReplacements[targetExpr] = condition;
            usedInductionIds.UnionWith(touched);
        }

        if (exprReplacements.Count == 0)
        {
            return method;
        }

        // 4. 应用归纳变量拆分与条件改写。
        var statementReplacements = new Dictionary<SemanticStatement, ImmutableArray<SemanticStatement>>(ReferenceEqualityComparer.Instance);
        foreach (var id in usedInductionIds)
        {
            var plan = inductionPlans[id];
            statementReplacements[plan.InitStatement] =
            [
                .. Enumerable.Range(0, plan.LaneCount).Select(i => (SemanticStatement)new SemanticStatement.Assign(
                    plan.ScalarLocals[i],
                    plan.InitLanes[i],
                    plan.InitStatement.Evidence))
            ];
            if (plan.StepTempStatement is not null)
            {
                statementReplacements[plan.StepTempStatement] = [];
            }

            statementReplacements[plan.UpdateStatement] =
            [
                .. Enumerable.Range(0, plan.LaneCount).Select(i => (SemanticStatement)new SemanticStatement.Assign(
                    plan.ScalarLocals[i],
                    new SemanticExpression.Binary(plan.StepOperator, plan.ScalarLocals[i], plan.StepLanes[i], plan.ScalarLocals[i].Type, plan.UpdateStatement.Evidence),
                    plan.UpdateStatement.Evidence))
            ];
        }

        var rewrittenBlocks = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            var changed = false;
            foreach (var statement in block.Statements)
            {
                if (statementReplacements.TryGetValue(statement, out var replaced))
                {
                    changed = true;
                    statements.AddRange(replaced);
                    continue;
                }

                var mapped = SemanticExpressionRewrite.Statement(statement, expr =>
                    exprReplacements.TryGetValue(expr, out var next) ? next : expr);
                changed |= !ReferenceEquals(mapped, statement);
                statements.Add(mapped);
            }

            if (changed)
            {
                rewrittenBlocks[block.Id] = block with { Statements = statements.ToImmutable() };
            }
        }

        var result = rewrittenBlocks.Count == 0 ? method : SemanticReachability.KeepReachable(method, rewrittenBlocks);
        // 标量化后，原向量比较 / 截窄 / 广播 / 常量池宽读的局部不再有任何读者；直接清掉只写不读且无副作用的纯向量定义。
        return DropDeadVectorTemps(result);

        static SemanticMethod DropDeadVectorTemps(SemanticMethod current)
        {
            for (var round = 0; round < 6; round++)
            {
                var readIds = new HashSet<int>();
                foreach (var stmt in current.Blocks.SelectMany(block => block.Statements))
                {
                    var rhs = stmt is SemanticStatement.Assign { Target: SemanticExpression.Local } assign
                        ? SemanticExpressionWalk.All(assign.Value)
                        : SemanticExpressionWalk.All(stmt);
                    foreach (var local in rhs.OfType<SemanticExpression.Local>())
                    {
                        readIds.Add(local.Id);
                    }
                }

                var cleaned = new Dictionary<int, SemanticBlock>();
                foreach (var block in current.Blocks)
                {
                    var kept = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
                    var changed = false;
                    foreach (var stmt in block.Statements)
                    {
                        if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value }
                            && !readIds.Contains(target.Id)
                            && IsPureVectorTemp(value))
                        {
                            changed = true;
                            continue;
                        }

                        kept.Add(stmt);
                    }

                    if (changed)
                    {
                        cleaned[block.Id] = block with { Statements = kept.ToImmutable() };
                    }
                }

                if (cleaned.Count == 0)
                {
                    return current;
                }

                current = SemanticReachability.KeepReachable(current, cleaned);
            }

            return current;
        }

        static bool IsPureVectorTemp(SemanticExpression value) =>
            value switch
            {
                SemanticExpression.Local or SemanticExpression.Constant => true,
                SemanticExpression.RuntimeIntrinsic { Name: "arm64.lane_splat" or "arm64.dup" or "arm64.xtn" or "arm64.xtn2" or "load.compound_part" or "insert.compound_part" } intrinsic =>
                    intrinsic.Arguments.All(IsPureVectorTemp),
                SemanticExpression.RuntimeIntrinsic { Name: var name } cmp when IntegerVectorRelation(name) is not null =>
                    cmp.Arguments.All(IsPureVectorTemp),
                SemanticExpression.Binary { Operator: "+" or "-", Left: var l, Right: var r } =>
                    IsPureVectorTemp(l) && IsPureVectorTemp(r),
                SemanticExpression.RuntimeIntrinsic { Name: "load.compound" or "load.unknown" } load =>
                    TryConstantAddress(load, out _),
                _ => false
            };

        void VisitForMaskTests(SemanticStatement statement)
        {
            foreach (var root in SemanticExpressionWalk.Roots(statement))
            {
                ScanExpr(root);
            }
        }

        void ScanExpr(SemanticExpression expression)
        {
            if (expression is SemanticExpression.Binary { Operator: "==" or "!=", Left: var left, Right: var right } cmp
                && MaskedBit(left) is { } masked
                && SemanticConstants.TryInt64(right, out var zero) && zero == 0
                && TryTraceCompareLane(masked, 0, definitions, out var foundCompare, out var lane, out var elemBytes, out var laneCount))
            {
                maskTests.Add((cmp, cmp.Operator == "==", foundCompare, lane, elemBytes, laneCount));
                compareExprs.Add(foundCompare);
                NoteOperandInductions(foundCompare, elemBytes, laneCount);
                return;
            }

            if (MaskedBit(expression) is { } bareMasked
                && TryTraceCompareLane(bareMasked, 0, definitions, out var bareCompare, out var bareLane, out var bareElem, out var bareCount))
            {
                maskTests.Add((expression, false, bareCompare, bareLane, bareElem, bareCount));
                compareExprs.Add(bareCompare);
                NoteOperandInductions(bareCompare, bareElem, bareCount);
                return;
            }

            foreach (var child in SemanticExpressionWalk.Children(expression))
            {
                ScanExpr(child);
            }
        }

        void NoteOperandInductions(SemanticExpression.RuntimeIntrinsic compare, int elemBytes, int laneCount)
        {
            if (IntegerVectorRelation(compare.Name) is not var (_, unsigned, _))
            {
                return;
            }

            foreach (var arg in compare.Arguments)
            {
                var candidate = arg switch
                {
                    SemanticExpression.Local direct => direct,
                    SemanticExpression.RuntimeIntrinsic { Name: "load.compound_part", Arguments: [SemanticExpression.Local packed, _] } => packed,
                    _ => null
                };
                if (candidate is not null
                    && writes.TryGetValue(candidate.Id, out var list)
                    && list.Count == 2)
                {
                    requiredInductions.TryAdd(candidate.Id, (elemBytes, laneCount, unsigned));
                }
            }
        }
    }

    private static bool TryTraceCompareLane(
        SemanticExpression expression,
        int lane,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression.RuntimeIntrinsic compare,
        out int resolvedLane,
        out int elementBytes,
        out int laneCount,
        int depth = 0)
    {
        compare = null!;
        resolvedLane = 0;
        elementBytes = 0;
        laneCount = 0;
        if (depth > 12)
        {
            return false;
        }

        switch (expression)
        {
            case SemanticExpression.Unary { Operator: "truncate" or "zero_extend" or "sign_extend" or "int_convert" or "uint_convert" } cast:
                return TryTraceCompareLane(cast.Operand, lane, definitions, out compare, out resolvedLane, out elementBytes, out laneCount, depth + 1);

            case SemanticExpression.Local local when definitions.TryGetValue(local.Id, out var defined):
                return TryTraceCompareLane(defined, lane, definitions, out compare, out resolvedLane, out elementBytes, out laneCount, depth + 1);

            case SemanticExpression.RuntimeIntrinsic { Name: "load.compound_part", Arguments: [var vector, var laneArg] }
                when lane == 0 && SemanticConstants.TryInt64(laneArg, out var extracted) && extracted is >= 0 and < 16:
                return TryTraceCompareLane(vector, (int)extracted, definitions, out compare, out resolvedLane, out elementBytes, out laneCount, depth + 1);

            // 按 lane 拆降后的向量比较（`insert.compound_part(insert.compound_part(0.0, 0, arm64.cmhs(a, v[0])), 1, arm64.cmhs(a, v[1]))`）：
            // 先沿整条 insert 链量出总 lane 数，再找出写入当前 lane 的那一条标量比较，避免步进到内层 insert 时丢掉外层 lane 数。
            case SemanticExpression.RuntimeIntrinsic { Name: "insert.compound_part" } insertRoot:
            {
                SemanticExpression? matchedVal = null;
                var maxLane = -1;
                SemanticExpression cur = insertRoot;
                while (cur is SemanticExpression.RuntimeIntrinsic { Name: "insert.compound_part", Arguments: [var prev, var laneArg, var laneVal] })
                {
                    if (!SemanticConstants.TryInt64(laneArg, out var insertedLane) || insertedLane < 0 || insertedLane >= 16)
                    {
                        break;
                    }

                    if ((int)insertedLane > maxLane)
                    {
                        maxLane = (int)insertedLane;
                    }

                    if (matchedVal is null && (int)insertedLane == lane)
                    {
                        matchedVal = laneVal;
                    }

                    cur = prev;
                }

                if (matchedVal is null)
                {
                    return TryTraceCompareLane(cur, lane, definitions, out compare, out resolvedLane, out elementBytes, out laneCount, depth + 1);
                }

                if (matchedVal is SemanticExpression.RuntimeIntrinsic { Name: var scalarName } scalarCmp
                    && IntegerVectorRelation(scalarName) is not null)
                {
                    var count = maxLane + 1;
                    var elem = scalarCmp.Type switch
                    {
                        TypeConstraint.Integer { Width: 8 } => 1,
                        TypeConstraint.Integer { Width: 16 } => 2,
                        TypeConstraint.Integer { Width: 32 } => 4,
                        TypeConstraint.Integer { Width: 64 } => 8,
                        _ => count == 2 ? 8 : count == 4 ? 4 : 0
                    };
                    if (VectorFormatEvidence.Read(scalarCmp.Evidence) is var (evElem, evCount)
                        && evElem is 1 or 2 or 4 or 8 && evCount >= 2)
                    {
                        elem = evElem;
                        count = Math.Max(count, evCount);
                    }

                    if (elem is 1 or 2 or 4 or 8 && count >= 2 && lane >= 0 && lane < count)
                    {
                        compare = scalarCmp;
                        resolvedLane = lane;
                        elementBytes = elem;
                        laneCount = count;
                        return true;
                    }
                }

                return TryTraceCompareLane(matchedVal, 0, definitions, out compare, out resolvedLane, out elementBytes, out laneCount, depth + 1);
            }

            case SemanticExpression.RuntimeIntrinsic { Name: "arm64.xtn", Arguments: [var narrowed] } xtn:
            {
                if (VectorFormatEvidence.Read(xtn.Evidence) is var (_, count) && lane >= count)
                {
                    return false;
                }

                return TryTraceCompareLane(narrowed, lane, definitions, out compare, out resolvedLane, out elementBytes, out laneCount, depth + 1);
            }

            case SemanticExpression.RuntimeIntrinsic { Name: "arm64.xtn2", Arguments.Length: >= 1 } xtn2:
            {
                // ARM64 xtn2 永远写 128 位 Q 寄存器的高 64 位（4s -> 高 2 路，8h -> 高 4 路，16b -> 高 8 路），每半正好 8 / elem 路。
                var half = VectorFormatEvidence.Read(xtn2.Evidence) is var (elem, _) && elem is 1 or 2 or 4 ? 8 / elem : 2;
                if (lane >= half && lane < half * 2)
                {
                    return TryTraceCompareLane(xtn2.Arguments[^1], lane - half, definitions, out compare, out resolvedLane, out elementBytes, out laneCount, depth + 1);
                }

                if (lane < half && xtn2.Arguments.Length >= 2)
                {
                    return TryTraceCompareLane(xtn2.Arguments[0], lane, definitions, out compare, out resolvedLane, out elementBytes, out laneCount, depth + 1);
                }

                return false;
            }

            case SemanticExpression.RuntimeIntrinsic { Name: var name } cmp
                when IntegerVectorRelation(name) is not null:
            {
                if (VectorFormatEvidence.Read(cmp.Evidence) is not var (elem, count)
                    || elem is not (1 or 2 or 4 or 8)
                    || lane < 0
                    || lane >= count)
                {
                    return false;
                }

                compare = cmp;
                resolvedLane = lane;
                elementBytes = elem;
                laneCount = count;
                return true;
            }

            default:
                return false;
        }
    }

    private static VectorInductionPlan? BuildInductionPlan(
        int localId,
        int elementBytes,
        int laneCount,
        bool unsigned,
        Dictionary<int, List<(int BlockId, int Index, SemanticStatement.Assign Statement)>> writes,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IConstantMemoryReader? memory,
        ref int nextLocal)
    {
        if (!writes.TryGetValue(localId, out var list) || list.Count != 2)
        {
            return null;
        }

        var elemType = new TypeConstraint.Integer(elementBytes * 8, unsigned ? Signedness.Unsigned : Signedness.Signed, list[0].Statement.Evidence);
        for (var initIdx = 0; initIdx < 2; initIdx++)
        {
            var initWrite = list[initIdx].Statement;
            var updateWrite = list[1 - initIdx].Statement;
            if (ExtractStaticVectorLanes(initWrite.Value, elementBytes, laneCount, elemType, definitions, memory) is not { } initLanes)
            {
                continue;
            }

            SemanticStatement? stepTempStmt = null;
            int? stepTempId = null;
            var updateRhs = updateWrite.Value;
            if (updateRhs is SemanticExpression.Local tempLocal
                && writes.TryGetValue(tempLocal.Id, out var tempWrites)
                && tempWrites.Count == 1)
            {
                stepTempStmt = tempWrites[0].Statement;
                stepTempId = tempLocal.Id;
                updateRhs = tempWrites[0].Statement.Value;
            }

            string stepOp;
            SemanticExpression[]? stepLanes = null;
            if (updateRhs is SemanticExpression.Binary { Operator: ("+" or "-") and var binOp, Left: var left, Right: var right })
            {
                stepOp = binOp;
                SemanticExpression? stepExpr = null;
                if (left is SemanticExpression.Local leftLoc && leftLoc.Id == localId)
                {
                    stepExpr = right;
                }
                else if (stepOp == "+" && right is SemanticExpression.Local rightLoc && rightLoc.Id == localId)
                {
                    stepExpr = left;
                }

                if (stepExpr is not null)
                {
                    stepLanes = ExtractStaticVectorLanes(stepExpr, elementBytes, laneCount, elemType, definitions, memory);
                }
            }
            else if (TryExtractPackedInductionStep(updateRhs, localId, laneCount, elemType, definitions, out var packedOp, out var packedSteps))
            {
                stepOp = packedOp;
                stepLanes = packedSteps;
            }
            else
            {
                continue;
            }

            if (stepLanes is null)
            {
                continue;
            }

            var scalarLocals = new SemanticExpression.Local[laneCount];
            for (var i = 0; i < laneCount; i++)
            {
                scalarLocals[i] = new SemanticExpression.Local(nextLocal++, null, elemType, initWrite.Evidence);
            }

            return new VectorInductionPlan(
                localId,
                elementBytes,
                laneCount,
                initWrite,
                initLanes,
                stepTempStmt,
                stepTempId,
                updateWrite,
                stepLanes,
                stepOp,
                scalarLocals);
        }

        return null;
    }

    /// <summary>
    /// 按 lane 拆降的向量步进（<c>add v.2d, vStep.2d, v.2d</c> 降为 <c>insert.compound_part(..., i, step_i ± load.compound_part(v, i))</c>）：
    /// 每一路都是同一归纳变量对应 lane 加/减常量或单定义标量步长时，抽出统一运算符与各路步长。
    /// </summary>
    private static bool TryExtractPackedInductionStep(
        SemanticExpression expression,
        int localId,
        int laneCount,
        TypeConstraint.Integer elemType,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out string stepOp,
        out SemanticExpression[] stepLanes)
    {
        stepOp = "+";
        stepLanes = null!;
        if (expression is not SemanticExpression.RuntimeIntrinsic { Name: "insert.compound_part" })
        {
            return false;
        }

        var inserted = new Dictionary<int, SemanticExpression>();
        var current = expression;
        while (current is SemanticExpression.RuntimeIntrinsic { Name: "insert.compound_part", Arguments: [var inner, var laneArg, var laneVal] })
        {
            if (!SemanticConstants.TryInt64(laneArg, out var lane) || lane < 0 || lane >= laneCount)
            {
                return false;
            }

            inserted.TryAdd((int)lane, laneVal);
            current = inner;
        }

        if (inserted.Count != laneCount)
        {
            return false;
        }

        string? commonOp = null;
        var steps = new SemanticExpression[laneCount];
        for (var i = 0; i < laneCount; i++)
        {
            if (inserted[i] is not SemanticExpression.Binary { Operator: ("+" or "-") and var op, Left: var left, Right: var right })
            {
                return false;
            }

            if (commonOp is null)
            {
                commonOp = op;
            }
            else if (commonOp != op)
            {
                return false;
            }

            SemanticExpression? stepOperand = null;
            if (IsLocalLaneRead(left, localId, i))
            {
                stepOperand = right;
            }
            else if (op == "+" && IsLocalLaneRead(right, localId, i))
            {
                stepOperand = left;
            }

            if (stepOperand is null)
            {
                return false;
            }

            var resolved = SemanticDefinitions.Deref(stepOperand, definitions);
            if (resolved is not SemanticExpression.Constant && !AsyncStateMachineGraph.IsSideEffectFree(resolved))
            {
                return false;
            }

            steps[i] = CastLane(resolved, elemType);
        }

        stepOp = commonOp!;
        stepLanes = steps;
        return true;

        static bool IsLocalLaneRead(SemanticExpression node, int targetLocalId, int expectedLane) =>
            node is SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.compound_part",
                Arguments: [SemanticExpression.Local loc, var idx]
            }
            && loc.Id == targetLocalId
            && SemanticConstants.TryInt64(idx, out var lane)
            && lane == expectedLane;
    }

    private static bool InductionUsedOnlyByCompares(
        SemanticMethod method,
        VectorInductionPlan plan,
        HashSet<SemanticExpression> compareExprs)
    {
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (ReferenceEquals(statement, plan.InitStatement)
                || ReferenceEquals(statement, plan.UpdateStatement)
                || ReferenceEquals(statement, plan.StepTempStatement))
            {
                continue;
            }

            foreach (var root in SemanticExpressionWalk.Roots(statement))
            {
                if (MentionsOutsideCompares(root))
                {
                    return false;
                }
            }
        }

        return true;

        bool MentionsOutsideCompares(SemanticExpression expr)
        {
            if (compareExprs.Contains(expr))
            {
                return false;
            }

            if (expr is SemanticExpression.Local local && (local.Id == plan.LocalId || plan.StepTempLocalId == local.Id))
            {
                return true;
            }

            foreach (var child in SemanticExpressionWalk.Children(expr))
            {
                if (MentionsOutsideCompares(child))
                {
                    return true;
                }
            }

            return false;
        }
    }

    private static SemanticExpression[]? ExtractStaticVectorLanes(
        SemanticExpression expression,
        int elementBytes,
        int laneCount,
        TypeConstraint.Integer elemType,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IConstantMemoryReader? memory,
        int depth = 0)
    {
        if (depth > 8)
        {
            return null;
        }

        if (expression is SemanticExpression.Local local && definitions.TryGetValue(local.Id, out var defined))
        {
            return ExtractStaticVectorLanes(defined, elementBytes, laneCount, elemType, definitions, memory, depth + 1);
        }

        if (expression is SemanticExpression.RuntimeIntrinsic { Name: "arm64.lane_splat" or "arm64.dup", Arguments: [var splatted] })
        {
            var lanes = new SemanticExpression[laneCount];
            Array.Fill(lanes, CastLane(splatted, elemType));
            return lanes;
        }

        if (memory is not null
            && expression is SemanticExpression.RuntimeIntrinsic { Name: "load.compound" or "load.unknown", Arguments.Length: 1 or 2 } load
            && TryConstantAddress(load, out var address)
            && memory.TryRead(address, elementBytes * laneCount, out var raw)
            && raw.Length >= elementBytes * laneCount)
        {
            var lanes = new SemanticExpression[laneCount];
            for (var i = 0; i < laneCount; i++)
            {
                ulong bits = 0;
                for (var b = 0; b < elementBytes; b++)
                {
                    bits |= (ulong)raw[i * elementBytes + b] << (b * 8);
                }

                object value = elemType.Signedness == Signedness.Unsigned
                    ? (object)bits
                    : elementBytes switch
                    {
                        1 => (long)(sbyte)bits,
                        2 => (long)(short)bits,
                        4 => (long)(int)bits,
                        _ => unchecked((long)bits)
                    };
                lanes[i] = new SemanticExpression.Constant(value, elemType, load.Evidence);
            }

            return lanes;
        }

        return null;
    }

    private static bool TryConstantAddress(SemanticExpression.RuntimeIntrinsic load, out ulong address)
    {
        address = 0;
        if (!SemanticConstants.TryInt64(load.Arguments[0], out var baseVal))
        {
            return false;
        }

        long disp = 0;
        if (load.Arguments.Length == 2 && !SemanticConstants.TryInt64(load.Arguments[1], out disp))
        {
            return false;
        }

        var combined = unchecked((ulong)baseVal + (ulong)disp);
        if (combined == 0)
        {
            return false;
        }

        address = combined;
        return true;
    }

    private static SemanticExpression? EvaluateVectorLane(
        SemanticExpression expression,
        int lane,
        int elementBytes,
        int laneCount,
        TypeConstraint.Integer elemType,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IConstantMemoryReader? memory,
        Dictionary<int, VectorInductionPlan> inductionPlans,
        List<int> usedInductions,
        int depth = 0)
    {
        if (depth > 8)
        {
            return null;
        }

        if (expression is SemanticExpression.RuntimeIntrinsic { Name: "load.compound_part", Arguments: [var packedVector, var laneArg] }
            && SemanticConstants.TryInt64(laneArg, out var extractedLane)
            && extractedLane >= 0)
        {
            return EvaluateVectorLane(packedVector, (int)extractedLane, elementBytes, laneCount, elemType, definitions, memory, inductionPlans, usedInductions, depth + 1);
        }

        if (expression is SemanticExpression.Local local)
        {
            if (inductionPlans.TryGetValue(local.Id, out var plan) && lane < plan.ScalarLocals.Length)
            {
                usedInductions.Add(local.Id);
                return plan.ScalarLocals[lane];
            }

            if (definitions.TryGetValue(local.Id, out var defined))
            {
                if (EvaluateVectorLane(defined, lane, elementBytes, laneCount, elemType, definitions, memory, inductionPlans, usedInductions, depth + 1) is { } evaluated)
                {
                    return evaluated;
                }
            }

            // 已按 lane 展开的标量比较（`arm64.cmhs(num3:i64, load.compound_part(num4, 0))`）里，另一操作数是普通标量局部（如 `length - 1`）。
            if (local.Type is TypeConstraint.Integer { Width: var bits } && bits == elementBytes * 8)
            {
                return local;
            }

            return null;
        }

        if (ExtractStaticVectorLanes(expression, elementBytes, laneCount, elemType, definitions, memory, depth) is { } staticLanes
            && lane < staticLanes.Length)
        {
            return staticLanes[lane];
        }

        // 标量常量 / 纯标量整数算术表达式（按 lane 展开后的比较操作数）。
        if (expression.Type is TypeConstraint.Integer { Width: var exprBits } && exprBits == elementBytes * 8
            && AsyncStateMachineGraph.IsSideEffectFree(expression))
        {
            return expression;
        }

        return null;
    }

    private static SemanticExpression CastLane(SemanticExpression value, TypeConstraint.Integer targetType)
    {
        if (value is SemanticExpression.Constant constant && SemanticConstants.TryInt64(constant, out var raw))
        {
            return constant with { Value = targetType.Signedness == Signedness.Unsigned ? (object)unchecked((ulong)raw) : raw, Type = targetType };
        }

        return value.Type is TypeConstraint.Integer existing
            && existing.Width == targetType.Width
            && existing.Signedness == targetType.Signedness
                ? value
                : new SemanticExpression.Unary("cast", value, targetType, value.Evidence);
    }

    private static SemanticExpression NegateCondition(SemanticExpression condition) => condition switch
    {
        SemanticExpression.Binary { Operator: ">=" } b => b with { Operator = "<" },
        SemanticExpression.Binary { Operator: ">" } b => b with { Operator = "<=" },
        SemanticExpression.Binary { Operator: "<=" } b => b with { Operator = ">" },
        SemanticExpression.Binary { Operator: "<" } b => b with { Operator = ">=" },
        SemanticExpression.Binary { Operator: "==" } b => b with { Operator = "!=" },
        SemanticExpression.Binary { Operator: "!=" } b => b with { Operator = "==" },
        _ => new SemanticExpression.Unary("!", condition, condition.Type, condition.Evidence)
    };
}
