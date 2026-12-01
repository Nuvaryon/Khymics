using System.Collections.Immutable;
using System.Numerics;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public sealed record RegisterValueFieldShiftFoldingResult(SemanticMethod Method, int Folded);

/// <summary>
/// 不超过 16 字节的值类型按值装在通用寄存器里时，前 8 字节就是那颗寄存器的值。
/// 源码读它的一个字段，机器码是 <c>lsr x8, x0, #32</c>（或 <c>asr</c>）：右移 8k 位之后
/// 恰好只剩偏移 k 处那个字段（k + 字段宽 = 8）。这时 <c>v &gt;&gt; 8k</c> 就是 <c>v.field</c>。
/// 字段不在边界上、或移位后还混着别的字段（k + 宽 ≠ 8），保持不动。
///
/// 同理，标量 <c>fneg s0</c> 只读 s 寄存器的最低 lane：结果是 32 位 float、操作数却是整颗
/// HFA 值（首字段是 float，Vector3 之类）时，取反的是它的首分量 <c>-v.x</c>。
/// </summary>
public static class RegisterValueFieldShiftFolding
{
    /// <summary><c>v &amp; 0xFFFFFFFF00000000</c>：只留高半的 v。</summary>
    private static bool IsHighHalf(SemanticExpression expression, out SemanticExpression? value)
    {
        value = null;
        if (expression is not SemanticExpression.Binary { Operator: "&", Left: var left, Right: var right })
        {
            return false;
        }

        if (SemanticConstants.TryInt64(left, out var leftMask) && unchecked((ulong)leftMask) == 0xFFFFFFFF00000000UL)
        {
            value = right;
            return true;
        }

        if (SemanticConstants.TryInt64(right, out var rightMask) && unchecked((ulong)rightMask) == 0xFFFFFFFF00000000UL)
        {
            value = left;
            return true;
        }

        return false;
    }

    /// <summary>≤8 字节的值类型上偏移 4 处那个正好 4 字节的整数字段。</summary>
    private static SemanticExpression.Field? HighField(SemanticExpression value, IInstanceFieldLookup lookup, TypeKey context) =>
        value.Type is TypeConstraint.ManagedValue { Type: var owner }
        && lookup.IsValueType(owner, context) == true
        && lookup.UnboxedInstanceSize(owner, context) == 8
        && lookup.FindInstanceField(owner, 4, context) is { Type: TypeConstraint.Integer { Width: 32 } } field
            ? new SemanticExpression.Field(field.Key, value, false, field.Type, value.Evidence)
            : null;

    public static RegisterValueFieldShiftFoldingResult Apply(SemanticMethod method, IInstanceFieldLookup? lookup)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (lookup is null)
        {
            return new RegisterValueFieldShiftFoldingResult(method, 0);
        }

        var context = method.Method.DeclaringType;
        var definitions = SemanticDefinitions.Collect(method);
        var retypedLocals = new Dictionary<int, TypeConstraint.ManagedValue>();
        var folded = 0;
        var result = SemanticExpressionMap.Map(method, expression =>
        {
            // 局部节点上的类型可能还是旧的 f32，按它唯一那次赋值的值看是不是整颗值。
            if (expression is SemanticExpression.Unary
                {
                    Operator: "-" or "-f",
                    Type: TypeConstraint.Float { Width: 32 or 64 }
                } negated
                && (negated.Operand is SemanticExpression.Local local && definitions.TryGetValue(local.Id, out var defined)
                        ? defined.Type
                        : negated.Operand.Type) is TypeConstraint.ManagedValue { Type: var hfa }
                && lookup.IsValueType(hfa, context) == true
                && lookup.FindInstanceField(hfa, 0, context) is { Type: TypeConstraint.Float { Width: 32 } } lane)
            {
                folded++;
                return negated with
                {
                    Operand = new SemanticExpression.Field(lane.Key, negated.Operand, false, lane.Type, negated.Evidence),
                    Type = lane.Type
                };
            }

            // 对 ≤8 字节含偏移 0 布尔字段的结构体直接做逻辑非（如 `!await task.SuppressCancellationThrow()` 返回 ValueTuple<bool, ...>）：
            // ARM64 对单字节 bool 首字段直接做 `eor w0, w0, #1` / `cbz`，等价于 `!v.field0`。
            if (expression is SemanticExpression.Unary { Operator: "!" } logicalNot
                && WholeValueView(PeelIntegerConversion(logicalNot.Operand), definitions, retypedLocals, lookup, context) is { Type: TypeConstraint.ManagedValue { Type: var notOwner } } notWhole
                && LeadingBoolField(notOwner, lookup, context) is { } notHead)
            {
                folded++;
                return logicalNot with
                {
                    Operand = AccessField(notWhole, notOwner, notHead, logicalNot.Evidence)
                };
            }

            // `scvtf s0, w0` / `ucvtf s0, w0`：把 ≤8 字节结构体低 32 位整数字段直接转 float/double（如 `ValueTuple<int, int>` 的首字段）。
            if (expression is SemanticExpression.Unary { Operator: "float_convert", Type: TypeConstraint.Float { Width: 32 or 64 } } floatConv
                && WholeValueView(PeelIntegerConversion(floatConv.Operand), definitions, retypedLocals, lookup, context) is { Type: TypeConstraint.ManagedValue { Type: var fcOwner } } fcWhole
                && !FactDbSemanticAdapters.IsPrimitiveValueType(fcOwner)
                && lookup.IsValueType(fcOwner, context) == true
                && lookup.UnboxedInstanceSize(fcOwner, context) is > 0 and <= 8
                && !(lookup.ValueTypeInstanceFields(fcOwner, context) is { } fcFields && ValueImageDecoding.IsEnumLayout(fcFields))
                && lookup.FindInstanceField(fcOwner, 0, context) is { Type: TypeConstraint.Integer { Width: 32 } } fcHead)
            {
                folded++;
                return floatConv with
                {
                    Operand = AccessField(fcWhole, fcOwner, fcHead, floatConv.Evidence)
                };
            }

            // 9–16 字节的非 HFA 值类型走两个通用寄存器（AAPCS64 C.12，x0:x1）：第 k 个寄存器字右移 8j 位，
            // 剩下的是偏移 8k + j 处那个字段（j + 字段宽 = 8）。`KeyValuePair<Vector3, int>` 的 Value 在 12：`lane(v, 1) >> 32`。
            if (expression is SemanticExpression.Binary { Operator: ">>u" or ">>" } laneShift
                && RegisterLanes.TryLoadLane(laneShift.Left, out var aggregate, out var word)
                && aggregate.Type is TypeConstraint.ManagedValue { Type: var pair }
                && SemanticConstants.TryInt64(laneShift.Right, out var laneBits)
                && laneBits > 0
                && laneBits % 8 == 0
                && laneBits < 64
                && lookup.IsValueType(pair, context) == true
                && lookup.UnboxedInstanceSize(pair, context) is > 8 and <= 16
                && lookup.FindInstanceField(pair, (word * RegisterLanes.LaneBytes) + (laneBits / 8), context) is { } laneField
                && FieldBytes(laneField.Type, lookup, context) is { } laneWidth
                && (laneBits / 8) + laneWidth == RegisterLanes.LaneBytes)
            {
                folded++;
                return PreserveShiftSignedness(
                    AccessField(aggregate, pair, laneField, laneShift.Evidence),
                    laneShift.Operator,
                    laneField.Type,
                    laneShift.Type,
                    laneShift.Evidence);
            }

            // `v & b`，b 只能是 0 / 1（比较、cset 出来的 bool）：AND 之后只剩第 0 位，就是 v 偏移 0 处那个单字节字段
            // （CharacterStats.RecoverResource：`(bool, int) r = Add…(); if (r.Item1 && r.Item2 != 0)` 编成 `w0 & (x0 >> 32 != 0)`）。
            if (expression is SemanticExpression.Binary { Operator: "&" } boolMasked
                && (IsZeroOrOne(boolMasked.Right, definitions) ? (boolMasked.Left, true) : IsZeroOrOne(boolMasked.Left, definitions) ? (boolMasked.Right, false) : default)
                    is ({ } packedValue, var packedOnLeft)
                && WholeValueView(PeelIntegerConversion(packedValue), definitions, retypedLocals, lookup, context) is { Type: TypeConstraint.ManagedValue { Type: var small } } packedWhole
                && lookup.IsValueType(small, context) == true
                && lookup.UnboxedInstanceSize(small, context) is <= 8
                && lookup.FindInstanceField(small, 0, context) is { Type: TypeConstraint.Integer { Width: 1 or 8 } } head)
            {
                folded++;
                var headField = AccessField(packedWhole, small, head, boolMasked.Evidence);
                return packedOnLeft ? boolMasked with { Left = headField } : boolMasked with { Right = headField };
            }

            // ≤8 字节的值装在一个寄存器里，按掩码取中间的字段：`(color >> 8) & 0xFFFFFF & 255` 是 color.g
            // （Color32.Lerp 内联之后逐通道读）。所有掩码合起来正好是偏移 j 处那个字段的宽度。
            if (expression is SemanticExpression.Binary { Operator: "&" } masked
                && MaskedField(masked, lookup, context, definitions, retypedLocals) is { } maskedField)
            {
                folded++;
                return maskedField;
            }

            // 两个 int 的值类型在 x 寄存器里相加（Vector2Int 的 +，低半另算）：`(a + (b & 高半掩码)) >> 32` 是 `a.y + b.y`，低半进不了位。
            if (expression is SemanticExpression.Binary { Operator: ">>u" or ">>", Left: SemanticExpression.Binary { Operator: "+", Left: var addLeft, Right: var addRight } } highShift
                && SemanticConstants.TryInt64(highShift.Right, out var highBits)
                && highBits == 32
                && (IsHighHalf(addRight, out var cleared) ? (addLeft, cleared) : IsHighHalf(addLeft, out cleared) ? (addRight, cleared) : default) is ({ } whole, { } other)
                && HighField(whole, lookup, context) is { } highWhole
                && HighField(other, lookup, context) is { } highOther)
            {
                folded++;
                return new SemanticExpression.Binary("+", highWhole, highOther, highWhole.Type, highShift.Evidence);
            }

            // 位异或对右移的分配律：`(a ^ b) >> 8k == (a >> 8k) ^ (b >> 8k)`（如 Nullable<int> 等 ≤8 字节结构体按位比较高半字段 `a.value ^ b.value`）。
            if (expression is SemanticExpression.Binary { Operator: ">>u" or ">>", Left: var xorLeftRaw, Right: var xorShiftArg } xorShift
                && PeelIntegerConversion(xorLeftRaw) is SemanticExpression.Binary { Operator: "^", Left: var xorA, Right: var xorB }
                && SemanticConstants.TryInt64(xorShiftArg, out var xorBits)
                && xorBits > 0 && xorBits % 8 == 0 && xorBits < 64
                && WholeValueView(PeelIntegerConversion(xorA), definitions, retypedLocals, lookup, context) is { Type: TypeConstraint.ManagedValue { Type: var xorOwnerA } } wholeA
                && WholeValueView(PeelIntegerConversion(xorB), definitions, retypedLocals, lookup, context) is { Type: TypeConstraint.ManagedValue { Type: var xorOwnerB } } wholeB
                && TypeKey.SameDefinition(xorOwnerA, xorOwnerB)
                && lookup.IsValueType(xorOwnerA, context) == true
                && lookup.UnboxedInstanceSize(xorOwnerA, context) is > 0 and <= 8 and var xorSize)
            {
                var xorOffset = xorBits / 8;
                var xorRemaining = (int)(xorSize - xorOffset);
                if (FieldAt(xorOwnerA, xorOffset, xorRemaining, lookup, context) is { } xorField
                    && FieldBytes(xorField.Type, lookup, context) is { } xorWidth
                    && (xorOffset + xorWidth == 8 || xorOffset + xorWidth == xorSize))
                {
                    folded++;
                    var xorExpr = new SemanticExpression.Binary(
                        "^",
                        AccessField(wholeA, xorOwnerA, xorField, xorShift.Evidence),
                        AccessField(wholeB, xorOwnerB, xorField, xorShift.Evidence),
                        xorField.Type,
                        xorShift.Evidence);
                    return PreserveShiftSignedness(xorExpr, xorShift.Operator, xorField.Type, xorShift.Type, xorShift.Evidence);
                }
            }

            // 截断到一个字节 / 半字 / 32 位字（`(byte)c.rgba`、`(byte)(v >> 8k)`、`(byte)(load.register_lane(v, 1) >> 8k)`、`(byte)ToPointer(v)`）：
            // 覆盖 ≤16 字节的单/双寄存器值类型（含 decimal、Guid）；若偏移正好匹配一个叶子字段则直接取字段，
            // 若落在更宽的整数字段内部（例如 decimal.flags@0 的第 1..3 字节、Guid._a@0 的第 1..3 字节）则拆成 `(T)(v.field >> 8*delta)`。
            if (expression is SemanticExpression.Unary { Operator: "truncate" or "cast" or "int_convert" or "uint_convert", Type: TypeConstraint.Integer { Width: 8 or 16 or 32 } narrow } truncated
                && TryTruncatedSlice(truncated.Operand, narrow, definitions, retypedLocals, lookup, context, truncated.Evidence, wrapWith: operand => truncated with { Operand = operand }) is { } sliced)
            {
                folded++;
                return sliced;
            }

            if (expression is not SemanticExpression.Binary { Operator: ">>u" or ">>" } shift
                || WholeValueView(PeelIntegerConversion(shift.Left), definitions, retypedLocals, lookup, context) is not { Type: TypeConstraint.ManagedValue { Type: var owner } } shiftedWhole
                || !SemanticConstants.TryInt64(shift.Right, out var bits)
                || bits <= 0
                || bits % 8 != 0
                || bits >= 64
                || lookup.IsValueType(owner, context) != true
                || lookup.UnboxedInstanceSize(owner, context) is not { } size
                || size > 16)
            {
                return expression;
            }

            var offset = bits / 8;
            // 右移之后剩下的必须只有这一个字段：它顶到寄存器的 8 字节，或（≤8 字节的值）顶到值本身的末尾（Color32 >> 24 是 a）。
            var remaining = (int)(size <= 8 ? size - offset : 8 - offset);
            if (FieldAt(owner, offset, remaining, lookup, context) is not { } field
                || FieldBytes(field.Type, lookup, context) is not { } width
                || offset + width != 8 && !(size <= 8 && offset + width == size))
            {
                return expression;
            }

            folded++;
            return PreserveShiftSignedness(
                AccessField(shiftedWhole, owner, field, shift.Evidence),
                shift.Operator,
                field.Type,
                shift.Type,
                shift.Evidence);
        });

        // 1) 窄目标赋值本身也是隐式截断（`strb` 写 `byte[]`：`buffer[i] = value >>u 8` / `buffer[i] = value` 在语义 IR 里没有外层 `truncate` 节点）。
        // 2) 位掩码多字段比较 `((v & M) == C)` / `!= C`：当 M 恰好是不相交字段掩码的并集时，展开为逐字段比较（必要时把非纯 `v` 如 await 提升至新局部避免重复求值）。
        var rewrittenBlocks = new Dictionary<int, SemanticBlock>();
        var assignDefinitions = folded == 0 ? definitions : SemanticDefinitions.Collect(result);
        var nextLocal = NextLocalId(result);
        foreach (var block in result.Blocks)
        {
            var outStmts = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            var blockChanged = false;
            for (var index = 0; index < block.Statements.Length; index++)
            {
                var currentStmt = block.Statements[index];
                if (currentStmt is SemanticStatement.Assign
                    {
                        Target: { Type: TypeConstraint.Integer { Width: 8 or 16 or 32 } targetInt },
                        Value: var assignedValue
                    } assign
                    && TryTruncatedSlice(
                        assignedValue,
                        targetInt,
                        assignDefinitions,
                        retypedLocals,
                        lookup,
                        context,
                        assign.Evidence,
                        wrapWith: operand => new SemanticExpression.Unary("truncate", operand, targetInt, assign.Evidence)) is { } narrowed)
                {
                    currentStmt = assign with { Value = narrowed };
                    blockChanged = true;
                    folded++;
                }

                if (currentStmt is SemanticStatement.ConditionalBranch condBranch
                    && WholeValueView(PeelIntegerConversion(condBranch.Condition), assignDefinitions, retypedLocals, lookup, context) is { Type: TypeConstraint.ManagedValue { Type: var condOwner } } condWhole
                    && LeadingBoolField(condOwner, lookup, context) is { } condHead)
                {
                    currentStmt = condBranch with
                    {
                        Condition = AccessField(condWhole, condOwner, condHead, condBranch.Evidence)
                    };
                    blockChanged = true;
                    folded++;
                }

                var hoistedPrefix = new List<SemanticStatement>();
                var maskedCmpStmt = SemanticExpressionRewrite.Statement(currentStmt, expr =>
                    expr is SemanticExpression.Binary { Operator: "==" or "!=" } cmp
                    && TryMaskedMultiFieldEquality(cmp, assignDefinitions, retypedLocals, lookup, context, hoistedPrefix, ref nextLocal) is { } decomposed
                        ? Counted(decomposed, ref folded)
                        : expr);
                if (hoistedPrefix.Count > 0 || !ReferenceEquals(maskedCmpStmt, currentStmt))
                {
                    blockChanged = true;
                    foreach (var p in hoistedPrefix)
                    {
                        outStmts.Add(p);
                    }

                    outStmts.Add(maskedCmpStmt);
                }
                else
                {
                    outStmts.Add(currentStmt);
                }
            }

            if (blockChanged)
            {
                rewrittenBlocks[block.Id] = block with { Statements = outStmts.ToImmutable() };
            }
        }

        if (rewrittenBlocks.Count > 0)
        {
            result = SemanticReachability.KeepReachable(result, rewrittenBlocks);
        }

        if (retypedLocals.Count > 0)
        {
            result = RetypeFoldedValueLocals(result, retypedLocals);
        }

        return new RegisterValueFieldShiftFoldingResult(folded == 0 ? method : result, folded);
    }

    private static SemanticExpression Counted(SemanticExpression expr, ref int folded)
    {
        folded++;
        return expr;
    }

    private static InstanceFieldBinding? LeadingBoolField(TypeKey owner, IInstanceFieldLookup lookup, TypeKey context) =>
        !FactDbSemanticAdapters.IsPrimitiveValueType(owner)
        && lookup.IsValueType(owner, context) == true
        && lookup.UnboxedInstanceSize(owner, context) is > 0 and <= 8
        && !(lookup.ValueTypeInstanceFields(owner, context) is { } fields && ValueImageDecoding.IsEnumLayout(fields))
        && lookup.FindInstanceField(owner, 0, context) is { } head
        && (head.Type is TypeConstraint.Integer { Width: 1 }
            || head.Type is TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Boolean" } })
            ? head
            : null;

    private static int NextLocalId(SemanticMethod method)
    {
        var max = 0;
        foreach (var statement in method.Blocks.SelectMany(b => b.Statements))
        {
            foreach (var local in SemanticExpressionWalk.All(statement).OfType<SemanticExpression.Local>())
            {
                if (local.Id < SemanticLocalRenumbering.NestedBase && local.Id >= max)
                {
                    max = local.Id + 1;
                }
            }
        }

        return max;
    }

    /// <summary>
    /// 若经由 <see cref="WholeValueView"/> 穿透的单赋值局部（原标成 i64，但定义式是 <c>ToPointer(val T)</c> 或返回 <c>val T</c> 的调用）
    /// 在字段移位/掩码折叠之后已不再残留任何原始整数运算读，则把该局部的定义和全部出现统一改回 <c>val T</c>，彻底消除冗余的 <c>ToPointer</c>。
    /// </summary>
    private static SemanticMethod RetypeFoldedValueLocals(
        SemanticMethod method,
        Dictionary<int, TypeConstraint.ManagedValue> candidates)
    {
        var unsafeLocals = new HashSet<int>();
        foreach (var statement in method.Blocks.SelectMany(b => b.Statements))
        {
            var root = statement is SemanticStatement.Assign { Target: SemanticExpression.Local t, Value: var v } && candidates.ContainsKey(t.Id)
                ? v
                : null;
            if (root is not null)
            {
                ScanNode(root, parentIsSafe: false);
                continue;
            }

            foreach (var expr in SemanticExpressionWalk.Roots(statement))
            {
                ScanNode(expr, parentIsSafe: false);
            }
        }

        var safe = candidates.Where(kv => !unsafeLocals.Contains(kv.Key)).ToDictionary(kv => kv.Key, kv => kv.Value);
        if (safe.Count == 0)
        {
            return method;
        }

        var blocks = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var statements = block.Statements.ToBuilder();
            var changed = false;
            for (var i = 0; i < statements.Count; i++)
            {
                var stmt = statements[i];
                if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value } assign
                    && safe.TryGetValue(target.Id, out var managed))
                {
                    var peeled = PeelIntegerConversion(value);
                    if (peeled.Type is TypeConstraint.ManagedValue { Type: var rhsType }
                        && TypeKey.SameDefinition(rhsType, managed.Type))
                    {
                        stmt = assign with { Target = target with { Type = managed }, Value = peeled };
                        changed = true;
                    }
                }

                var mapped = SemanticExpressionMap.Map(stmt, node =>
                    node is SemanticExpression.Local loc && safe.TryGetValue(loc.Id, out var m)
                        ? loc with { Type = m }
                        : node);
                if (!ReferenceEquals(mapped, statements[i]))
                {
                    statements[i] = mapped;
                    changed = true;
                }
            }

            if (changed)
            {
                blocks[block.Id] = block with { Statements = statements.ToImmutable() };
            }
        }

        return blocks.Count == 0 ? method : SemanticReachability.KeepReachable(method, blocks);

        void ScanNode(SemanticExpression expr, bool parentIsSafe)
        {
            switch (expr)
            {
                case SemanticExpression.Local loc when candidates.ContainsKey(loc.Id):
                    if (!parentIsSafe)
                    {
                        unsafeLocals.Add(loc.Id);
                    }

                    return;
                case SemanticExpression.Field { IsStatic: false, Receiver: { } recv }:
                    ScanNode(recv, parentIsSafe: true);
                    return;
                case SemanticExpression.Call { Receiver: { } callRecv, Arguments: var args, ParameterTypes: var ptypes }:
                    ScanNode(callRecv, parentIsSafe: true);
                    for (var i = 0; i < args.Length; i++)
                    {
                        var paramIsManaged = !ptypes.IsDefaultOrEmpty && i < ptypes.Length && ptypes[i] is TypeConstraint.ManagedValue;
                        ScanNode(args[i], parentIsSafe: paramIsManaged);
                    }

                    return;
                default:
                    foreach (var child in SemanticExpressionWalk.Children(expr))
                    {
                        ScanNode(child, parentIsSafe: false);
                    }

                    return;
            }
        }
    }

    /// <summary>
    /// 位掩码多字段比较：<c>(v &amp; M) == C</c> / <c>!= C</c>，其中 <c>v</c> 是 ≤8 字节非枚举值类型，
    /// <c>M</c> 恰好是若干互不重叠叶子字段掩码（bool 允许 0x01 或 0xFF）的并集且 <c>(C &amp; ~M) == 0</c>。
    /// 拆成各被测字段的等值合取（==）或不等析取（!=）；若 <c>v</c> 含副作用（如 await/调用）且被测多于 1 个字段，先提升到新局部。
    /// </summary>
    private static SemanticExpression? TryMaskedMultiFieldEquality(
        SemanticExpression.Binary cmp,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        Dictionary<int, TypeConstraint.ManagedValue> retypedLocals,
        IInstanceFieldLookup lookup,
        TypeKey context,
        List<SemanticStatement> hoistedPrefix,
        ref int nextLocal)
    {
        if (cmp.Operator is not ("==" or "!="))
        {
            return null;
        }

        SemanticExpression maskExpr;
        long expectedConst;
        if (SemanticConstants.TryInt64(cmp.Right, out expectedConst))
        {
            maskExpr = PeelIntegerConversion(cmp.Left);
        }
        else if (SemanticConstants.TryInt64(cmp.Left, out expectedConst))
        {
            maskExpr = PeelIntegerConversion(cmp.Right);
        }
        else
        {
            return null;
        }

        if (maskExpr is not SemanticExpression.Binary { Operator: "&" } andExpr)
        {
            return null;
        }

        SemanticExpression targetExpr;
        long maskConst;
        if (SemanticConstants.TryInt64(andExpr.Right, out maskConst))
        {
            targetExpr = andExpr.Left;
        }
        else if (SemanticConstants.TryInt64(andExpr.Left, out maskConst))
        {
            targetExpr = andExpr.Right;
        }
        else
        {
            return null;
        }

        var maskBits = unchecked((ulong)maskConst);
        var constBits = unchecked((ulong)expectedConst);
        if (maskBits == 0 || (constBits & ~maskBits) != 0)
        {
            return null;
        }

        var whole = WholeValueView(PeelIntegerConversion(targetExpr), definitions, retypedLocals, lookup, context);
        if (whole.Type is not TypeConstraint.ManagedValue { Type: var owner }
            || FactDbSemanticAdapters.IsPrimitiveValueType(owner)
            || lookup.IsValueType(owner, context) != true
            || lookup.UnboxedInstanceSize(owner, context) is not (> 0 and <= 8 and var size)
            || lookup.ValueTypeInstanceFields(owner, context) is not { Length: > 0 } fields
            || ValueImageDecoding.IsEnumLayout(fields))
        {
            return null;
        }

        var leaves = fields
            .Where(field => FieldBytes(field.Type, lookup, context) is int w
                && !fields.Any(other => !ReferenceEquals(other, field)
                    && FieldBytes(other.Type, lookup, context) is int ow
                    && ow < w
                    && other.Offset >= field.Offset
                    && other.Offset + ow <= field.Offset + w))
            .OrderBy(field => field.Offset)
            .ToList();

        var remainingMask = maskBits;
        var tested = new List<(InstanceFieldBinding Field, ulong Value)>();
        foreach (var field in leaves)
        {
            if (FieldBytes(field.Type, lookup, context) is not int bytes
                || !IsIntegralOrEnum(field.Type, lookup, context)
                || field.Offset + bytes > size)
            {
                continue;
            }

            var shift = field.Offset * 8;
            var fullMask = bytes == 8 ? ulong.MaxValue : ((1UL << (bytes * 8)) - 1UL) << shift;
            var boolMask = field.Type is TypeConstraint.Integer { Width: 1 } ? 1UL << shift : 0UL;
            var overlap = remainingMask & fullMask;
            if (overlap == 0)
            {
                continue;
            }

            if (overlap != fullMask && overlap != boolMask)
            {
                return null;
            }

            var fieldVal = (constBits & overlap) >> shift;
            if (field.Type is TypeConstraint.Integer { Width: 1 } && fieldVal > 1)
            {
                return null;
            }

            tested.Add((new InstanceFieldBinding(field.Key, field.Type), fieldVal));
            remainingMask &= ~overlap;
        }

        if (remainingMask != 0 || tested.Count == 0)
        {
            return null;
        }

        var receiver = whole;
        if (tested.Count > 1 && whole is not (SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Constant))
        {
            var tmp = new SemanticExpression.Local(nextLocal++, null, whole.Type, cmp.Evidence);
            hoistedPrefix.Add(new SemanticStatement.Assign(tmp, whole, cmp.Evidence));
            receiver = tmp;
        }

        var boolType = new TypeConstraint.Integer(1, Signedness.Unsigned, cmp.Evidence);
        var isEq = cmp.Operator == "==";
        SemanticExpression? combined = null;
        foreach (var (field, raw) in tested)
        {
            var access = AccessField(receiver, owner, field, cmp.Evidence);
            SemanticExpression clause;
            if (field.Type is TypeConstraint.Integer { Width: 1 })
            {
                var wantTrue = isEq ? raw != 0 : raw == 0;
                clause = wantTrue ? access : new SemanticExpression.Unary("!", access, boolType, cmp.Evidence);
            }
            else
            {
                var literal = new SemanticExpression.Constant(unchecked((long)raw), field.Type, cmp.Evidence);
                clause = new SemanticExpression.Binary(isEq ? "==" : "!=", access, literal, boolType, cmp.Evidence);
            }

            combined = combined is null
                ? clause
                : new SemanticExpression.Binary(isEq ? "&&" : "||", combined, clause, boolType, cmp.Evidence);
        }

        return combined;
    }

    /// <summary>
    /// 截断到 1/2/4 字节整数：从寄存器值（lane 0 或 lane 1，可选先右移 8k 位）按小端字节偏移落到最内层叶子字段。
    /// </summary>
    private static SemanticExpression? TryTruncatedSlice(
        SemanticExpression rawOperand,
        TypeConstraint.Integer narrow,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        Dictionary<int, TypeConstraint.ManagedValue> retypedLocals,
        IInstanceFieldLookup lookup,
        TypeKey context,
        Evidence.EvidenceSet evidence,
        Func<SemanticExpression, SemanticExpression> wrapWith)
    {
        var operand = PeelIntegerConversion(rawOperand);
        if (operand is SemanticExpression.Local local
            && definitions.TryGetValue(local.Id, out var defined)
            && defined is SemanticExpression.Binary { Operator: ">>u" or ">>" }
                or SemanticExpression.RuntimeIntrinsic { Name: RegisterLanes.Load })
        {
            operand = PeelIntegerConversion(defined);
        }

        var (rawBase, shiftBytes) = TruncatedFrom(operand);
        var peeledBase = PeelIntegerConversion(rawBase);
        if (peeledBase is SemanticExpression.Local baseLocal
            && definitions.TryGetValue(baseLocal.Id, out var baseDef)
            && RegisterLanes.TryLoadLane(PeelIntegerConversion(baseDef), out _, out _))
        {
            peeledBase = PeelIntegerConversion(baseDef);
        }

        var laneBaseBytes = 0L;
        SemanticExpression candidateBase;
        if (RegisterLanes.TryLoadLane(peeledBase, out var laneAggregate, out var laneIndex) && laneIndex is 0 or 1)
        {
            laneBaseBytes = laneIndex * RegisterLanes.LaneBytes;
            candidateBase = laneAggregate;
        }
        else
        {
            candidateBase = peeledBase;
        }

        var whole = WholeValueView(candidateBase, definitions, retypedLocals, lookup, context);
        if (whole.Type is not TypeConstraint.ManagedValue { Type: var owner }
            || lookup.IsValueType(owner, context) != true
            || lookup.UnboxedInstanceSize(owner, context) is not (> 0 and <= 16 and var size)
            || lookup.ValueTypeInstanceFields(owner, context) is { } ownerFields
                && ValueImageDecoding.IsEnumLayout(ownerFields))
        {
            return null;
        }

        var byteOffset = laneBaseBytes + shiftBytes;
        var accessBytes = narrow.Width / 8;
        if (byteOffset + accessBytes > size)
        {
            return null;
        }

        // 先尝试按字节起点精确匹配叶子字段。
        if (FieldAt(owner, byteOffset, accessBytes, lookup, context) is { } exact
            && FieldBytes(exact.Type, lookup, context) == accessBytes)
        {
            if (exact.Type is TypeConstraint.Integer { Width: var exactBits } exactInt
                && exactBits == narrow.Width
                && exactInt.Signedness == narrow.Signedness)
            {
                return AccessField(whole, owner, exact, evidence);
            }

            if (IsIntegralOrEnum(exact.Type, lookup, context))
            {
                return wrapWith(AccessField(whole, owner, exact, evidence));
            }
        }

        // 起点落在更宽的整数字段内部（例如 (byte)(decimal >> 8) 落在 flags@0 内部、(byte)(Guid >> 40) 落在 _b@4 内部）。
        if (InnermostLeafCovering(owner, byteOffset, accessBytes, lookup, context) is not var (covering, innerOffset)
            || !IsIntegralOrEnum(covering.Type, lookup, context))
        {
            return null;
        }

        var fieldExpr = AccessField(whole, owner, covering, evidence);
        if (innerOffset == 0)
        {
            return wrapWith(fieldExpr);
        }

        var shiftType = covering.Type is TypeConstraint.Integer { Width: 64 }
            ? new TypeConstraint.Integer(64, Signedness.Unsigned, evidence)
            : new TypeConstraint.Integer(32, Signedness.Unsigned, evidence);
        var unsignedField = covering.Type is TypeConstraint.Integer { Signedness: Signedness.Unsigned }
            ? fieldExpr
            : new SemanticExpression.Unary("cast", fieldExpr, shiftType, evidence);
        var shifted = new SemanticExpression.Binary(
            ">>u",
            unsignedField,
            new SemanticExpression.Constant(innerOffset * 8, new TypeConstraint.Integer(32, Signedness.Signed, evidence), evidence),
            shiftType,
            evidence);
        return wrapWith(shifted);
    }

    /// <summary>在值类型的最内层非重叠叶子字段里找出唯一完整覆盖 <c>[offset, offset + bytes)</c> 的字段。</summary>
    private static (InstanceFieldBinding Field, long InnerOffset)? InnermostLeafCovering(
        TypeKey owner,
        long offset,
        int bytes,
        IInstanceFieldLookup lookup,
        TypeKey context)
    {
        if (lookup.ValueTypeInstanceFields(owner, context) is not { Length: > 0 } fields)
        {
            return null;
        }

        var leaves = fields
            .Where(field => FieldBytes(field.Type, lookup, context) is int width
                && !fields.Any(other => !ReferenceEquals(other, field)
                    && FieldBytes(other.Type, lookup, context) is int otherWidth
                    && otherWidth < width
                    && other.Offset >= field.Offset
                    && other.Offset + otherWidth <= field.Offset + width))
            .ToList();

        var matches = leaves
            .Where(field => FieldBytes(field.Type, lookup, context) is int width
                && field.Offset <= offset
                && offset + bytes <= field.Offset + width)
            .ToList();
        return matches.Count == 1
            ? (new InstanceFieldBinding(matches[0].Key, matches[0].Type), offset - matches[0].Offset)
            : null;
    }

    private static bool IsIntegralOrEnum(TypeConstraint type, IInstanceFieldLookup lookup, TypeKey context) =>
        type is TypeConstraint.Integer or TypeConstraint.Enum
        || type is TypeConstraint.ManagedValue { Type: var key }
            && lookup.ValueTypeInstanceFields(key, context) is { } fields
            && ValueImageDecoding.IsEnumLayout(fields);

    /// <summary>Nullable&lt;T&gt; 的私有字段改为公开方法调用（<c>GetValueOrDefault()</c> / <c>get_HasValue()</c>），避免 CS0122。</summary>
    private static SemanticExpression AccessField(
        SemanticExpression receiver,
        TypeKey owner,
        InstanceFieldBinding field,
        Evidence.EvidenceSet evidence)
    {
        if (owner is { Namespace: "System", Name: "Nullable`1" })
        {
            if (field.Key.Name == "value")
            {
                return new SemanticExpression.Call(
                    new MethodKey(owner, "GetValueOrDefault"),
                    "GetValueOrDefault",
                    receiver,
                    [],
                    CallDispatch.Direct,
                    field.Type,
                    evidence)
                {
                    InlinedAccessor = InlinedAccessorKind.Getter,
                    InlinedField = field.Key
                };
            }

            if (field.Key.Name == "hasValue")
            {
                return new SemanticExpression.Call(
                    new MethodKey(owner, "get_HasValue"),
                    "get_HasValue",
                    receiver,
                    [],
                    CallDispatch.Direct,
                    field.Type,
                    evidence)
                {
                    InlinedAccessor = InlinedAccessorKind.Getter,
                    InlinedField = field.Key
                };
            }
        }

        return new SemanticExpression.Field(field.Key, receiver, false, field.Type, evidence);
    }

    /// <summary>
    /// <c>((v &gt;&gt; 8j) &amp; m1) &amp; m2 …</c>（中间可以夹整数转换；不移位就是 j = 0）：v 是 ≤8 字节、装在一个寄存器里的值，
    /// 所有掩码合起来是 <c>2^(8w) - 1</c>、偏移 j 处恰有一个宽 w 的字段时，就是那个字段。
    /// </summary>
    private static SemanticExpression? MaskedField(
        SemanticExpression.Binary and,
        IInstanceFieldLookup lookup,
        TypeKey context,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        Dictionary<int, TypeConstraint.ManagedValue> retypedLocals)
    {
        var mask = -1L;
        SemanticExpression current = and;
        for (var depth = 0; depth < 8; depth++)
        {
            // 中间那一级掩码常落在局部上（`x12 = (color >> 8) & 0xFFFFFF`，`& 255` 在使用点）：沿单赋值局部接着看。
            if (current is SemanticExpression.Local local
                && definitions.TryGetValue(local.Id, out var defined)
                && defined is SemanticExpression.Binary { Operator: "&" or ">>u" or ">>" })
            {
                current = defined;
                continue;
            }

            // & 可交换：掩码常数在哪一侧都行（clang 的 `and w8, w9, #0xff` 降成 `255 & x` 也常见）。
            if (current is not SemanticExpression.Binary { Operator: "&" } step
                || (SemanticConstants.TryInt64(step.Right, out var bits) ? step.Left
                    : SemanticConstants.TryInt64(step.Left, out bits) ? step.Right
                    : null) is not { } operand)
            {
                break;
            }

            mask &= bits;
            current = PeelIntegerConversion(operand);
        }

        var offset = 0L;
        if (current is SemanticExpression.Binary { Operator: ">>u" or ">>" } shift
            && SemanticConstants.TryInt64(shift.Right, out var shifted)
            && shifted > 0
            && shifted % 8 == 0
            && shifted < 64)
        {
            offset = shifted / 8;
            current = shift.Left;
        }

        current = WholeValueView(PeelIntegerConversion(current), definitions, retypedLocals, lookup, context);
        var maskBytes = mask > 0 && (mask & (mask + 1)) == 0 ? BitOperations.PopCount((ulong)mask) / 8 : 0;
        if (ReferenceEquals(current, and)
            || maskBytes <= 0
            || current.Type is not TypeConstraint.ManagedValue { Type: var owner }
            || lookup.IsValueType(owner, context) != true
            || lookup.UnboxedInstanceSize(owner, context) is not { } size
            || size > 8
            || FieldAt(owner, offset, maskBytes, lookup, context) is not { } field
            || FieldBytes(field.Type, lookup, context) is not { } width
            || offset + width > size
            || mask != (1L << (8 * width)) - 1)
        {
            return null;
        }

        return AccessField(current, owner, field, and.Evidence);
    }

    /// <summary>截断的操作数：<c>x &gt;&gt; 8k</c> 是从第 k 个字节起，别的从第 0 个字节起。</summary>
    private static (SemanticExpression Base, long Offset) TruncatedFrom(SemanticExpression operand) =>
        operand is SemanticExpression.Binary { Operator: ">>u" or ">>", Left: var shifted, Right: var amount }
        && SemanticConstants.TryInt64(amount, out var bits)
        && bits > 0
        && bits % 8 == 0
        && bits < 64
            ? (shifted, bits / 8)
            : (operand, 0);

    /// <summary>
    /// 1) 盖住整颗值类型的那个联合成员（偏移 0、宽度正好是值的体积：Color32 的 <c>[FieldOffset(0)] int rgba</c>）的读，按位就是那颗值本身；
    /// 2) 仅赋一次、被局部定型退化成 i64/Unknown 但定义式剥开整数转换后仍是 ≤8 字节值类型（如 <c>x0 = Calc():val ValueTuple&lt;int,int&gt;</c>
    ///    或 <c>id = ToPointer(n.Id)</c>）的局部，按其真实值类型视之并登记供末尾统一改型。
    /// </summary>
    private static SemanticExpression WholeValueView(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        Dictionary<int, TypeConstraint.ManagedValue> retypedLocals,
        IInstanceFieldLookup lookup,
        TypeKey context)
    {
        if (expression is SemanticExpression.Field { IsStatic: false, Receiver: { Type: TypeConstraint.ManagedValue { Type: var holder } } receiver, Key: var member }
            && lookup.UnboxedInstanceSize(holder, context) is { } size
            && lookup.ValueTypeInstanceFields(holder, context) is { } fields
            && fields.FirstOrDefault(field => field.Key == member) is { Offset: 0, Type: var memberType }
            && FieldBytes(memberType, lookup, context) == size
            && fields.Count(field => field.Offset < size) > 1)
        {
            return receiver;
        }

        if (expression is SemanticExpression.Local { Type: TypeConstraint.Integer or TypeConstraint.Unknown } local
            && definitions.TryGetValue(local.Id, out var defined)
            && PeelIntegerConversion(defined) is { Type: TypeConstraint.ManagedValue { Type: var defOwner } defManaged }
            && !FactDbSemanticAdapters.IsPrimitiveValueType(defOwner)
            && lookup.IsValueType(defOwner, context) == true
            && lookup.UnboxedInstanceSize(defOwner, context) is > 0 and <= 8
            && !(lookup.ValueTypeInstanceFields(defOwner, context) is { } defFields && ValueImageDecoding.IsEnumLayout(defFields)))
        {
            retypedLocals.TryAdd(local.Id, defManaged);
            return local with { Type = defManaged };
        }

        return expression;
    }

    /// <summary>
    /// 偏移 <paramref name="offset"/> 处、宽 <paramref name="bytes"/> 字节的那个字段。联合（几个字段重叠在同一偏移上）按宽度挑；
    /// 布局列不出时退回按偏移查（只有一个字段在那儿时两者一样）。
    /// </summary>
    private static InstanceFieldBinding? FieldAt(TypeKey owner, long offset, int bytes, IInstanceFieldLookup lookup, TypeKey context)
    {
        if (lookup.ValueTypeInstanceFields(owner, context) is { } fields)
        {
            var exact = fields.Where(field => field.Offset == offset && FieldBytes(field.Type, lookup, context) == bytes).ToList();
            if (exact.Count == 1)
            {
                return new InstanceFieldBinding(exact[0].Key, exact[0].Type);
            }

            if (fields.Count(field => field.Offset == offset) > 1)
            {
                return null;
            }
        }

        return lookup.FindInstanceField(owner, offset, context);
    }

    /// <summary>只能是 0 或 1 的值：比较、bool、常数 0 / 1，或只赋值一次、定义是这些的局部。</summary>
    private static bool IsZeroOrOne(SemanticExpression expression, IReadOnlyDictionary<int, SemanticExpression> definitions, int depth = 0) =>
        expression switch
        {
            SemanticExpression.Binary { Operator: "==" or "!=" or "<" or "<=" or ">" or ">=" or "<u" or "<=u" or ">u" or ">=u" or "eq" or "ne" } => true,
            { Type: TypeConstraint.Integer { Width: 1 } } => true,
            SemanticExpression.Constant when SemanticConstants.TryInt64(expression, out var value) => value is 0 or 1,
            SemanticExpression.Local local when depth < 4 && definitions.TryGetValue(local.Id, out var defined) => IsZeroOrOne(defined, definitions, depth + 1),
            _ => false
        };

    private static SemanticExpression PeelIntegerConversion(SemanticExpression expression) =>
        expression is SemanticExpression.Unary { Operand: var operand } unary
        && (unary.Type is TypeConstraint.Integer || unary.Operator == "to_pointer")
            ? PeelIntegerConversion(operand)
            : expression;

    private static SemanticExpression PreserveShiftSignedness(
        SemanticExpression fieldExpr,
        string shiftOperator,
        TypeConstraint fieldType,
        TypeConstraint shiftType,
        Evidence.EvidenceSet evidence)
    {
        if (fieldType is TypeConstraint.Integer { Width: < 64 } fieldInt)
        {
            // 算术右移（asr `>>`）作用在无符号窄字段上时，硬件执行符号扩展：需保留有符号视图转换。
            if (shiftOperator == ">>" && fieldInt.Signedness == Signedness.Unsigned)
            {
                return new SemanticExpression.Unary(
                    "cast",
                    fieldExpr,
                    new TypeConstraint.Integer(fieldInt.Width, Signedness.Signed, evidence),
                    evidence);
            }

            // 逻辑右移（lsr `>>u`）作用在有符号窄字段上且外层结果明确为更宽的无符号整数（如 `(ulong)(uint)p.b`）时，
            // 需先转为同宽无符号整数以避免 C# 有符号扩展污染高 32 位。
            if (shiftOperator == ">>u"
                && fieldInt.Signedness == Signedness.Signed
                && shiftType is TypeConstraint.Integer { Width: var shiftWidth, Signedness: Signedness.Unsigned }
                && shiftWidth > fieldInt.Width)
            {
                return new SemanticExpression.Unary(
                    "cast",
                    fieldExpr,
                    new TypeConstraint.Integer(fieldInt.Width, Signedness.Unsigned, evidence),
                    evidence);
            }
        }

        return fieldExpr;
    }

    private static int? FieldBytes(TypeConstraint type, IInstanceFieldLookup lookup, TypeKey context) => type switch
    {
        TypeConstraint.Integer { Width: 1 } => 1,
        TypeConstraint.Integer { Width: 8 or 16 or 32 or 64 } integer => integer.Width / 8,
        TypeConstraint.Float { Width: 32 or 64 } floating => floating.Width / 8,
        TypeConstraint.Enum { Underlying.Width: 8 or 16 or 32 or 64 } enumeration => enumeration.Underlying.Width / 8,
        TypeConstraint.ManagedValue { Type: var key }
            when lookup.ValueTypeInstanceFields(key, context) is { Length: > 0 } enumFields
                && ValueImageDecoding.IsEnumLayout(enumFields)
                && lookup.UnboxedInstanceSize(key, context) is (1 or 2 or 4 or 8) and var enumBytes => enumBytes,
        _ => null
    };
}
