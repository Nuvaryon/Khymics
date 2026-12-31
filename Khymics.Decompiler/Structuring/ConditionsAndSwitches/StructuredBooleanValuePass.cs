using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 只看真假的 0 / 1 值写回 bool。clang 跨 φ 传 i1 时寄存器只保证第 0 位，测试也只看第 0 位：
/// 源码 <c>bool valid = true; … valid &amp;= layer == ground; return hasSurface &amp;&amp; valid;</c>（FurnitureObject.CanBePlaced）
/// 反编译成 <c>int num2 = 1; … num2 = (int)(num2 &amp; (int)((… == …) ? 1 : 0)); … return (num &amp; 1) != 0;</c>。
///
/// 布尔值：类型是 bool；比较、<c>!</c>、<c>&amp;&amp;</c>、<c>||</c>；两侧都是布尔值的 <c>&amp; | ^</c>；两臂都是布尔值的选择；
/// 0 / 1 常数与零值占位；认定为布尔的局部；外面套的宽度转换不改变它（截断、零扩展、符号扩展都保留第 0 位与非零性）。
/// 只看真假的位置：<c>(E &amp; 1) != 0</c> / <c>== 0</c> 与 <c>E != 0</c> / <c>== 0</c> 里的 E（E 是布尔值时它们就是 E / !E）；
/// if / while / for 的条件；<c>!</c>、<c>&amp;&amp;</c>、<c>||</c> 的操作数与选择的条件；只看真假的布尔运算的操作数；bool 形参、
/// bool 返回、bool 目标的赋值；另一个布尔局部的整颗赋值。
///
/// 整数局部每次定义都是布尔值、每次出现都在只看真假的位置上时定成 bool（最大不动点：先全收，不满足的逐个剔除，
/// 别处的出现——下标、运算、整数形参、foreach / using / catch 声明、lambda 里——都算不满足）。定成 bool 之后它被观察到的
/// 只有真假，与原来的第 0 位 / 非零测试处处相同。最后把 <c>(E &amp; 1) != 0</c> 写回 E、<c>== 0</c> 写回 !E，
/// 只看真假的位置上的 0 / 1 写成 false / true、布尔运算定成 bool。
/// </summary>
public sealed class StructuredBooleanValuePass : IStructuredResugaringPass
{
    private static readonly HashSet<string> Extensions =
        new(StringComparer.Ordinal) { "zero_extend", "sign_extend", "cast", "int_convert", "uint_convert", "truncate" };

    public StructuredStatement.Block Rewrite(StructuredStatement.Block body, StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        body = FoldNullableFieldWrites(body);
        body = FoldPackedNullableBool(body, context);
        var returnsBool = IsBoolType(context.Semantic.ReturnType);
        var flags = Flags(body, returnsBool);
        return new Rewriter(flags, returnsBool).Block(body);
    }

    private static StructuredStatement.Block FoldNullableFieldWrites(StructuredStatement.Block root)
    {
        var realCounts = new Dictionary<int, int>();
        void CountReal(StructuredStatement st)
        {
            if (st is StructuredStatement.Block blk)
            {
                foreach (var item in blk.Statements) CountReal(item);
                return;
            }

            if (st is StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Expression
                    {
                        Value: SemanticExpression.RuntimeIntrinsic { Name: "__test.keep_alive__" }
                    }
                })
            {
                return;
            }

            foreach (var expr in StructuredExpressionWalk.All(st))
            {
                if (expr is SemanticExpression.Local l)
                {
                    realCounts[l.Id] = realCounts.GetValueOrDefault(l.Id) + 1;
                }
            }
        }

        CountReal(root);

        var anyChanged = false;
        StructuredStatement.Block WalkBlock(StructuredStatement.Block block)
        {
            var statements = new List<StructuredStatement>(block.Statements.Length);
            foreach (var st in block.Statements)
            {
                statements.Add(StructuredRewrite.MapBlocks(st, WalkBlock));
            }

            var blockChanged = false;
            for (var i = 0; i < statements.Count; i++)
            {
                // 3-statement Nullable<T> register copy: flag = src.get_HasValue(); dst.hasValue = flag; dst.value = flag.GetValueOrDefault();
                if (i + 2 < statements.Count
                    && statements[i] is StructuredStatement.Semantic
                    {
                        Statement: SemanticStatement.Assign
                        {
                            Target: SemanticExpression.Local flagLoc,
                            Value: SemanticExpression.Call
                            {
                                DisplayName: "get_HasValue",
                                Receiver: { } srcNullable,
                                Arguments.IsEmpty: true
                            }
                        } firstAssign
                    } firstSem
                    && statements[i + 1] is StructuredStatement.Semantic
                    {
                        Statement: SemanticStatement.Assign
                        {
                            Target: SemanticExpression.Field
                            {
                                IsStatic: false,
                                Key: { Name: "hasValue" or "has_value", DeclaringType: var decl1 },
                                Receiver: { } dst1
                            },
                            Value: SemanticExpression.Local f1
                        }
                    }
                    && f1.Id == flagLoc.Id
                    && statements[i + 2] is StructuredStatement.Semantic
                    {
                        Statement: SemanticStatement.Assign
                        {
                            Target: SemanticExpression.Field
                            {
                                IsStatic: false,
                                Key: { Name: "value", DeclaringType: var decl2 },
                                Receiver: { } dst2
                            },
                            Value: SemanticExpression.Call
                            {
                                DisplayName: "GetValueOrDefault",
                                Receiver: SemanticExpression.Local f2,
                                Arguments.IsEmpty: true
                            }
                        } thirdAssign
                    } thirdSem
                    && f2.Id == flagLoc.Id
                    && IsAnyNullableTypeKey(decl1)
                    && Model.TypeKey.SameDefinition(decl1, decl2)
                    && StructuralEquality.Equal(dst1, dst2)
                    && dst1.Type is TypeConstraint.ManagedValue { Type: var dstKey }
                    && srcNullable.Type is TypeConstraint.ManagedValue { Type: var srcKey }
                    && Model.TypeKey.SameDefinition(dstKey, srcKey)
                    && realCounts.GetValueOrDefault(flagLoc.Id) == 3)
                {
                    var typedFlag = flagLoc with { Type = dst1.Type };
                    statements[i] = firstSem with { Statement = firstAssign with { Target = typedFlag, Value = srcNullable } };
                    statements[i + 1] = thirdSem with { Statement = thirdAssign with { Target = dst1, Value = typedFlag } };
                    statements.RemoveAt(i + 2);
                    blockChanged = true;
                    anyChanged = true;
                    continue;
                }

                // 2-statement constant/pure Nullable<T> construction: dst.hasValue = 1/true; dst.value = v;
                if (i + 1 < statements.Count
                    && TryFoldAdjacentNullableFieldPair(statements[i], statements[i + 1], out var foldedStmt))
                {
                    statements[i] = foldedStmt;
                    statements.RemoveAt(i + 1);
                    blockChanged = true;
                    anyChanged = true;
                }
            }

            return blockChanged || !statements.SequenceEqual(block.Statements)
                ? block with { Statements = [.. statements] }
                : block;
        }

        var result = WalkBlock(root);
        return anyChanged ? result : root;

        static bool TryFoldAdjacentNullableFieldPair(
            StructuredStatement first,
            StructuredStatement second,
            out StructuredStatement folded)
        {
            folded = first;
            if (first is not StructuredStatement.Semantic { Statement: SemanticStatement.Assign a1 } sem1
                || second is not StructuredStatement.Semantic { Statement: SemanticStatement.Assign a2 })
            {
                return false;
            }

            SemanticExpression.Field? hvField = null;
            SemanticExpression? hvRhs = null;
            SemanticExpression.Field? valField = null;
            SemanticExpression? valRhs = null;
            if (a1.Target is SemanticExpression.Field { IsStatic: false, Key.Name: "hasValue" or "has_value" } f1
                && a2.Target is SemanticExpression.Field { IsStatic: false, Key.Name: "value" } f2)
            {
                hvField = f1;
                hvRhs = a1.Value;
                valField = f2;
                valRhs = a2.Value;
            }
            else if (a1.Target is SemanticExpression.Field { IsStatic: false, Key.Name: "value" } vf1
                && a2.Target is SemanticExpression.Field { IsStatic: false, Key.Name: "hasValue" or "has_value" } hvf2)
            {
                valField = vf1;
                valRhs = a1.Value;
                hvField = hvf2;
                hvRhs = a2.Value;
            }

            if (hvField?.Receiver is not { } dst
                || valField?.Receiver is not { } dstVal
                || hvRhs is null
                || valRhs is null
                || !IsAnyNullableTypeKey(hvField.Key.DeclaringType)
                || !Model.TypeKey.SameDefinition(hvField.Key.DeclaringType, valField.Key.DeclaringType)
                || !StructuralEquality.Equal(dst, dstVal)
                || dst is not (SemanticExpression.Local or SemanticExpression.Field { Receiver: null or SemanticExpression.Local or SemanticExpression.Parameter })
                || !ConditionEvaluation.CanDiscard(hvRhs)
                || !ConditionEvaluation.CanDiscard(valRhs))
            {
                return false;
            }

            if (IsBit(hvRhs, 1) || hvRhs is SemanticExpression.Constant { Value: true })
            {
                folded = sem1 with { Statement = a1 with { Target = dst, Value = valRhs } };
                return true;
            }

            if ((IsBit(hvRhs, 0) || hvRhs is SemanticExpression.Constant { Value: false })
                && (valRhs is SemanticExpression.RuntimeIntrinsic { Name: "Default" }
                    || (SemanticConstants.TryInt64(valRhs, out var zc) && zc == 0)))
            {
                folded = sem1 with
                {
                    Statement = a1 with
                    {
                        Target = dst,
                        Value = new SemanticExpression.RuntimeIntrinsic("Default", [], dst.Type, a1.Evidence)
                    }
                };
                return true;
            }

            return false;
        }
    }

    private static bool IsAnyNullableTypeKey(Model.TypeKey key) =>
        key is { Namespace: "System", Name: "Nullable`1" or "Nullable", Arguments.IsDefaultOrEmpty: false };

    private static StructuredStatement.Block FoldPackedNullableBool(
        StructuredStatement.Block body,
        StructuredResugaringContext context)
    {
        var lookup = context.FieldLookup;
        var host = context.Semantic.Method.DeclaringType;
        var lvalueProtected = new HashSet<SemanticExpression>(ReferenceEqualityComparer.Instance);
        CollectProtectedLvalues(body, lvalueProtected);

        var changed = false;
        var rewritten = (StructuredStatement.Block)StructuredExpressionMap.Map(body, expr =>
        {
            if (lvalueProtected.Contains(expr))
            {
                return expr;
            }

            if (expr is SemanticExpression.Field
                {
                    IsStatic: false,
                    Key: { Name: "hasValue" or "has_value", DeclaringType: var hvDecl },
                    Receiver: { } hvOwner
                }
                && (IsAnyNullableTypeKey(hvDecl)
                    || (hvOwner.Type is TypeConstraint.ManagedValue { Type: var hvOwnerKey } && IsAnyNullableTypeKey(hvOwnerKey) && (hvDecl = hvOwnerKey) != default)))
            {
                changed = true;
                return new SemanticExpression.Call(
                    new Model.MethodKey(hvDecl, "get_HasValue"),
                    "get_HasValue",
                    hvOwner,
                    [],
                    CallDispatch.Direct,
                    Bool(expr),
                    expr.Evidence)
                {
                    InlinedAccessor = InlinedAccessorKind.Getter
                };
            }

            if (expr is SemanticExpression.Field
                {
                    IsStatic: false,
                    Key: { Name: "value", DeclaringType: var valDecl },
                    Receiver: { } valOwner
                }
                && IsNullableBoolConstraint(valOwner.Type, out var nbKey))
            {
                changed = true;
                return new SemanticExpression.Call(
                    new Model.MethodKey(IsAnyNullableTypeKey(valDecl) ? valDecl : nbKey, "GetValueOrDefault"),
                    "GetValueOrDefault",
                    valOwner,
                    [],
                    CallDispatch.Direct,
                    Bool(expr),
                    expr.Evidence)
                {
                    InlinedAccessor = InlinedAccessorKind.Getter
                };
            }

            if (expr is SemanticExpression.Binary { Operator: "&&", Left: var andLeft, Right: var andRight }
                && TryMatchNullableBoolConjuncts(andLeft, andRight, out var andOp, out var hiIsZero, out var hasVal)
                && hasVal
                && TryResolveNullableBoolOperand(andOp, lookup, host, requireRememberable: true, out var typedEqOp, out _))
            {
                changed = true;
                return new SemanticExpression.Binary(
                    "==",
                    typedEqOp,
                    new SemanticExpression.Constant(!hiIsZero, Bool(expr), expr.Evidence),
                    Bool(expr),
                    expr.Evidence);
            }

            if (expr is SemanticExpression.Binary { Operator: "||", Left: var orLeft, Right: var orRight }
                && TryMatchNullableBoolConjuncts(orLeft, orRight, out var orOp, out var hiNeIsZero, out var loNeHasVal)
                && !loNeHasVal
                && TryResolveNullableBoolOperand(orOp, lookup, host, requireRememberable: true, out var typedNeOp, out _))
            {
                changed = true;
                return new SemanticExpression.Binary(
                    "!=",
                    typedNeOp,
                    new SemanticExpression.Constant(hiNeIsZero, Bool(expr), expr.Evidence),
                    Bool(expr),
                    expr.Evidence);
            }

            if ((IsRawMask255Compare(expr, out var maskOp, out var nonZero)
                    || IsUnsafeAsNullableBoolToBool(expr, out maskOp, out nonZero))
                && TryResolveNullableBoolOperand(maskOp, lookup, host, requireRememberable: false, out var typedHasValOp, out var nullableKey))
            {
                changed = true;
                SemanticExpression hasValueCall = new SemanticExpression.Call(
                    new Model.MethodKey(nullableKey, "get_HasValue"),
                    "get_HasValue",
                    typedHasValOp,
                    [],
                    CallDispatch.Direct,
                    Bool(expr),
                    expr.Evidence)
                {
                    InlinedAccessor = InlinedAccessorKind.Getter
                };
                return nonZero ? hasValueCall : StructuredStatementFactory.Negate(hasValueCall);
            }

            if (IsRawHighByteZeroTest(expr, out var hiStandaloneOp, out var standaloneHiIsZero)
                && TryResolveNullableBoolOperand(hiStandaloneOp, lookup, host, requireRememberable: false, out var typedValOp, out var valNullableKey))
            {
                changed = true;
                SemanticExpression getValCall = new SemanticExpression.Call(
                    new Model.MethodKey(valNullableKey, "GetValueOrDefault"),
                    "GetValueOrDefault",
                    typedValOp,
                    [],
                    CallDispatch.Direct,
                    Bool(expr),
                    expr.Evidence)
                {
                    InlinedAccessor = InlinedAccessorKind.Getter
                };
                return standaloneHiIsZero ? StructuredStatementFactory.Negate(getValCall) : getValCall;
            }

            return expr;
        });

        return changed ? rewritten : body;

        static void CollectProtectedLvalues(StructuredStatement stmt, HashSet<SemanticExpression> set)
        {
            if (stmt is StructuredStatement.Block blk)
            {
                foreach (var s in blk.Statements) CollectProtectedLvalues(s, set);
                return;
            }

            if (stmt is StructuredStatement.Semantic { Statement: SemanticStatement.Assign a })
            {
                set.Add(a.Target);
            }
            else if (stmt is StructuredStatement.For fl)
            {
                set.Add(fl.Initializer.Target);
                set.Add(fl.Iterator.Target);
            }

            foreach (var expr in StructuredExpressionWalk.All(stmt))
            {
                if (expr is SemanticExpression.AddressOf ao)
                {
                    set.Add(ao.Target);
                }
                else if (expr is SemanticExpression.Unary { Operator: "ref" or "in" or "out" or "&" or "addr_of", Operand: var uo })
                {
                    set.Add(uo);
                }
            }
        }

        static bool TryMatchNullableBoolConjuncts(
            SemanticExpression first,
            SemanticExpression second,
            out SemanticExpression operand,
            out bool hiIsZero,
            out bool hasVal)
        {
            if (IsHighByteZeroTest(first, out var hi1, out hiIsZero)
                && IsMask255OrHasValueTest(second, out var lo1, out hasVal)
                && SameBaseExpression(hi1, lo1))
            {
                operand = hi1;
                return true;
            }

            if (IsMask255OrHasValueTest(first, out var lo2, out hasVal)
                && IsHighByteZeroTest(second, out var hi2, out hiIsZero)
                && SameBaseExpression(hi2, lo2))
            {
                operand = hi2;
                return true;
            }

            operand = first;
            hiIsZero = false;
            hasVal = false;
            return false;
        }

        static SemanticExpression PeelIntConversions(SemanticExpression expression)
        {
            while (true)
            {
                if (expression is SemanticExpression.Unary unary && Extensions.Contains(unary.Operator))
                {
                    expression = unary.Operand;
                    continue;
                }

                if (expression is SemanticExpression.RuntimeIntrinsic
                    {
                        Name: "ToPointer" or "ptr.from_ref" or "bitcast",
                        Arguments: [var arg]
                    })
                {
                    expression = arg;
                    continue;
                }

                return expression;
            }
        }

        static bool TryResolveNullableBoolOperand(
            SemanticExpression raw,
            IInstanceFieldLookup? fieldLookup,
            Model.TypeKey declaringType,
            bool requireRememberable,
            out SemanticExpression typed,
            out Model.TypeKey nullableType)
        {
            var core = PeelIntConversions(raw);
            typed = core;
            nullableType = default;
            if (requireRememberable && !ConditionEvaluation.CanRemember(core))
            {
                return false;
            }

            if (IsNullableBoolConstraint(core.Type, out nullableType))
            {
                return true;
            }

            if (core is SemanticExpression.Field { IsStatic: false } field
                && fieldLookup?.FindInstanceFieldByName(field.Key.DeclaringType, field.Key.Name, declaringType) is { Type: var resolvedType }
                && IsNullableBoolConstraint(resolvedType, out nullableType))
            {
                typed = field with { Type = resolvedType };
                return true;
            }

            return false;
        }

        static bool IsNullableBoolConstraint(TypeConstraint? type, out Model.TypeKey nullableKey)
        {
            if (type is TypeConstraint.ManagedValue
                {
                    Type: { Namespace: "System", Name: "Nullable`1" or "Nullable", Arguments: [{ Namespace: "System", Name: "Boolean" }] } key
                })
            {
                nullableKey = key;
                return true;
            }

            nullableKey = default;
            return false;
        }

        static bool SameBaseExpression(SemanticExpression left, SemanticExpression right)
        {
            var l = PeelIntConversions(left);
            var r = PeelIntConversions(right);
            if (l is SemanticExpression.Field lf && r is SemanticExpression.Field rf)
            {
                return lf.IsStatic == rf.IsStatic
                    && lf.Key == rf.Key
                    && ((lf.Receiver is null && rf.Receiver is null)
                        || (lf.Receiver is not null && rf.Receiver is not null && StructuralEquality.Equal(lf.Receiver, rf.Receiver)));
            }

            return StructuralEquality.Equal(l, r);
        }

        static bool IsRawHighByteZeroTest(SemanticExpression expr, out SemanticExpression operand, out bool highIsZero)
        {
            operand = expr;
            highIsZero = false;
            if (expr is not SemanticExpression.Binary binary)
            {
                return false;
            }

            if (SemanticConstants.TryInt64(binary.Right, out var rightConst)
                && TryClassifyHighByteBound(binary.Operator, rightConst, out highIsZero))
            {
                operand = binary.Left;
                return true;
            }

            if (SemanticConstants.TryInt64(binary.Left, out var leftConst)
                && FlipRelational(binary.Operator) is { } flipped
                && TryClassifyHighByteBound(flipped, leftConst, out highIsZero))
            {
                operand = binary.Right;
                return true;
            }

            if (binary.Operator is "==" or "!=")
            {
                SemanticExpression? tested = null;
                if (SemanticConstants.TryInt64(binary.Right, out var rc) && rc == 0)
                {
                    tested = binary.Left;
                }
                else if (SemanticConstants.TryInt64(binary.Left, out var lc) && lc == 0)
                {
                    tested = binary.Right;
                }

                if (tested is not null)
                {
                    var peeled = PeelIntConversions(tested);
                    if (peeled is SemanticExpression.Binary { Operator: ">>" or ">>u", Left: var shOp, Right: var shAmt }
                        && SemanticConstants.TryInt64(shAmt, out var shiftBits) && shiftBits == 8)
                    {
                        operand = shOp;
                        highIsZero = binary.Operator == "==";
                        return true;
                    }

                    if (peeled is SemanticExpression.Binary { Operator: "&", Left: var maskL, Right: var maskR })
                    {
                        if (SemanticConstants.TryInt64(maskR, out var mr) && mr == 0xFF00)
                        {
                            operand = maskL;
                            highIsZero = binary.Operator == "==";
                            return true;
                        }

                        if (SemanticConstants.TryInt64(maskL, out var ml) && ml == 0xFF00)
                        {
                            operand = maskR;
                            highIsZero = binary.Operator == "==";
                            return true;
                        }
                    }
                }
            }

            return false;
        }

        static bool TryClassifyHighByteBound(string op, long bound, out bool highIsZero)
        {
            if ((op is "<=" or "<=u" && bound == 255)
                || (op is "<" or "<u" && bound == 256))
            {
                highIsZero = true;
                return true;
            }

            if ((op is ">" or ">u" && bound == 255)
                || (op is ">=" or ">=u" && bound == 256))
            {
                highIsZero = false;
                return true;
            }

            highIsZero = false;
            return false;
        }

        static string? FlipRelational(string op) => op switch
        {
            "<" => ">",
            "<=" => ">=",
            ">" => "<",
            ">=" => "<=",
            "<u" => ">u",
            "<=u" => ">=u",
            ">u" => "<u",
            ">=u" => "<=u",
            _ => null
        };

        static bool IsHighByteZeroTest(SemanticExpression expr, out SemanticExpression operand, out bool highIsZero)
        {
            if (IsRawHighByteZeroTest(expr, out operand, out highIsZero))
            {
                return true;
            }

            if (expr is SemanticExpression.Call
                {
                    DisplayName: "GetValueOrDefault",
                    InlinedAccessor: InlinedAccessorKind.Getter,
                    Receiver: { } gvRecv,
                    Arguments.IsEmpty: true
                })
            {
                operand = gvRecv;
                highIsZero = false;
                return true;
            }

            if (expr is SemanticExpression.Unary
                {
                    Operator: "!",
                    Operand: SemanticExpression.Call
                    {
                        DisplayName: "GetValueOrDefault",
                        InlinedAccessor: InlinedAccessorKind.Getter,
                        Receiver: { } negGvRecv,
                        Arguments.IsEmpty: true
                    }
                })
            {
                operand = negGvRecv;
                highIsZero = true;
                return true;
            }

            operand = expr;
            highIsZero = false;
            return false;
        }

        static bool IsUnsafeAsNullableBoolToBool(SemanticExpression expr, out SemanticExpression operand, out bool nonZero)
        {
            if (expr is SemanticExpression.Unary { Operator: "!", Operand: var inner }
                && IsPositiveUnsafeAsNullableBoolToBool(inner, out operand))
            {
                nonZero = false;
                return true;
            }

            if (IsPositiveUnsafeAsNullableBoolToBool(expr, out operand))
            {
                nonZero = true;
                return true;
            }

            operand = expr;
            nonZero = false;
            return false;
        }

        static bool IsPositiveUnsafeAsNullableBoolToBool(SemanticExpression expr, out SemanticExpression operand)
        {
            operand = expr;
            if (expr is SemanticExpression.Call
                {
                    Method: { Name: "As", DeclaringType.Name: "Unsafe" },
                    Arguments: [var arg],
                    Type: var retType
                }
                && IsBoolType(retType))
            {
                var target = UnwrapRefAndUnsafeAsRef(arg);
                if (IsNullableBoolConstraint(target.Type, out _))
                {
                    operand = target;
                    return true;
                }
            }

            return false;
        }

        static SemanticExpression UnwrapRefAndUnsafeAsRef(SemanticExpression expr)
        {
            while (true)
            {
                if (expr is SemanticExpression.AddressOf addr)
                {
                    expr = addr.Target;
                    continue;
                }

                if (expr is SemanticExpression.Unary { Operator: "ref" or "in" or "&" or "addr_of", Operand: var op })
                {
                    expr = op;
                    continue;
                }

                if (expr is SemanticExpression.Call
                    {
                        Method: { Name: "AsRef", DeclaringType.Name: "Unsafe" },
                        Arguments: [var inner]
                    })
                {
                    expr = inner;
                    continue;
                }

                return expr;
            }
        }

        static bool IsRawMask255Compare(SemanticExpression expr, out SemanticExpression operand, out bool nonZero)
        {
            operand = expr;
            nonZero = false;
            if (expr is not SemanticExpression.Binary { Operator: "==" or "!=" } cmp)
            {
                return false;
            }

            SemanticExpression masked;
            if (SemanticConstants.TryInt64(cmp.Right, out var rc) && rc == 0)
            {
                masked = cmp.Left;
            }
            else if (SemanticConstants.TryInt64(cmp.Left, out var lc) && lc == 0)
            {
                masked = cmp.Right;
            }
            else
            {
                return false;
            }

            if (PeelIntConversions(masked) is SemanticExpression.Binary { Operator: "&" } band)
            {
                if (SemanticConstants.TryInt64(band.Right, out var mr) && mr == 255)
                {
                    operand = band.Left;
                    nonZero = cmp.Operator == "!=";
                    return true;
                }

                if (SemanticConstants.TryInt64(band.Left, out var ml) && ml == 255)
                {
                    operand = band.Right;
                    nonZero = cmp.Operator == "!=";
                    return true;
                }
            }

            return false;
        }

        static bool IsMask255OrHasValueTest(SemanticExpression expr, out SemanticExpression operand, out bool nonZero)
        {
            if (IsRawMask255Compare(expr, out operand, out nonZero)
                || IsUnsafeAsNullableBoolToBool(expr, out operand, out nonZero))
            {
                return true;
            }

            if (expr is SemanticExpression.Call { DisplayName: "get_HasValue", Receiver: { } recv, Arguments.IsEmpty: true })
            {
                operand = recv;
                nonZero = true;
                return true;
            }

            if (expr is SemanticExpression.Unary
                {
                    Operator: "!",
                    Operand: SemanticExpression.Call { DisplayName: "get_HasValue", Receiver: { } negRecv, Arguments.IsEmpty: true }
                })
            {
                operand = negRecv;
                nonZero = false;
                return true;
            }

            operand = expr;
            nonZero = false;
            return false;
        }
    }

    private static HashSet<int> Flags(StructuredStatement.Block body, bool returnsBool)
    {
        var counts = StructuredExpressionWalk.CountLocals(body);
        var candidates = StructuredExpressionWalk.All(body)
            .OfType<SemanticExpression.Local>()
            .GroupBy(local => local.Id)
            .Where(group => group.Key < SemanticLocalRenumbering.NestedBase
                && group.All(local => IsRegisterType(local.Type))
                && group.Any(local => !IsBoolType(local.Type)))
            .Select(group => group.Key)
            .ToHashSet();
        while (candidates.Count > 0)
        {
            var checker = new Checker(candidates, returnsBool);
            checker.Block(body);
            var rejected = candidates
                .Where(id => checker.Defined.Contains(id) is false
                    || checker.Rejected.Contains(id)
                    || checker.Accounted.GetValueOrDefault(id) != counts.GetValueOrDefault(id))
                .ToList();
            if (rejected.Count == 0)
            {
                break;
            }

            candidates.ExceptWith(rejected);
        }

        return candidates;
    }

    private static TypeConstraint Bool(SemanticExpression expression) =>
        new TypeConstraint.Integer(1, Signedness.Unsigned, expression.Evidence);

    /// <summary>
    /// 能当候选的局部类型：整数（非 char）、寄存器合并留下的 Conflict / Unknown、指针。浮点、结构体、引用不收——
    /// 候选资格只看定义与出现，IR 上的类型本来就只是寄存器的宽度。
    /// </summary>
    private static bool IsRegisterType(TypeConstraint type) =>
        type is TypeConstraint.Integer { IsCharacter: false }
            or TypeConstraint.Conflict
            or TypeConstraint.Unknown
            or TypeConstraint.NativePointer;

    private static bool IsBoolType(TypeConstraint? type) =>
        type is TypeConstraint.Integer { Width: 1 }
            or TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Boolean" } };

    private static bool IsComparison(string operation) =>
        operation is "==" or "!=" or "<" or "<=" or ">" or ">=" or "<u" or "<=u" or ">u" or ">=u" or "&&" or "||";

    private static bool IsBit(SemanticExpression expression, long bit) =>
        expression is SemanticExpression.Constant { Value: bool truth } ? (truth ? 1 : 0) == bit
            : SemanticConstants.TryInt64(expression, out var value) && value == bit;

    /// <summary>
    /// 剥掉布尔值外面的宽度转换与 bool 返回位上的 <c>abi.return_cast</c>（返回 bool 时调用方只看低位）。
    /// 里面不是布尔值的不剥：<c>(bool)obj</c> 的 cast 是拆箱，剥掉就成了拿 object 当条件。
    /// </summary>
    private static SemanticExpression StripExtensions(SemanticExpression expression, IReadOnlySet<int> flags)
    {
        while (true)
        {
            switch (expression)
            {
                case SemanticExpression.Unary unary when Extensions.Contains(unary.Operator) && IsBoolean(unary.Operand, flags):
                    expression = unary.Operand;
                    continue;
                case SemanticExpression.RuntimeIntrinsic { Name: "abi.return_cast", Arguments: [var inner] } when IsBoolean(inner, flags):
                    expression = inner;
                    continue;
                default:
                    return expression;
            }
        }
    }

    private static bool IsBoolParameter(SemanticExpression.Call call, int index) =>
        !call.ParameterTypes.IsDefaultOrEmpty
        && index < call.ParameterTypes.Length
        && IsBoolType(call.ParameterTypes[index]);

    /// <summary>布尔值（见类注释）；<paramref name="flags"/> 是当前认定为布尔的局部。</summary>
    private static bool IsBoolean(SemanticExpression expression, IReadOnlySet<int> flags) =>
        IsBoolType(expression.Type)
        || expression switch
        {
            SemanticExpression.Constant => IsBit(expression, 0) || IsBit(expression, 1),
            SemanticExpression.RuntimeIntrinsic { Name: "Default" } => true,
            SemanticExpression.Local local => flags.Contains(local.Id),
            SemanticExpression.Binary binary when IsComparison(binary.Operator) => true,
            SemanticExpression.Binary { Operator: "&" or "|" or "^" } binary =>
                IsBoolean(binary.Left, flags) && IsBoolean(binary.Right, flags),
            SemanticExpression.Unary { Operator: "!" } => true,
            SemanticExpression.Unary unary when Extensions.Contains(unary.Operator) => IsBoolean(unary.Operand, flags),
            SemanticExpression.RuntimeIntrinsic { Name: "abi.return_cast", Arguments: [var inner] } => IsBoolean(inner, flags),
            SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect", Arguments: [_, var whenTrue, var whenFalse] } =>
                IsBoolean(whenTrue, flags) && IsBoolean(whenFalse, flags),
            _ => false
        };

    /// <summary>
    /// <c>(E &amp; 1) != 0</c> / <c>== 0</c>、<c>E != 0</c> / <c>== 0</c>（两侧可以套宽度转换），E 是布尔值。
    /// <paramref name="negated"/> 为真表示 <c>== 0</c>，即 !E。
    /// </summary>
    private static bool IsTruthTest(
        SemanticExpression expression,
        IReadOnlySet<int> flags,
        out SemanticExpression tested,
        out bool negated)
    {
        tested = expression;
        negated = false;
        if (expression is not SemanticExpression.Binary { Operator: "==" or "!=" } comparison)
        {
            return false;
        }

        SemanticExpression other;
        if (IsBit(StripExtensions(comparison.Right, flags), 0) && comparison.Right.Type is not TypeConstraint.Float)
        {
            other = StripExtensions(comparison.Left, flags);
        }
        else if (IsBit(StripExtensions(comparison.Left, flags), 0) && comparison.Left.Type is not TypeConstraint.Float)
        {
            other = StripExtensions(comparison.Right, flags);
        }
        else
        {
            return false;
        }

        if (other is SemanticExpression.Binary { Operator: "&" } mask
            && (IsBit(StripExtensions(mask.Right, flags), 1) && IsBoolean(mask.Left, flags)
                || IsBit(StripExtensions(mask.Left, flags), 1) && IsBoolean(mask.Right, flags)))
        {
            tested = IsBit(StripExtensions(mask.Right, flags), 1) ? mask.Left : mask.Right;
        }
        else if (IsBoolean(other, flags) && other.Type is not TypeConstraint.Float)
        {
            tested = other;
        }
        else
        {
            return false;
        }

        negated = comparison.Operator == "==";
        return true;
    }

    /// <summary>
    /// 数候选局部的出现：定义（整颗赋值的目标）与只看真假的位置上的读算「满足」，定义的值不是布尔值的记为拒绝。
    /// 别的出现不计数——与 <see cref="StructuredExpressionWalk.CountLocals"/> 的总数对不上就剔除。
    /// </summary>
    private sealed class Checker(IReadOnlySet<int> flags, bool returnsBool)
    {
        public Dictionary<int, int> Accounted { get; } = [];

        public HashSet<int> Defined { get; } = [];

        public HashSet<int> Rejected { get; } = [];

        public void Block(StructuredStatement.Block block)
        {
            foreach (var statement in block.Statements)
            {
                Statement(statement);
            }
        }

        private void Statement(StructuredStatement statement)
        {
            switch (statement)
            {
                case StructuredStatement.Semantic semantic:
                    Semantic(semantic.Statement);
                    break;
                case StructuredStatement.Block block:
                    Block(block);
                    break;
                case StructuredStatement.If conditional:
                    Truth(conditional.Condition);
                    Block(conditional.Then);
                    if (conditional.Else is { } otherwise)
                    {
                        Block(otherwise);
                    }

                    break;
                case StructuredStatement.While loop:
                    Truth(loop.Condition);
                    Block(loop.Body);
                    break;
                case StructuredStatement.DoWhile loop:
                    Block(loop.Body);
                    Truth(loop.Condition);
                    break;
                case StructuredStatement.For loop:
                    Semantic(loop.Initializer);
                    if (!loop.ExtraInitializers.IsDefaultOrEmpty)
                    {
                        foreach (var extra in loop.ExtraInitializers)
                        {
                            Semantic(extra);
                        }
                    }

                    Truth(loop.Condition);
                    Semantic(loop.Iterator);
                    if (!loop.ExtraIterators.IsDefaultOrEmpty)
                    {
                        foreach (var extra in loop.ExtraIterators)
                        {
                            Semantic(extra);
                        }
                    }

                    Block(loop.Body);
                    break;
                case StructuredStatement.ForEach loop:
                    Scan(loop.Collection);
                    Block(loop.Body);
                    break;
                case StructuredStatement.Using scope:
                    Scan(scope.Initializer);
                    Block(scope.Body);
                    break;
                case StructuredStatement.GotoCase jumped when jumped.CaseValue is not null:
                    Scan(jumped.CaseValue);
                    break;
                case StructuredStatement.Switch selection:
                    Scan(selection.Selector);
                    foreach (var item in selection.Cases)
                    {
                        foreach (var match in item.Matches)
                        {
                            Scan(match);
                        }

                        Block(item.Body);
                    }

                    Block(selection.Default);
                    break;
                case StructuredStatement.Try guarded:
                    Block(guarded.Body);
                    Block(guarded.Handler);
                    if (!guarded.Catches.IsDefaultOrEmpty)
                    {
                        foreach (var clause in guarded.Catches)
                        {
                            if (clause.Filter is { } filter)
                            {
                                Truth(filter);
                            }

                            Block(clause.Body);
                        }
                    }

                    if (guarded.Finally is { } fin)
                    {
                        Block(fin);
                    }

                    break;
            }
        }

        private void Semantic(SemanticStatement statement)
        {
            switch (statement)
            {
                case SemanticStatement.Assign { Target: SemanticExpression.Local local } assign when flags.Contains(local.Id):
                    Count(local.Id);
                    Defined.Add(local.Id);
                    if (!IsBoolean(assign.Value, flags))
                    {
                        Rejected.Add(local.Id);
                    }

                    Truth(assign.Value);
                    break;
                case SemanticStatement.Assign assign:
                    foreach (var child in SemanticExpressionWalk.Children(assign.Target))
                    {
                        Scan(child);
                    }

                    if (IsBoolType(assign.Target.Type))
                    {
                        Truth(assign.Value);
                    }
                    else
                    {
                        Scan(assign.Value);
                    }

                    break;
                case SemanticStatement.Return { Value: { } value } when returnsBool:
                    Truth(value);
                    break;
                default:
                    foreach (var root in SemanticExpressionWalk.Roots(statement))
                    {
                        Scan(root);
                    }

                    break;
            }
        }

        private void Count(int id) => Accounted[id] = Accounted.GetValueOrDefault(id) + 1;

        /// <summary>值位置：本身不算只看真假，只往里找嵌着的只看真假的位置。</summary>
        private void Scan(SemanticExpression expression)
        {
            if (IsTruthTest(expression, flags, out var tested, out _))
            {
                Truth(tested);
                return;
            }

            switch (expression)
            {
                case SemanticExpression.Unary { Operator: "!" } not:
                    Truth(not.Operand);
                    return;
                case SemanticExpression.Binary { Operator: "&&" or "||" } logical:
                    Truth(logical.Left);
                    Truth(logical.Right);
                    return;
                case SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect", Arguments: [var condition, var whenTrue, var whenFalse] }:
                    Truth(condition);
                    Scan(whenTrue);
                    Scan(whenFalse);
                    return;
                case SemanticExpression.Call call:
                    foreach (var part in new[] { call.Receiver, call.StructureReturn })
                    {
                        if (part is not null)
                        {
                            Scan(part);
                        }
                    }

                    for (var index = 0; index < call.Arguments.Length; index++)
                    {
                        if (IsBoolParameter(call, index))
                        {
                            Truth(call.Arguments[index]);
                        }
                        else
                        {
                            Scan(call.Arguments[index]);
                        }
                    }

                    return;
                case SemanticExpression.Lambda:
                    return;
            }

            foreach (var child in SemanticExpressionWalk.Children(expression))
            {
                Scan(child);
            }
        }

        /// <summary>只看真假的位置。</summary>
        private void Truth(SemanticExpression expression)
        {
            if (!IsBoolean(expression, flags))
            {
                Scan(expression);
                return;
            }

            switch (StripExtensions(expression, flags))
            {
                case SemanticExpression.Local local when flags.Contains(local.Id):
                    Count(local.Id);
                    return;
                case SemanticExpression.Binary { Operator: "&" or "|" or "^" or "&&" or "||" } logical
                    when IsBoolean(logical.Left, flags) && IsBoolean(logical.Right, flags):
                    Truth(logical.Left);
                    Truth(logical.Right);
                    return;
                case SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect", Arguments: [var condition, var whenTrue, var whenFalse] }:
                    Truth(condition);
                    Truth(whenTrue);
                    Truth(whenFalse);
                    return;
                case var other:
                    Scan(other);
                    return;
            }
        }
    }

    /// <summary>认定的局部定成 bool；只看真假的位置上的值写成布尔写法；<c>(E &amp; 1) != 0</c> 写回 E。</summary>
    private sealed class Rewriter(IReadOnlySet<int> flags, bool returnsBool)
    {
        public StructuredStatement.Block Block(StructuredStatement.Block block) =>
            block with { Statements = [.. block.Statements.Select(Statement)] };

        private StructuredStatement Statement(StructuredStatement statement) =>
            statement switch
            {
                StructuredStatement.Semantic semantic => semantic with { Statement = Semantic(semantic.Statement) },
                StructuredStatement.Block block => Block(block),
                StructuredStatement.If conditional => conditional with
                {
                    Condition = Truth(Map(conditional.Condition)),
                    Then = Block(conditional.Then),
                    Else = conditional.Else is { } otherwise ? Block(otherwise) : null
                },
                StructuredStatement.While loop => loop with { Condition = Truth(Map(loop.Condition)), Body = Block(loop.Body) },
                StructuredStatement.DoWhile loop => loop with { Body = Block(loop.Body), Condition = Truth(Map(loop.Condition)) },
                StructuredStatement.For loop => loop with
                {
                    Initializer = (SemanticStatement.Assign)Semantic(loop.Initializer),
                    ExtraInitializers = loop.ExtraInitializers.IsDefaultOrEmpty
                        ? loop.ExtraInitializers
                        : [.. loop.ExtraInitializers.Select(e => (SemanticStatement.Assign)Semantic(e))],
                    Condition = Truth(Map(loop.Condition)),
                    Iterator = (SemanticStatement.Assign)Semantic(loop.Iterator),
                    ExtraIterators = loop.ExtraIterators.IsDefaultOrEmpty
                        ? loop.ExtraIterators
                        : [.. loop.ExtraIterators.Select(e => (SemanticStatement.Assign)Semantic(e))],
                    Body = Block(loop.Body)
                },
                StructuredStatement.ForEach loop => loop with { Collection = Map(loop.Collection), Body = Block(loop.Body) },
                StructuredStatement.Using scope => scope with { Initializer = Map(scope.Initializer), Body = Block(scope.Body) },
                StructuredStatement.GotoCase jumped when jumped.CaseValue is not null =>
                    jumped with { CaseValue = Map(jumped.CaseValue) },
                StructuredStatement.Switch selection => selection with
                {
                    Selector = Map(selection.Selector),
                    Cases =
                    [
                        .. selection.Cases.Select(item => item with
                        {
                            Matches = [.. item.Matches.Select(Map)],
                            Body = Block(item.Body)
                        })
                    ],
                    Default = Block(selection.Default)
                },
                StructuredStatement.Try guarded => guarded with
                {
                    Body = Block(guarded.Body),
                    Handler = Block(guarded.Handler),
                    Catches = guarded.Catches.IsDefaultOrEmpty
                        ? guarded.Catches
                        :
                        [
                            .. guarded.Catches.Select(clause => clause with
                            {
                                Filter = clause.Filter is { } f ? Truth(Map(f)) : null,
                                Body = Block(clause.Body)
                            })
                        ],
                    Finally = guarded.Finally is { } fin ? Block(fin) : null
                },
                _ => statement
            };

        private SemanticStatement Semantic(SemanticStatement statement)
        {
            var mapped = SemanticExpressionMap.Map(statement, Node);
            return mapped switch
            {
                SemanticStatement.Assign assign when IsBoolType(assign.Target.Type) => assign with { Value = Truth(assign.Value) },
                SemanticStatement.Return { Value: { } value } returned when returnsBool => returned with { Value = Truth(value) },
                _ => mapped
            };
        }

        private SemanticExpression Map(SemanticExpression expression) => SemanticExpressionMap.Map(expression, Node);

        /// <summary>
        /// 只看真假的位置上的符号位：有符号整数的 <c>x &gt;&gt;u (W - 1)</c>（8/16 位带外层 <c>&amp; 1</c> 以清零提升高位，
        /// 32/64 位有无 <c>&amp; 1</c> 均可）只可能是 0 / 1，就是 <c>x &lt; 0</c>；<c>~x &gt;&gt;u (W - 1)</c> 是 <c>x &gt;= 0</c>。
        /// 操作数是无符号数时不认（那是测最高位）。
        /// </summary>
        private static SemanticExpression? SignBit(SemanticExpression expression)
        {
            var hasMask1 = false;
            var candidate = expression;
            if (candidate is SemanticExpression.Binary { Operator: "&" } mask)
            {
                if (SemanticConstants.TryInt64(mask.Right, out var rm) && rm == 1)
                {
                    candidate = mask.Left;
                    hasMask1 = true;
                }
                else if (SemanticConstants.TryInt64(mask.Left, out var lm) && lm == 1)
                {
                    candidate = mask.Right;
                    hasMask1 = true;
                }
            }

            if (candidate is not SemanticExpression.Binary { Operator: ">>u", Left: var shifted, Right: var amount } shift
                || !SemanticConstants.TryInt64(amount, out var bits))
            {
                return null;
            }

            var inverted = shifted is SemanticExpression.Unary { Operator: "~" };
            var operand = inverted ? ((SemanticExpression.Unary)shifted).Operand : shifted;
            if (operand.Type is not TypeConstraint.Integer { Width: var width, Signedness: Signedness.Signed, IsCharacter: false } integer
                || bits != width - 1
                || width is not (8 or 16 or 32 or 64)
                || width is 8 or 16 && !hasMask1)
            {
                return null;
            }

            return new SemanticExpression.Binary(
                inverted ? ">=" : "<",
                operand,
                new SemanticExpression.Constant(width <= 32 ? 0 : 0L, integer, expression.Evidence),
                new TypeConstraint.Integer(1, Signedness.Unsigned, expression.Evidence),
                expression.Evidence);
        }

        /// <summary>自底向上：局部换类型，<c>(E &amp; 1) != 0</c> 写回 E，逻辑运算与 bool 形参上的值写成布尔写法。</summary>
        private SemanticExpression Node(SemanticExpression expression)
        {
            if (expression is SemanticExpression.Local local && flags.Contains(local.Id))
            {
                return local with { Type = Bool(local) };
            }

            if (IsTruthTest(expression, flags, out var tested, out var negated))
            {
                var value = Truth(tested);
                return negated ? StructuredStatementFactory.Negate(value) : value;
            }

            return expression switch
            {
                SemanticExpression.Unary { Operator: "!" } not => not with { Operand = Truth(not.Operand), Type = Bool(not) },
                SemanticExpression.Binary { Operator: "&&" or "||" } logical => logical with
                {
                    Left = Truth(logical.Left),
                    Right = Truth(logical.Right),
                    Type = Bool(logical)
                },
                SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect", Arguments: [var condition, var whenTrue, var whenFalse] } select =>
                    select with { Arguments = [Truth(condition), whenTrue, whenFalse] },
                SemanticExpression.Call call when !call.ParameterTypes.IsDefaultOrEmpty => call with
                {
                    Arguments = [.. call.Arguments.Select((argument, index) => IsBoolParameter(call, index) ? Truth(argument) : argument)]
                },
                _ => expression
            };
        }

        /// <summary>只看真假的位置上的布尔值写成 bool：去掉宽度转换，0 / 1 写成 false / true，布尔运算与选择定成 bool。</summary>
        private SemanticExpression Truth(SemanticExpression expression)
        {
            if (SignBit(StripExtensions(expression, flags)) is { } sign)
            {
                return sign;
            }

            // bool 返回位上的值还包着一层 ABI 返回转换。
            if (expression is SemanticExpression.RuntimeIntrinsic { Name: "abi.return_cast", Arguments: [var returned] } cast
                && SignBit(StripExtensions(returned, flags)) is { } returnedSign)
            {
                return cast with { Arguments = [returnedSign] };
            }

            if (!IsBoolean(expression, flags))
            {
                return expression;
            }

            var value = StripExtensions(expression, flags);
            return value switch
            {
                SemanticExpression.Constant or SemanticExpression.RuntimeIntrinsic { Name: "Default" } =>
                    new SemanticExpression.Constant(IsBit(value, 1), Bool(value), value.Evidence),
                SemanticExpression.Binary { Operator: "&" } mask when IsBit(StripExtensions(mask.Right, flags), 1) => Truth(mask.Left),
                SemanticExpression.Binary { Operator: "&" } mask when IsBit(StripExtensions(mask.Left, flags), 1) => Truth(mask.Right),
                SemanticExpression.Binary { Operator: "&" or "|" or "^" } logical => logical with
                {
                    Left = Truth(logical.Left),
                    Right = Truth(logical.Right),
                    Type = Bool(logical)
                },
                SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect", Arguments: [var condition, var whenTrue, var whenFalse] } select =>
                    select with { Arguments = [Truth(condition), Truth(whenTrue), Truth(whenFalse)], Type = Bool(select) },
                _ when IsBoolType(value.Type) => value,
                _ => value with { Type = Bool(value) }
            };
        }
    }
}
