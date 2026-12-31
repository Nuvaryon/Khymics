using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 把「条件为真写 0/1，否则写 0」收成一次逻辑与。
///
/// il2cpp 把 <c>bool x = a != null &amp;&amp; b != null</c> 编成：
/// <c>if (a != null) x = (b != null) ? 1 : 0; else x = 0</c>。
/// 两边都是布尔值时，源码写的就是短路与，不是两次赋值。随后的
/// <c>x &amp; 1</c>、<c>(c ? 1 : 0) &amp; x</c> 也是同一套 0/1 习惯，一并收掉。
///
/// 整数 <c>if (c) n = k; else n = 0</c> 不收——那是 <c>c ? k : 0</c>，不是逻辑运算。
/// </summary>
public sealed class BooleanConjunctAssignPass : IStructuredResugaringPass
{
    public StructuredStatement.Block Rewrite(
        StructuredStatement.Block body,
        StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        return RewriteBlock(body, []);
    }

    private static StructuredStatement.Block RewriteBlock(
        StructuredStatement.Block block,
        HashSet<int> boolLocals)
    {
        var output = new List<StructuredStatement>(block.Statements.Length);
        foreach (var statement in block.Statements)
        {
            if (statement is StructuredStatement.Label)
            {
                // 任意 goto 可带非布尔值落到标签处：在汇合标签处保守清空 boolLocals。
                boolLocals.Clear();
                output.Add(statement);
                continue;
            }

            var rewritten = RewriteStatement(statement, boolLocals);
            if (rewritten is StructuredStatement.Block nested)
            {
                foreach (var item in nested.Statements)
                {
                    output.Add(item);
                    Remember(item, boolLocals);
                }

                continue;
            }

            output.Add(rewritten);
            Remember(rewritten, boolLocals);
        }

        return StructuredStatementFactory.Block(output);
    }

    private static StructuredStatement RewriteStatement(
        StructuredStatement statement,
        HashSet<int> boolLocals)
    {
        switch (statement)
        {
            case StructuredStatement.Semantic semantic:
                return semantic with
                {
                    Statement = RewriteSemantic(semantic.Statement, boolLocals)
                };
            case StructuredStatement.Block block:
                return RewriteBlock(block, boolLocals);
            case StructuredStatement.If conditional:
            {
                var cond = RewriteExpression(conditional.Condition, boolLocals);
                var thenLocals = new HashSet<int>(boolLocals);
                var thenBlock = RewriteBlock(conditional.Then, thenLocals);
                var elseLocals = new HashSet<int>(boolLocals);
                var elseBlock = conditional.Else is null ? null : RewriteBlock(conditional.Else, elseLocals);
                var merged = Conjunct(
                    conditional with { Condition = cond, Then = thenBlock, Else = elseBlock },
                    boolLocals);
                if (!ReferenceEquals(merged, conditional) && merged is not StructuredStatement.If)
                {
                    return merged;
                }

                // 汇合点处仅保留两条分支均仍为布尔的局部。
                boolLocals.IntersectWith(thenLocals);
                boolLocals.IntersectWith(elseLocals);
                return merged;
            }
            case StructuredStatement.While loop:
            {
                // 循环体可能在下一轮覆写局部为非布尔值：进入循环前先杀死循环体内所有被写局部。
                KillWrittenLocals(loop.Body, boolLocals);
                var cond = RewriteExpression(loop.Condition, boolLocals);
                var body = RewriteBlock(loop.Body, [.. boolLocals]);
                return loop with { Condition = cond, Body = body };
            }
            case StructuredStatement.DoWhile loop:
            {
                KillWrittenLocals(loop.Body, boolLocals);
                var body = RewriteBlock(loop.Body, [.. boolLocals]);
                var cond = RewriteExpression(loop.Condition, boolLocals);
                return loop with { Condition = cond, Body = body };
            }
            case StructuredStatement.For loop:
            {
                var init = RewriteAssign(loop.Initializer, boolLocals);
                var extraInits = RewriteAssigns(loop.ExtraInitializers, boolLocals);
                KillWrittenLocals(loop, boolLocals);
                var loopLocals = new HashSet<int>(boolLocals);
                var cond = RewriteExpression(loop.Condition, loopLocals);
                var iter = RewriteAssign(loop.Iterator, loopLocals);
                var extraIters = RewriteAssigns(loop.ExtraIterators, loopLocals);
                var body = RewriteBlock(loop.Body, loopLocals);
                return loop with
                {
                    Initializer = init,
                    ExtraInitializers = extraInits,
                    Condition = cond,
                    Iterator = iter,
                    ExtraIterators = extraIters,
                    Body = body
                };
            }
            case StructuredStatement.ForEach loop:
            {
                var collection = RewriteExpression(loop.Collection, boolLocals);
                KillWrittenLocals(loop, boolLocals);
                var body = RewriteBlock(loop.Body, [.. boolLocals]);
                return loop with { Collection = collection, Body = body };
            }
            case StructuredStatement.Using scope:
            {
                var init = RewriteExpression(scope.Initializer, boolLocals);
                boolLocals.Remove(scope.Resource.Id);
                var body = RewriteBlock(scope.Body, [.. boolLocals]);
                KillWrittenLocals(scope.Body, boolLocals);
                return scope with { Initializer = init, Body = body };
            }
            case StructuredStatement.Switch selection:
            {
                var selector = RewriteExpression(selection.Selector, boolLocals);
                var cases = selection.Cases
                    .Select(item => item with
                    {
                        Matches = [.. item.Matches.Select(match => RewriteExpression(match, boolLocals))],
                        Body = RewriteBlock(item.Body, [.. boolLocals])
                    })
                    .ToImmutableArray();
                var fallback = RewriteBlock(selection.Default, [.. boolLocals]);
                KillWrittenLocals(selection, boolLocals);
                return selection with { Selector = selector, Cases = cases, Default = fallback };
            }
            case StructuredStatement.Try guarded:
            {
                var bodyLocals = new HashSet<int>(boolLocals);
                var body = RewriteBlock(guarded.Body, bodyLocals);
                KillWrittenLocals(guarded.Body, boolLocals);
                var handler = RewriteBlock(guarded.Handler, [.. boolLocals]);
                var catches = guarded.Catches.IsDefaultOrEmpty
                    ? guarded.Catches
                    : [.. guarded.Catches.Select(c => c with
                    {
                        Filter = c.Filter is { } f ? RewriteExpression(f, boolLocals) : null,
                        Body = RewriteBlock(c.Body, [.. boolLocals])
                    })];
                KillWrittenLocals(guarded, boolLocals);
                var fin = guarded.Finally is { } finBlock ? RewriteBlock(finBlock, [.. boolLocals]) : null;
                return guarded with { Body = body, Handler = handler, Catches = catches, Finally = fin };
            }
            default:
                return statement;
        }
    }

    private static StructuredStatement Conjunct(
        StructuredStatement.If conditional,
        HashSet<int> boolLocals)
    {
        if (conditional.Else is null
            || !IsBoolean(conditional.Condition, boolLocals)
            || !TrySoleAssign(conditional.Then, out var thenTarget, out var thenValue)
            || !TrySoleAssign(conditional.Else, out var elseTarget, out var elseValue)
            || !SameStorage(thenTarget, elseTarget)
            || !CanEvaluateTargetBeforeCondition(thenTarget, conditional.Condition)
            || IsNonBooleanValueType(thenTarget.Type)
            || IsNonBooleanValueType(elseTarget.Type))
        {
            return conditional;
        }

        var thenZero = IsLiteral(thenValue, 0);
        var elseZero = IsLiteral(elseValue, 0);
        if (thenZero == elseZero)
        {
            return conditional;
        }

        var taken = thenZero ? elseValue : thenValue;
        if (!TryBoolean(taken, boolLocals, out var flag))
        {
            return conditional;
        }

        var condition = thenZero
            ? StructuredStatementFactory.Negate(conditional.Condition)
            : conditional.Condition;
        var value = flag is null
            ? condition
            : And(condition, flag, thenValue.Evidence.Union(elseValue.Evidence));
        return new StructuredStatement.Semantic(
            new SemanticStatement.Assign(thenTarget, value, conditional.Evidence),
            conditional.Evidence);
    }

    private static bool TrySoleAssign(
        StructuredStatement.Block block,
        out SemanticExpression target,
        out SemanticExpression value)
    {
        target = default!;
        value = default!;
        if (block.Statements.Length != 1
            || block.Statements[0] is not StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Assign assign
            })
        {
            return false;
        }

        target = assign.Target;
        value = assign.Value;
        return true;
    }

    private static SemanticStatement.Assign RewriteAssign(
        SemanticStatement.Assign assign,
        HashSet<int> boolLocals) =>
        RewriteSemantic(assign, boolLocals) is SemanticStatement.Assign mapped ? mapped : assign;

    private static ImmutableArray<SemanticStatement.Assign> RewriteAssigns(
        ImmutableArray<SemanticStatement.Assign> assigns,
        HashSet<int> boolLocals) =>
        assigns.IsDefaultOrEmpty
            ? assigns
            : [.. assigns.Select(item => RewriteAssign(item, boolLocals))];

    private static SemanticStatement RewriteSemantic(
        SemanticStatement statement,
        HashSet<int> boolLocals) =>
        statement switch
        {
            SemanticStatement.Assign assign => assign with
            {
                Value = RewriteExpression(assign.Value, boolLocals)
            },
            SemanticStatement.Expression expression => expression with
            {
                Value = RewriteExpression(expression.Value, boolLocals)
            },
            SemanticStatement.Return { Value: { } value } returned => returned with
            {
                Value = RewriteExpression(value, boolLocals)
            },
            SemanticStatement.Throw thrown => thrown with
            {
                Value = RewriteExpression(thrown.Value, boolLocals)
            },
            _ => statement
        };

    private static SemanticExpression RewriteExpression(
        SemanticExpression expression,
        HashSet<int> boolLocals)
    {
        var rewritten = expression switch
        {
            SemanticExpression.Binary binary => binary with
            {
                Left = RewriteExpression(binary.Left, boolLocals),
                Right = RewriteExpression(binary.Right, boolLocals)
            },
            SemanticExpression.Unary unary => unary with
            {
                Operand = RewriteExpression(unary.Operand, boolLocals)
            },
            SemanticExpression.Call call => call with
            {
                Receiver = call.Receiver is { } receiver
                    ? RewriteExpression(receiver, boolLocals)
                    : null,
                Arguments = [.. call.Arguments.Select(argument =>
                    RewriteExpression(argument, boolLocals))]
            },
            SemanticExpression.RuntimeIntrinsic intrinsic => intrinsic with
            {
                Arguments = [.. intrinsic.Arguments.Select(argument =>
                    RewriteExpression(argument, boolLocals))]
            },
            SemanticExpression.Field { Receiver: { } receiver } field => field with
            {
                Receiver = RewriteExpression(receiver, boolLocals)
            },
            SemanticExpression.ArrayElement element => element with
            {
                Array = RewriteExpression(element.Array, boolLocals),
                Index = RewriteExpression(element.Index, boolLocals),
                Second = element.Second is { } trailing ? RewriteExpression(trailing, boolLocals) : null,
                ExtraIndices = element.ExtraIndices.IsDefaultOrEmpty
                    ? element.ExtraIndices
                    : [.. element.ExtraIndices.Select(extra => RewriteExpression(extra, boolLocals))]
            },
            SemanticExpression.NewObject created => created with
            {
                Arguments = [.. created.Arguments.Select(argument =>
                    RewriteExpression(argument, boolLocals))]
            },
            _ => expression
        };

        if (TrySelectBits(rewritten, out var condition, out var whenTrueIsOne)
            && IsBoolean(condition, boolLocals))
        {
            return whenTrueIsOne
                ? condition
                : StructuredStatementFactory.Negate(condition);
        }

        if (rewritten is SemanticExpression.Unary
            {
                Operator: "zero_extend" or "sign_extend" or "truncate" or "int_convert" or "uint_convert",
                Operand: { } inner
            }
            && IsBoolean(inner, boolLocals))
        {
            return inner;
        }

        if (rewritten is not SemanticExpression.Binary { Operator: "&" or "|" or "^" } bits)
        {
            return rewritten;
        }

        if (bits.Operator is "&" or "^"
            && IsLiteral(bits.Right, 1)
            && IsBoolean(bits.Left, boolLocals))
        {
            return bits.Operator == "&"
                ? bits.Left
                : StructuredStatementFactory.Negate(bits.Left);
        }

        if (bits.Operator is "&" or "^"
            && IsLiteral(bits.Left, 1)
            && IsBoolean(bits.Right, boolLocals))
        {
            return bits.Operator == "&"
                ? bits.Right
                : StructuredStatementFactory.Negate(bits.Right);
        }

        // 仅当右操作数绝无副作用且不会抛异常时，非短路 `a & b` / `a | b` 才等价于短路 `a && b` / `a || b`；
        // 否则会把 `flag |= TryApply();` 错改写成短路 `||` 导致跳过 `TryApply()` 的副作用！
        if (bits.Operator is "&" or "|"
            && IsBoolean(bits.Left, boolLocals)
            && IsBoolean(bits.Right, boolLocals)
            && IsPureAndNonThrowing(bits.Right))
        {
            return bits with
            {
                Operator = bits.Operator == "&" ? "&&" : "||",
                Type = Bool(bits.Evidence)
            };
        }

        return rewritten;
    }

    private static bool IsPureAndNonThrowing(SemanticExpression expression) =>
        SemanticExpressionWalk.All(expression).All(node => node switch
        {
            SemanticExpression.Constant => true,
            SemanticExpression.Local { Type: not TypeConstraint.ManagedByRef } => true,
            SemanticExpression.Parameter { Type: not TypeConstraint.ManagedByRef } => true,
            SemanticExpression.Binary { Operator: "/" or "%" or "/u" or "%u" or "div" or "rem" or "udiv" or "urem" or "sdiv" or "srem" or "div.un" or "rem.un" } binary =>
                binary.Operator is "/" or "%" or "div" or "rem"
                && binary.Type is TypeConstraint.Float,
            SemanticExpression.Binary => true,
            SemanticExpression.Unary unary =>
                !SemanticAliasing.IsMutatingUnary(unary)
                && !SemanticAliasing.IsAddressTakenUnary(unary)
                && unary.Operator is not ("cast" or "unbox" or "unbox_any" or "box" or "deref" or "*" or "checked_cast"),
            // 静态字段读可能触发 .cctor 静态构造函数，不能跨短路省略！
            SemanticExpression.Field { IsStatic: false, Receiver: { Type: TypeConstraint.ManagedValue } } => true,
            SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.Parameter { Index: -1 } } => true,
            SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect" or "Default" } => true,
            _ => false
        });

    /// <summary>
    /// 0/1 选择或已经是布尔的值。字面量 1 表示恒真（合成 <c>c &amp;&amp; true</c> 时丢掉），
    /// 用 <c>null</c> 表示。
    /// </summary>
    private static bool TryBoolean(
        SemanticExpression expression,
        HashSet<int> boolLocals,
        out SemanticExpression? value)
    {
        value = null;
        var current = PeelConversions(expression);
        if (IsLiteral(current, 1))
        {
            return true;
        }

        if (TrySelectBits(current, out var condition, out var whenTrueIsOne)
            && IsBoolean(condition, boolLocals))
        {
            value = whenTrueIsOne
                ? condition
                : StructuredStatementFactory.Negate(condition);
            return true;
        }

        if (!IsBoolean(current, boolLocals))
        {
            return false;
        }

        value = current;
        return true;
    }

    private static bool IsNonBooleanValueType(TypeConstraint type) =>
        type is TypeConstraint.Enum
            or TypeConstraint.ManagedValue { Type.Name: not "Boolean" };

    private static bool TrySelectBits(
        SemanticExpression expression,
        out SemanticExpression condition,
        out bool whenTrueIsOne)
    {
        condition = default!;
        whenTrueIsOne = true;
        if (IsNonBooleanValueType(expression.Type)
            || expression is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "ssa.select",
                Arguments: [var test, var whenTrue, var whenFalse]
            }
            || !IsLiteral(whenTrue, out var trueValue)
            || !IsLiteral(whenFalse, out var falseValue)
            || trueValue == falseValue
            || trueValue is not (0 or 1)
            || falseValue is not (0 or 1))
        {
            return false;
        }

        condition = test;
        whenTrueIsOne = trueValue == 1;
        return true;
    }

    private static SemanticExpression PeelConversions(SemanticExpression expression)
    {
        for (var depth = 0; depth < 4; depth++)
        {
            if (expression is not SemanticExpression.Unary unary || !IsLosslessBooleanConversion(unary))
            {
                return expression;
            }

            expression = unary.Operand;
        }

        return expression;
    }

    private static bool IsLosslessBooleanConversion(SemanticExpression.Unary unary) =>
        unary.Operator switch
        {
            "int_convert" or "uint_convert" or "zero_extend" =>
                unary.Type is TypeConstraint.Integer { Width: >= 1 },
            "sign_extend" =>
                unary.Type is TypeConstraint.Integer { Width: >= 1 }
                && unary.Operand.Type is TypeConstraint.Integer { Width: > 1 },
            "cast" =>
                unary.Type is TypeConstraint.Integer { IsCharacter: false } dst
                && unary.Operand.Type is TypeConstraint.Integer { IsCharacter: false } src
                && dst.Width >= src.Width
                && (dst.Signedness == src.Signedness
                    || (src.Width == 1 && src.Signedness == Signedness.Unsigned)),
            _ => false
        };

    private static bool IsBoolean(SemanticExpression expression, HashSet<int> boolLocals) =>
        ConditionMergePass.IsBooleanValued(expression)
        || expression is SemanticExpression.Local local && boolLocals.Contains(local.Id);

    private static void Remember(StructuredStatement statement, HashSet<int> boolLocals)
    {
        // 通过 &/ref/out/AddressOf/NewObject/未知签名调用 按地址传出的局部可能被写入非 0/1 整数值，立即失效。
        if (statement is StructuredStatement.Semantic { Statement: var sem })
        {
            var aliasedLocals = new HashSet<int>();
            var aliasedParams = new HashSet<int>();
            SemanticAliasing.ScanStatement(sem, AliasPinOptions.ForStructuringAliasPinning, aliasedLocals, aliasedParams);
            boolLocals.ExceptWith(aliasedLocals);
        }

        if (statement is not StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local local,
                    Value: { } value
                }
            })
        {
            return;
        }

        if (IsBoolean(value, boolLocals))
        {
            boolLocals.Add(local.Id);
        }
        else
        {
            // 流敏感失效：同一局部被改写成非布尔整数（如 `x = GetCount()`）后必须移出 boolLocals，
            // 否则后续 `x & 1` / `x ^ 1` 会被错误改写为 `x` / `!x`！
            boolLocals.Remove(local.Id);
        }
    }

    private static void KillWrittenLocals(StructuredStatement statement, HashSet<int> boolLocals)
    {
        if (boolLocals.Count == 0)
        {
            return;
        }

        var aliasedLocals = new HashSet<int>();
        var aliasedParams = new HashSet<int>();
        SemanticAliasing.CollectAliased(statement, AliasPinOptions.ForStructuringAliasPinning, aliasedLocals, aliasedParams);
        boolLocals.ExceptWith(aliasedLocals);

        foreach (var node in StructuredExpressionWalk.All(statement))
        {
            if (node is SemanticExpression.Local local && StructuredLocalWrites.Writes(statement, local.Id))
            {
                boolLocals.Remove(local.Id);
            }
        }
    }

    private static SemanticExpression And(
        SemanticExpression left,
        SemanticExpression right,
        EvidenceSet evidence) =>
        new SemanticExpression.Binary(
            "&&",
            left,
            right,
            Bool(evidence),
            evidence.Union(left.Evidence).Union(right.Evidence));

    private static TypeConstraint Bool(EvidenceSet evidence) =>
        new TypeConstraint.Integer(1, Signedness.Unsigned, evidence);

    private static bool IsLiteral(SemanticExpression expression, long expected) =>
        IsLiteral(expression, out var value) && value == expected;

    private static bool IsLiteral(SemanticExpression expression, out long value)
    {
        value = 0;
        if (expression is not SemanticExpression.Constant { Value: { } raw })
        {
            return false;
        }

        if (raw is bool flag)
        {
            value = flag ? 1 : 0;
            return true;
        }

        return SemanticConstants.TryInt64(raw, out value);
    }

    private static bool SameStorage(SemanticExpression left, SemanticExpression right) =>
        (left, right) switch
        {
            (SemanticExpression.Local first, SemanticExpression.Local second) =>
                first.Id == second.Id,
            (SemanticExpression.Field first, SemanticExpression.Field second) =>
                Model.FieldKey.TokenCompatibleEquals(first.Key, second.Key)
                && first.IsStatic == second.IsStatic
                && (first.Receiver is null && second.Receiver is null
                    || first.Receiver is { } leftReceiver
                        && second.Receiver is { } rightReceiver
                        && SameStorage(leftReceiver, rightReceiver)),
            (SemanticExpression.Parameter first, SemanticExpression.Parameter second) =>
                first.Index == second.Index,
            (SemanticExpression.ArrayElement first, SemanticExpression.ArrayElement second) =>
                IsPureAndNonThrowing(first.Array)
                && IsPureAndNonThrowing(first.Index)
                && (first.Second is null || IsPureAndNonThrowing(first.Second))
                && (first.ExtraIndices.IsDefaultOrEmpty || first.ExtraIndices.All(IsPureAndNonThrowing))
                && SameStorage(first.Array, second.Array)
                && StructuralEquality.Equal(first.Index, second.Index)
                && ((first.Second is null && second.Second is null)
                    || (first.Second is { } s1 && second.Second is { } s2 && StructuralEquality.Equal(s1, s2)))
                && first.ExtraIndices.Length == second.ExtraIndices.Length
                && first.ExtraIndices.Zip(second.ExtraIndices, StructuralEquality.Equal).All(eq => eq),
            _ => false
        };

    private static bool CanEvaluateTargetBeforeCondition(SemanticExpression target, SemanticExpression condition)
    {
        if (target is SemanticExpression.Local { Type: not TypeConstraint.ManagedByRef })
        {
            return true;
        }

        var condStatement = new SemanticStatement.Expression(condition, condition.Evidence);
        foreach (var node in SemanticExpressionWalk.All(target))
        {
            if (node is SemanticExpression.Local local && StructuredLocalWrites.Writes(condStatement, local.Id))
            {
                return false;
            }

            if (node is SemanticExpression.Parameter param
                && StructuredLocalWrites.Writes(condStatement, expr => expr is SemanticExpression.Parameter p && p.Index == param.Index))
            {
                return false;
            }
        }

        if (!IsPureAndNonThrowing(target))
        {
            return IsPureAndNonThrowing(condition);
        }

        return SemanticExpressionWalk.All(condition).All(node => node switch
        {
            SemanticExpression.Call call => KnownPureCalls.IsPure(call) || KnownPureCalls.IsReadOnly(call) || call.InlinedAccessor == InlinedAccessorKind.Getter,
            SemanticExpression.NewObject created => KnownPureCalls.IsPure(created),
            SemanticExpression.NewArray or SemanticExpression.Await or SemanticExpression.Lambda or SemanticExpression.AddressOf => false,
            SemanticExpression.Unary unary => !SemanticAliasing.IsMutatingUnary(unary) && !SemanticAliasing.IsAddressTakenUnary(unary),
            _ => true
        });
    }
}
