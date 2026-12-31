using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 去掉 for 外面与它首轮测试相同的守卫：<c>if (shards.Count &gt;= 1) { for (int i = 0; i &lt; shards.Count; i++) { … } }</c>
/// （g3 RFShard.SetShardNeibs）。clang 把 for 旋转成「守卫 + do-while」，<see cref="ForLoopResugaringPass"/> 借守卫把 do-while 写回 for（首轮测试
/// 由守卫保证成立），守卫却留着——机器码只测一次，现在的写法反而多求值一次上界。
/// <para>
/// 判据：if 没有 else，then 里只有这一条 for；for 的初值是计数器 = 整数常数 c0，守卫与「循环条件里的计数器换成 c0」是同一个比较
/// （两边按整数边界规范化：<c>n &gt;= 1</c>、<c>0 &lt; n</c>、<c>n &gt; 0</c> 是同一个；不等号另一侧去掉宽度转换后结构相同），守卫不读计数器。
/// 去掉守卫后首轮测试就是原来那次守卫的求值（初值只写计数器，读到的东西不变），条件为假时一圈都不跑，与原来一样。判据不看名字。
/// </para>
/// </summary>
public sealed class StructuredRedundantForGuardPass : IStructuredResugaringPass
{
    public StructuredStatement.Block Rewrite(StructuredStatement.Block body, StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        var changed = false;
        var liveness = new StructuredLiveness(body);

        StructuredStatement.Block Visit(StructuredStatement.Block block) =>
            block with { Statements = [.. block.Statements.Select(Statement)] };

        StructuredStatement Statement(StructuredStatement original)
        {
            var statement = StructuredRewrite.MapChildren(original, JumpScope.Root(null), (child, _) => Visit(child));
            if (TrailingContinueGuard(statement, original, liveness) is { } unguarded)
            {
                changed = true;
                return unguarded;
            }

            // `if (c) { for … }`，或臂删空之后的 `if (!c) { } else { for … }`（守卫是条件的否定）。
            var (guard, loop) = statement switch
            {
                StructuredStatement.If { Else: null or { Statements.IsEmpty: true }, Then.Statements: [StructuredStatement.For only], Condition: var test } => (test, only),
                StructuredStatement.If { Then.Statements.IsEmpty: true, Else.Statements: [StructuredStatement.For only], Condition: var test } when Negated(test) is { } negated => (negated, only),
                _ => ((SemanticExpression?)null, (StructuredStatement.For?)null)
            };
            if (guard is not null
                && loop is not null
                && FirstTest(loop, original, liveness) is { } isFirstTest)
            {
                if (isFirstTest(guard))
                {
                    changed = true;
                    return loop;
                }

                // `if (A && B) { for … }`，B 是首轮测试（RFShard 末尾的 `type == ByMesh && shards.Count >= 1`）：A 为真时 for 自己测 B，只留 A。
                if (guard is SemanticExpression.Binary { Operator: "&&", Left: var kept, Right: var last } && isFirstTest(last))
                {
                    changed = true;
                    return new StructuredStatement.If(kept, new StructuredStatement.Block([loop], loop.Evidence), null, statement.Evidence);
                }
            }

            return statement;
        }

        var result = Visit(body);
        return changed ? result : body;
    }

    /// <summary>
    /// 判断一个条件是不是 for 的首轮测试：初值是计数器 = 整数常数 c0，循环条件里的计数器换成 c0 之后与它是同一个比较（按整数边界规范化）。
    /// 不是这种 for 时给 null。
    /// </summary>
    private static Func<SemanticExpression, bool>? FirstTest(
        StructuredStatement.For loop,
        StructuredStatement site,
        StructuredLiveness liveness)
    {
        if (!loop.ExtraInitializers.IsDefaultOrEmpty
            || loop.Initializer is not { Target: SemanticExpression.Local counter, Value: SemanticExpression.Constant start }
            || !SemanticConstants.TryInt64(start, out var first)
            || liveness.LiveAfter(site, counter.Id))
        {
            return null;
        }

        var tested = Canonical(SemanticExpressionMap.Map(loop.Condition, node =>
            node is SemanticExpression.Local { Id: var id } && id == counter.Id ? start with { Value = first } : node));
        if (tested is null || !IsSideEffectFreeBound(tested.Value.Operand))
        {
            return null;
        }

        return candidate =>
            !SemanticExpressionWalk.All(candidate).Any(node => node is SemanticExpression.Local { Id: var id } && id == counter.Id)
            && Canonical(candidate) is { } guarded
            && IsSideEffectFreeBound(guarded.Operand)
            && guarded.Upper == tested.Value.Upper
            && guarded.Bound == tested.Value.Bound
            && StructuredEquality.Same(guarded.Operand, tested.Value.Operand);
    }

    /// <summary>
    /// 去掉重复求值前必须确保边界表达式本身无副作用：去掉 <c>if (GetCount() &gt;= 1)</c> 会少调一次 <c>GetCount()</c>。
    /// 仅放行纯值/字段/数组访问、纯运算与标准集合/字符串/Span 的 <c>Count</c>/<c>Length</c> getter。
    /// </summary>
    private static bool IsSideEffectFreeBound(SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.Constant => true,
            SemanticExpression.Local { Type: not TypeConstraint.ManagedByRef } => true,
            SemanticExpression.Parameter { Type: not TypeConstraint.ManagedByRef } => true,
            SemanticExpression.Field field => field.Receiver is null || IsSideEffectFreeBound(field.Receiver),
            SemanticExpression.ArrayElement element =>
                IsSideEffectFreeBound(element.Array)
                && IsSideEffectFreeBound(element.Index)
                && (element.Second is null || IsSideEffectFreeBound(element.Second))
                && (element.ExtraIndices.IsDefaultOrEmpty || element.ExtraIndices.All(IsSideEffectFreeBound)),
            SemanticExpression.Unary unary =>
                !SemanticAliasing.IsMutatingUnary(unary)
                && !SemanticAliasing.IsAddressTakenUnary(unary)
                && unary.Operator is not ("cast" or "unbox" or "unbox_any" or "checked_cast" or "box" or "deref" or "*")
                && IsSideEffectFreeBound(unary.Operand),
            SemanticExpression.Binary { Operator: "/" or "%" or "/u" or "%u" or "div" or "rem" or "udiv" or "urem" or "sdiv" or "srem" or "div.un" or "rem.un" } binary =>
                binary.Operator is "/" or "%" or "div" or "rem"
                && binary.Type is TypeConstraint.Float
                && IsSideEffectFreeBound(binary.Left)
                && IsSideEffectFreeBound(binary.Right),
            SemanticExpression.Binary binary =>
                IsSideEffectFreeBound(binary.Left) && IsSideEffectFreeBound(binary.Right),
            SemanticExpression.Call { Arguments.IsEmpty: true } call =>
                IsPureCollectionCountGetter(call)
                && (call.Receiver is null || IsSideEffectFreeBound(call.Receiver)),
            _ => false
        };

    private static bool IsPureCollectionCountGetter(SemanticExpression.Call call)
    {
        if (call.Method is not { } method || method.Name is not ("get_Count" or "get_Length"))
        {
            return false;
        }

        var ns = method.DeclaringType.Namespace;
        var type = method.DeclaringType.Name;
        return ns == "System" && type is "String" or "Array" or "Span`1" or "ReadOnlySpan`1" or "Memory`1" or "ReadOnlyMemory`1"
            || ns is "System.Collections" or "System.Collections.Generic" or "System.Collections.ObjectModel"
                && type is "List`1" or "Dictionary`2" or "HashSet`1" or "Queue`1" or "Stack`1" or "LinkedList`1"
                    or "SortedList`2" or "SortedDictionary`2" or "SortedSet`1" or "ArrayList" or "Hashtable"
                    or "Collection`1" or "ReadOnlyCollection`1";
    }

    /// <summary>
    /// 循环体以 <c>if (G) continue; for (…) { … }</c> 结尾、G 是这个 for 首轮测试的反面：G 成立时 continue 与 for 一圈不跑都落到这一圈的末尾，
    /// 守卫多余（g2 SeaWaterPlane.AddGridVertices 的 <c>if (coords.Count &lt; 1) continue; for (int j = 0; j &lt; coords.Count; j++)</c>，
    /// 内层 for 旋转留下的守卫写成了 continue）。<c>if (A || G) continue;</c> 只留 A。只认 for 就是循环体本身的最后一句：
    /// 嵌在别的块里时，continue 还跳过那个块后面的语句，落出去却不跳。
    /// </summary>
    private static StructuredStatement? TrailingContinueGuard(
        StructuredStatement statement,
        StructuredStatement original,
        StructuredLiveness liveness)
    {
        var body = statement switch
        {
            StructuredStatement.While loop => loop.Body,
            StructuredStatement.DoWhile loop => loop.Body,
            StructuredStatement.For loop => loop.Body,
            StructuredStatement.ForEach loop => loop.Body,
            _ => null
        };
        var originalBody = original switch
        {
            StructuredStatement.While loop => loop.Body,
            StructuredStatement.DoWhile loop => loop.Body,
            StructuredStatement.For loop => loop.Body,
            StructuredStatement.ForEach loop => loop.Body,
            _ => null
        };
        if (body?.Statements is not [.. var before, StructuredStatement.If { Else: null, Then.Statements: [StructuredStatement.Continue], Condition: var skip } guard, StructuredStatement.For inner]
            || originalBody is null
            || originalBody.Statements.Length != body.Statements.Length
            || FirstTest(inner, originalBody.Statements[^1], liveness) is not { } isFirstTest)
        {
            return null;
        }

        List<StructuredStatement>? statements = null;
        if (Negated(skip) is { } entered && isFirstTest(entered))
        {
            statements = [.. before, inner];
        }
        else if (skip is SemanticExpression.Binary { Operator: "||", Left: var kept, Right: var last } && Negated(last) is { } enteredLast && isFirstTest(enteredLast))
        {
            statements = [.. before, guard with { Condition = kept }, inner];
        }

        if (statements is null)
        {
            return null;
        }

        var rebuilt = body with { Statements = [.. statements] };
        return statement switch
        {
            StructuredStatement.While loop => loop with { Body = rebuilt },
            StructuredStatement.DoWhile loop => loop with { Body = rebuilt },
            StructuredStatement.For loop => loop with { Body = rebuilt },
            StructuredStatement.ForEach loop => loop with { Body = rebuilt },
            _ => null
        };
    }

    /// <summary>一侧是整数常数的大小比较规范成「X &lt; k」（Upper）或「X &gt; k」（!Upper）；X 去掉宽度转换。别的给 null。</summary>
    private static (SemanticExpression Operand, bool Upper, long Bound)? Canonical(SemanticExpression expression)
    {
        if (expression is not SemanticExpression.Binary { Operator: "<" or "<=" or ">" or ">=" } compare
            || !IsSignedIntOrConstant(compare.Left)
            || !IsSignedIntOrConstant(compare.Right))
        {
            return null;
        }

        var (operand, op, constant) = Peel(compare.Right) is SemanticExpression.Constant right && SemanticConstants.TryInt64(right, out var k)
            ? (Peel(compare.Left), compare.Operator, k)
            : Peel(compare.Left) is SemanticExpression.Constant left && SemanticConstants.TryInt64(left, out var j)
                ? (Peel(compare.Right), Mirror(compare.Operator), j)
                : (null, compare.Operator, 0L);
        // 仅允许明确有符号整数（排除 Unsigned / Unknown / Conflict / Enum / NativePointer / Float / Nullable）。
        if (operand is null
            || operand is SemanticExpression.Constant
            || operand.Type is not TypeConstraint.Integer { Signedness: Signedness.Signed, IsCharacter: false }
            || SemanticExpressionWalk.All(compare).Any(node => node is not SemanticExpression.Constant
                && (node.Type is TypeConstraint.Integer { Signedness: Signedness.Unsigned, Width: > 1 }
                    || node.Type is TypeConstraint.Float or TypeConstraint.Unknown or TypeConstraint.Conflict or TypeConstraint.Enum or TypeConstraint.NativePointer)))
        {
            return null;
        }

        return op switch
        {
            "<" => (operand, true, constant),
            "<=" when constant < long.MaxValue => (operand, true, constant + 1),
            ">" => (operand, false, constant),
            ">=" when constant > long.MinValue => (operand, false, constant - 1),
            _ => null
        };

        static bool IsSignedIntOrConstant(SemanticExpression expr) =>
            expr is SemanticExpression.Constant { Value: not bool }
            || expr.Type is TypeConstraint.Integer { Signedness: Signedness.Signed, IsCharacter: false };
    }

    /// <summary>大小比较的否定（仅在安全可翻的整数比较上 <c>!(a &lt; b)</c> → <c>a &gt;= b</c>）；别的给 null。</summary>
    private static SemanticExpression? Negated(SemanticExpression expression) =>
        expression is SemanticExpression.Binary { Operator: "<" or "<=" or ">" or ">=" }
        && StructuredStatementFactory.Negate(expression) is SemanticExpression.Binary inverted
            ? inverted
            : null;

    private static string Mirror(string op) => op switch
    {
        "<" => ">",
        "<=" => ">=",
        ">" => "<",
        ">=" => "<=",
        _ => op
    };

    /// <summary>去掉有符号的加宽（符号扩展、到更宽有符号整数的转换）：比较的值不变。</summary>
    private static SemanticExpression Peel(SemanticExpression expression) =>
        expression is SemanticExpression.Unary
        {
            Operator: "sign_extend" or "cast" or "int_convert",
            Type: TypeConstraint.Integer { Signedness: not Signedness.Unsigned, Width: var outer },
            Operand: { Type: TypeConstraint.Integer { Signedness: not Signedness.Unsigned, Width: var inner } } operand
        } && outer >= inner
            ? Peel(operand)
            : expression;
}
