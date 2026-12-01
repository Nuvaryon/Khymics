using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 结构化之后摊平 il2cpp 插入的空引用检查。
///
/// codegen 在成员访问前写 <c>if (obj == null) raise_null_reference()</c>。
/// 语义层 <see cref="ImplicitCheckFolding"/> 只在失败边仍是 throw helper 时删除；结构化之后
/// 还剩 <c>if (obj != null) { obj.Foo(); … } else { throw }</c>。C# 的 <c>obj.Foo()</c>
/// 自己会抛 <c>NullReferenceException</c>，去掉这层 if 求值位置不变。
///
/// 判据：条件是与 null / 0 比较的对象，失败边是编译器的失败路径（throw helper，外加 spill），
/// 另一臂里第一句非物化语句把同一对象当调用或字段接收者。失败边为空的不是检查：
/// <c>if (obj != null) { obj.Foo(); }</c> 在 obj 为 null 时什么都不做、接着往下走，那是用户自己的判空，
/// 去掉就成了无条件调用。Else 只有赋值没有 throw、第一句是无关调用的，也都不动。
/// </summary>
public sealed class StructuredImplicitNullCheckPass : IStructuredResugaringPass
{
    public StructuredStatement.Block Rewrite(
        StructuredStatement.Block body,
        StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        return RewriteBlock(body);
    }

    private static StructuredStatement.Block RewriteBlock(StructuredStatement.Block block)
    {
        var output = new List<StructuredStatement>(block.Statements.Length);
        var statements = block.Statements;
        for (var index = 0; index < statements.Length; index++)
        {
            var rewritten = RewriteNested(statements[index]);
            if (rewritten is StructuredStatement.If guard
                && TryFlatten(guard, out var body))
            {
                output.AddRange(body.Statements);
                continue;
            }

            if (rewritten is StructuredStatement.If prefix
                && TryDropPrefixFail(prefix, statements, index + 1))
            {
                continue;
            }

            output.Add(rewritten);
        }

        return StructuredStatementFactory.Block(output);
    }

    private static StructuredStatement RewriteNested(StructuredStatement statement) =>
        statement switch
        {
            StructuredStatement.Block nested => RewriteBlock(nested),
            StructuredStatement.If conditional => new StructuredStatement.If(
                conditional.Condition,
                RewriteBlock(conditional.Then),
                conditional.Else is { } otherwise ? RewriteBlock(otherwise) : null,
                conditional.Evidence),
            StructuredStatement.While loop => loop with { Body = RewriteBlock(loop.Body) },
            StructuredStatement.DoWhile loop => loop with { Body = RewriteBlock(loop.Body) },
            StructuredStatement.For loop => loop with { Body = RewriteBlock(loop.Body) },
            StructuredStatement.Switch selection => selection with
            {
                Cases = selection.Cases
                    .Select(item => item with { Body = RewriteBlock(item.Body) })
                    .ToImmutableArray(),
                Default = RewriteBlock(selection.Default)
            },
            StructuredStatement.Try guarded => guarded with
            {
                Body = RewriteBlock(guarded.Body),
                Handler = RewriteBlock(guarded.Handler)
            },
            _ => statement
        };

    private static bool TryFlatten(
        StructuredStatement.If guard,
        out StructuredStatement.Block body)
    {
        body = guard.Then;
        if (StructuredCompilerCheck.IsCompilerFailPath(guard.Else)
            && TryNullCompare(guard.Condition, notNull: true, out var checkedObject)
            && StructuredCompilerCheck.FirstUse(guard.Then) is StructuredStatement.Semantic taken
            && UsesAsReceiver(taken.Statement, checkedObject))
        {
            return true;
        }

        // 失败边为真：if (obj == null) { spill; throw } else { obj.Foo(); }
        if (guard.Else is { } otherwise
            && TryNullCompare(guard.Condition, notNull: false, out checkedObject)
            && StructuredCompilerCheck.IsCompilerFailPath(guard.Then)
            && StructuredCompilerCheck.FirstUse(otherwise) is StructuredStatement.Semantic safe
            && UsesAsReceiver(safe.Statement, checkedObject))
        {
            body = otherwise;
            return true;
        }

        return false;
    }

    /// <summary>
    /// <c>if (obj == null) { throw; } obj.Foo();</c>：检查是前缀，使用在下一句。
    /// 失败臂在 Else、Invoke 沉进下一层 If 的 Then，也是 codegen 的空引用检查。
    /// </summary>
    private static bool TryDropPrefixFail(
        StructuredStatement.If guard,
        ImmutableArray<StructuredStatement> statements,
        int start)
    {
        if (!TryNullCompare(guard.Condition, notNull: false, out var checkedObject)
            || !IsPrefixFail(guard))
        {
            return false;
        }

        return FindReceiverUse(statements, start, checkedObject);
    }

    private static bool IsPrefixFail(StructuredStatement.If guard)
    {
        var thenThrow = StructuredCompilerCheck.IsCompilerFailPath(guard.Then);
        var elseThrow = StructuredCompilerCheck.IsCompilerFailPath(guard.Else);
        var thenIdle = StructuredCompilerCheck.IsEmpty(guard.Then) || IsSpillOnly(guard.Then);
        var elseIdle = StructuredCompilerCheck.IsEmpty(guard.Else) || IsSpillOnly(guard.Else);
        // 两臂都空的 if 什么都不做，删掉无妨；只有 spill 没有 throw 的臂是用户的赋值，不算失败边。
        return thenThrow && elseIdle
            || elseThrow && thenIdle
            || StructuredCompilerCheck.IsEmpty(guard.Else) && StructuredCompilerCheck.IsEmpty(guard.Then);
    }

    private static bool FindReceiverUse(
        ImmutableArray<StructuredStatement> statements,
        int start,
        SemanticExpression checkedObject)
    {
        for (var index = start; index < statements.Length; index++)
        {
            var next = RewriteNested(statements[index]);
            if (next is StructuredStatement.Label
                || StructuredCompilerCheck.IsMaterialization(next)
                || StructuredContinuation.IsInvisible(next))
            {
                continue;
            }

            return LeadsWithReceiverUse(next, checkedObject);
        }

        return false;
    }

    /// <summary>
    /// 去掉检查之后，对象为 null 时第一件可观察的事仍是在它上面调用 / 读字段（C# 在那里抛同一个 NullReferenceException）。
    /// 内层 if：条件本身就把它当接收者，或者条件是纯的、两臂第一句都这样用它。只有一臂用、或者前面还有别的调用，
    /// 对象为 null 时原来抛、去掉之后不抛或先做了别的事（<c>if (value as JProperty != null) { ((JProperty)value).Value… }</c>
    /// 里条件对 null 安全、只有一臂用）。
    /// </summary>
    private static bool LeadsWithReceiverUse(StructuredStatement statement, SemanticExpression receiver) =>
        statement switch
        {
            StructuredStatement.Semantic semantic => UsesAsReceiver(semantic.Statement, receiver),
            StructuredStatement.Block nested => BlockLeadsWithReceiverUse(nested, receiver),
            StructuredStatement.If inner => UsesAsReceiver(inner.Condition, receiver) || EveryArmLeadsWithReceiverUse(inner, receiver),
            _ => false
        };

    /// <summary>条件已定（常量）只看会走的那一臂；否则条件要纯、两臂都得先用它。</summary>
    private static bool EveryArmLeadsWithReceiverUse(StructuredStatement.If inner, SemanticExpression receiver)
    {
        if (StructuredConstantConditionPass.Evaluate(inner.Condition) is { } taken)
        {
            return taken
                ? BlockLeadsWithReceiverUse(inner.Then, receiver)
                : inner.Else is { } otherwise && BlockLeadsWithReceiverUse(otherwise, receiver);
        }

        return IsQuietCondition(inner.Condition)
            && inner.Else is { } elseArm
            && BlockLeadsWithReceiverUse(inner.Then, receiver)
            && BlockLeadsWithReceiverUse(elseArm, receiver);
    }

    private static bool BlockLeadsWithReceiverUse(
        StructuredStatement.Block block,
        SemanticExpression receiver)
    {
        foreach (var statement in block.Statements)
        {
            if (statement is StructuredStatement.Label
                || StructuredContinuation.IsInvisible(statement)
                || StructuredCompilerCheck.IsMaterialization(statement))
            {
                continue;
            }

            return LeadsWithReceiverUse(statement, receiver);
        }

        return false;
    }

    /// <summary>求值不抛、不调用：只有局部、形参、常量、运算与 <c>as</c>。</summary>
    private static bool IsQuietCondition(SemanticExpression condition) =>
        SemanticExpressionWalk.All(condition).All(node => node is SemanticExpression.Local
            or SemanticExpression.Parameter
            or SemanticExpression.Constant
            or SemanticExpression.Binary { Operator: not ("/" or "%" or "/u" or "%u") }
            or SemanticExpression.Unary);

    private static bool TryNullCompare(
        SemanticExpression condition,
        bool notNull,
        out SemanticExpression checkedObject)
    {
        checkedObject = condition;
        if (StructuredCompilerCheck.UnwrapNot(condition) is not SemanticExpression.Binary binary)
        {
            return false;
        }

        if (notNull
            ? binary.Operator is not ("!=" or "ne")
            : binary.Operator is not ("==" or "eq"))
        {
            return false;
        }

        if (StructuredCompilerCheck.IsNullLike(binary.Right)
            && IsObjectLike(binary.Left))
        {
            checkedObject = binary.Left;
            return true;
        }

        if (StructuredCompilerCheck.IsNullLike(binary.Left)
            && IsObjectLike(binary.Right))
        {
            checkedObject = binary.Right;
            return true;
        }

        return false;
    }

    private static bool IsSpillOnly(StructuredStatement.Block block)
    {
        foreach (var statement in block.Statements)
        {
            if (statement is StructuredStatement.Label
                || StructuredContinuation.IsInvisible(statement))
            {
                continue;
            }

            if (statement is StructuredStatement.Block nested)
            {
                if (!IsSpillOnly(nested))
                {
                    return false;
                }

                continue;
            }

            if (statement is not StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign assign
                }
                || StructuredCompilerCheck.HasCallOrElement(assign))
            {
                return false;
            }
        }

        return true;
    }

    private static bool IsObjectLike(SemanticExpression expression) =>
        StructuredCompilerCheck.PeelConversion(expression).Type is
            TypeConstraint.ManagedReference
            or TypeConstraint.Unknown
            or TypeConstraint.NativePointer;

    private static bool UsesAsReceiver(SemanticStatement statement, SemanticExpression receiver) =>
        UsesAsReceiver(SemanticExpressionWalk.All(statement), receiver);

    private static bool UsesAsReceiver(SemanticExpression expression, SemanticExpression receiver) =>
        UsesAsReceiver(SemanticExpressionWalk.All(expression), receiver);

    private static bool UsesAsReceiver(IEnumerable<SemanticExpression> expressions, SemanticExpression receiver)
    {
        foreach (var expression in expressions)
        {
            switch (expression)
            {
                case SemanticExpression.Call { Receiver: { } callReceiver }
                    when StructuredCompilerCheck.SameReceiver(callReceiver, receiver):
                    return true;
                case SemanticExpression.Field { IsStatic: false, Receiver: { } fieldReceiver }
                    when StructuredCompilerCheck.SameReceiver(fieldReceiver, receiver):
                    return true;
            }
        }

        return false;
    }
}
