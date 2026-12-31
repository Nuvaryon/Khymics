using System.Collections.Immutable;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 把编译器为跳转方向取反的空 <c>return</c> 早退折回正条件。
///
/// <c>if (state == Slingshot) { 工作; }</c> 编成 <c>if (state != Slingshot) goto 出口; 工作</c>，
/// 结构化之后就是 <c>if (state != Slingshot) return; 工作</c>。源码写的是正条件包一层，
/// <c>!=</c> / <c>&gt;=</c> / <c>&gt;</c> 是编译器加的极性，不是人手写的守卫。
///
/// <c>if (!ok) return</c>、<c>if (x == null) return</c> 本身就是源码里的早退，不动。
/// switch 臂里同样的极性会编成 <c>if (x != 0) break; 工作</c>；循环里的
/// <c>break</c> 不能折——假时继续转圈，和离开循环不是同一条边。
/// 只有块落出就是那个出口时才等价：<c>return</c> 守卫要在 void 方法的尾部位置（块后面没有别的要执行），<c>break</c> 守卫要在 switch 臂的尾部位置。
/// 循环体里的 <c>if (i &gt;= n) return; 体</c> 折成 <c>if (i &lt; n) { 体 }</c> 就成了没有出口的死循环（g3 ProFlareBatch.UpdateGeometry）；
/// 块后面还有语句时，假的一路会接着执行它们。
/// </summary>
public sealed class IfReturnInvertPass : IControlFlowRewrite
{
    private static readonly HashSet<string> CompilerInverted = new(StringComparer.Ordinal)
    {
        "!=",
        ">=",
        ">"
    };

    public StructuredStatement.Block Rewrite(
        StructuredStatement.Block body,
        StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        return RewriteBlock(
            body,
            StructuredStatementFactory.IsVoid(context.Semantic.ReturnType),
            caseTail: false);
    }

    /// <param name="voidTail">块落出就是 void 方法返回。</param>
    /// <param name="caseTail">块落出就是离开 switch 臂。</param>
    private static StructuredStatement.Block RewriteBlock(
        StructuredStatement.Block block,
        bool voidTail,
        bool caseTail)
    {
        var rewritten = new StructuredStatement[block.Statements.Length];
        for (var index = 0; index < block.Statements.Length; index++)
        {
            // 后面只剩那个出口本身（void 方法末尾写出来的 `return;`、switch 臂末尾的 `break;`）也还在尾部。
            var rest = block.Statements.Skip(index + 1).Where(next => !StructuredContinuation.IsInvisible(next)).ToList();
            rewritten[index] = RewriteStatement(
                block.Statements[index],
                voidTail && rest.All(next => next is StructuredStatement.Semantic { Statement: SemanticStatement.Return { Value: null } }),
                caseTail && rest.All(next => next is StructuredStatement.Break));
        }

        var output = new List<StructuredStatement>(rewritten.Length);
        for (var index = 0; index < rewritten.Length; index++)
        {
            if (rewritten[index] is StructuredStatement.If { Else: null } guard
                && IsCompilerInverted(guard.Condition)
                && (voidTail && IsVoidReturnOnly(guard.Then)
                    || caseTail && IsBreakOnly(guard.Then))
                && index + 1 < rewritten.Length)
            {
                var rest = RewriteBlock(
                    StructuredStatementFactory.Block(rewritten.Skip(index + 1)),
                    voidTail,
                    caseTail);
                if (voidTail && IsVoidReturnOnly(guard.Then))
                {
                    rest = StripTrailingVoidReturn(rest);
                }

                output.Add(new StructuredStatement.If(
                    Invert(guard.Condition),
                    rest,
                    null,
                    guard.Evidence));
                return StructuredStatementFactory.Block(output);
            }

            output.Add(rewritten[index]);
        }

        return StructuredStatementFactory.Block(output);
    }

    private static StructuredStatement RewriteStatement(
        StructuredStatement statement,
        bool voidTail,
        bool caseTail) =>
        statement switch
        {
            StructuredStatement.Block block =>
                RewriteBlock(block, voidTail, caseTail),
            StructuredStatement.If conditional => conditional with
            {
                Then = RewriteBlock(conditional.Then, voidTail, caseTail),
                Else = conditional.Else is null
                    ? null
                    : RewriteBlock(conditional.Else, voidTail, caseTail)
            },
            StructuredStatement.While loop =>
                loop with { Body = RewriteBlock(loop.Body, false, false) },
            StructuredStatement.DoWhile loop =>
                loop with { Body = RewriteBlock(loop.Body, false, false) },
            StructuredStatement.For loop =>
                loop with { Body = RewriteBlock(loop.Body, false, false) },
            StructuredStatement.ForEach loop =>
                loop with { Body = RewriteBlock(loop.Body, false, false) },
            StructuredStatement.Using resource =>
                resource with { Body = RewriteBlock(resource.Body, false, false) },
            StructuredStatement.Switch selection => selection with
            {
                Cases = selection.Cases
                    .Select(item => item with
                    {
                        Body = RewriteBlock(item.Body, false, true)
                    })
                    .ToImmutableArray(),
                Default = RewriteBlock(selection.Default, false, true)
            },
            StructuredStatement.Try guarded => guarded with
            {
                Body = RewriteBlock(guarded.Body, voidTail, caseTail),
                Handler = RewriteBlock(guarded.Handler, false, false),
                Catches = guarded.Catches.IsDefaultOrEmpty
                    ? guarded.Catches
                    : [.. guarded.Catches.Select(clause => clause with { Body = RewriteBlock(clause.Body, false, false) })],
                Finally = guarded.Finally is { } fin ? RewriteBlock(fin, false, false) : null
            },
            _ => statement
        };

    /// <summary>
    /// void 方法落到出口的 <c>return;</c> 是编译器收尾，源码里方法末尾 / 正条件 if
    /// 的最后一句不会再写一次。后面还有语句时不能删——那条 return 是在跳过后续。
    /// </summary>
    private static StructuredStatement.Block StripTrailingVoidReturn(
        StructuredStatement.Block block)
    {
        if (block.Statements.Length == 0
            || block.Statements[^1] is not StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Return { Value: null }
            })
        {
            return block;
        }

        return StructuredStatementFactory.Block(block.Statements[..^1]);
    }

    private static bool IsCompilerInverted(SemanticExpression condition) =>
        condition is SemanticExpression.Binary binary
        && CompilerInverted.Contains(binary.Operator)
        && StructuredStatementFactory.Negate(condition) is not SemanticExpression.Unary { Operator: "!" };

    private static SemanticExpression Invert(SemanticExpression condition) =>
        StructuredStatementFactory.Negate(condition);

    private static bool IsVoidReturnOnly(StructuredStatement.Block then)
    {
        var statements = Unwrap(then.Statements);
        return statements.Length == 1
            && statements[0] is StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Return { Value: null }
            };
    }

    private static bool IsBreakOnly(StructuredStatement.Block then)
    {
        var statements = Unwrap(then.Statements);
        return statements.Length == 1 && statements[0] is StructuredStatement.Break;
    }

    private static ImmutableArray<StructuredStatement> Unwrap(
        ImmutableArray<StructuredStatement> statements) =>
        statements.Length == 1 && statements[0] is StructuredStatement.Block nested
            ? Unwrap(nested.Statements)
            : statements;
}
