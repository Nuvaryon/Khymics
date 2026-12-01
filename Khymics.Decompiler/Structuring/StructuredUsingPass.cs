using System.Collections.Immutable;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// <c>res = expr; try { B } finally { [if (res != null)] res.Dispose(); }</c> → <c>using (T res = expr) { B }</c>。
/// C# 编译器把 using 降成正是这个形状（引用类型带 null 检查，值类型 / 已知非空不带），il2cpp 原样保留。
/// 资源局部在 try 之后不能再被读到（using 出了作用域），体里也不能再给它赋值。
/// 放在 foreach 之后：两者互不嵌套时各收各的，嵌套时 foreach 已经先把内层收好。
/// </summary>
public sealed class StructuredUsingPass : IStructuredResugaringPass
{
    public StructuredStatement.Block Rewrite(
        StructuredStatement.Block body,
        StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        var liveness = new StructuredLiveness(body);
        return RewriteBlock(body, liveness);
    }

    private static StructuredStatement.Block RewriteBlock(StructuredStatement.Block block, StructuredLiveness liveness)
    {
        var statements = block.Statements.Select(item => RewriteNested(item, liveness)).ToList();
        var output = new List<StructuredStatement>(statements.Count);
        for (var index = 0; index < statements.Count; index++)
        {
            if (statements[index] is StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign { Target: SemanticExpression.Local resource, Value: var initializer }
                } acquire
                && NextGuarded(statements, index + 1, resource.Id, initializer) is var at and > 0
                && statements[at] is StructuredStatement.Try { IsFinally: true } guarded
                && IsDisposeOf(guarded.Handler, resource, initializer)
                && !StructuredLocalWrites.Writes(guarded.Body, resource.Id)
                && !ReadAfter(statements, at + 1, resource.Id)
                && !liveness.LiveAfter(block.Statements[Math.Min(at, block.Statements.Length - 1)], resource.Id))
            {
                // 夹在中间的只是别的局部的声明（作用域提升留下的 `x = default`）：挪到 using 前面。
                for (var between = index + 1; between < at; between++)
                {
                    output.Add(statements[between]);
                }

                output.Add(new StructuredStatement.Using(resource, initializer, guarded.Body, acquire.Evidence.Union(guarded.Evidence)));
                index = at;
                continue;
            }

            output.Add(statements[index]);
        }

        return StructuredStatementFactory.Block(output);
    }

    /// <summary>
    /// 资源赋值之后的那个 try：中间只许有不碰资源且不覆写初始化式读到的局部的声明（<c>x = default</c> / 常量），返回 try 的下标，没有返回 0。
    /// </summary>
    private static int NextGuarded(
        IReadOnlyList<StructuredStatement> statements,
        int start,
        int resourceId,
        SemanticExpression initializer)
    {
        var initializerLocals = SemanticExpressionWalk.All(initializer)
            .OfType<SemanticExpression.Local>()
            .Select(local => local.Id)
            .ToHashSet();
        for (var index = start; index < statements.Count; index++)
        {
            switch (statements[index])
            {
                case StructuredStatement.Try:
                    return index;
                case StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value } }
                    when target.Id != resourceId
                        && !initializerLocals.Contains(target.Id)
                        && value is SemanticExpression.Constant or SemanticExpression.RuntimeIntrinsic { Name: "Default" or "Uninitialized" }:
                    continue;
                case var other when StructuredContinuation.IsInvisible(other):
                    continue;
                default:
                    return 0;
            }
        }

        return 0;
    }

    private static StructuredStatement RewriteNested(StructuredStatement statement, StructuredLiveness liveness) =>
        statement switch
        {
            StructuredStatement.Block nested => RewriteBlock(nested, liveness),
            StructuredStatement.If conditional => conditional with
            {
                Then = RewriteBlock(conditional.Then, liveness),
                Else = conditional.Else is { } otherwise ? RewriteBlock(otherwise, liveness) : null
            },
            StructuredStatement.While loop => loop with { Body = RewriteBlock(loop.Body, liveness) },
            StructuredStatement.DoWhile loop => loop with { Body = RewriteBlock(loop.Body, liveness) },
            StructuredStatement.For loop => loop with { Body = RewriteBlock(loop.Body, liveness) },
            StructuredStatement.ForEach loop => loop with { Body = RewriteBlock(loop.Body, liveness) },
            StructuredStatement.Using scoped => scoped with { Body = RewriteBlock(scoped.Body, liveness) },
            StructuredStatement.Switch selection => selection with
            {
                Cases = selection.Cases.Select(item => item with { Body = RewriteBlock(item.Body, liveness) }).ToImmutableArray(),
                Default = RewriteBlock(selection.Default, liveness)
            },
            StructuredStatement.Try guarded => guarded with
            {
                Body = RewriteBlock(guarded.Body, liveness),
                Handler = RewriteBlock(guarded.Handler, liveness),
                Catches = guarded.Catches.IsDefault
                    ? guarded.Catches
                    : guarded.Catches.Select(c => c with { Body = RewriteBlock(c.Body, liveness) }).ToImmutableArray(),
                Finally = guarded.Finally is { } fin ? RewriteBlock(fin, liveness) : null
            },
            _ => statement
        };

    /// <summary>finally 里只有 <c>res.Dispose()</c>（值类型或非字面 null 初始化式），或 <c>if (res != null) res.Dispose()</c>。</summary>
    private static bool IsDisposeOf(StructuredStatement.Block handler, SemanticExpression.Local resource, SemanticExpression initializer)
    {
        var visible = handler.Statements.Where(item => !StructuredContinuation.IsInvisible(item)).ToArray();
        if (visible.Length != 1)
        {
            return false;
        }

        switch (visible[0])
        {
            case StructuredStatement.Semantic { Statement: var statement }:
                // 若初始化式是显式 null/0/default（或可返回 null 的 as 转换），无判空 `res.Dispose()` 会必抛 NRE，
                // 而 `using` 语义会先判空吞掉 NRE；其余场景（值类型、new、非空工厂调用被 clang 消掉空检）允许折叠。
                if (resource.Type is not TypeConstraint.ManagedValue
                    && initializer is SemanticExpression.Constant { Value: null or 0 or 0L or 0UL }
                        or SemanticExpression.RuntimeIntrinsic { Name: "Default" or "Uninitialized" }
                        or SemanticExpression.Unary { Operator: "as" })
                {
                    return false;
                }

                return IsDisposeCall(statement, resource.Id);
            case StructuredStatement.If { Else: null } conditional
                when IsNullGuard(conditional.Condition, resource.Id):
                var inner = conditional.Then.Statements.Where(item => !StructuredContinuation.IsInvisible(item)).ToArray();
                return inner is [StructuredStatement.Semantic { Statement: var guarded }] && IsDisposeCall(guarded, resource.Id);
            default:
                return false;
        }
    }

    private static bool IsDisposeCall(SemanticStatement statement, int resourceId) =>
        statement is SemanticStatement.Expression
        {
            Value: SemanticExpression.Call
            {
                Receiver: SemanticExpression.Local receiver,
                Arguments.Length: 0,
                DisplayName: var name
            }
        }
        && receiver.Id == resourceId
        && (name == "Dispose" || name.EndsWith(".Dispose", StringComparison.Ordinal));

    private static bool IsNullGuard(SemanticExpression condition, int resourceId) =>
        condition is SemanticExpression.Binary
        {
            Operator: "!=",
            Left: SemanticExpression.Local { Id: var leftId },
            Right: SemanticExpression.Constant { Value: 0L or 0UL or 0 or null }
        } && leftId == resourceId
        || condition is SemanticExpression.Binary
        {
            Operator: "!=",
            Left: SemanticExpression.Constant { Value: 0L or 0UL or 0 or null },
            Right: SemanticExpression.Local { Id: var rightId }
        } && rightId == resourceId;

    private static bool AssignsLocal(StructuredStatement statement, int localId) =>
        Semantics(statement).Any(item => item is SemanticStatement.Assign { Target: SemanticExpression.Local target } && target.Id == localId);

    /// <summary>try 之后、资源被重新赋值之前还有人读它就不是 using（出了作用域读不到）。</summary>
    private static bool ReadAfter(IReadOnlyList<StructuredStatement> statements, int start, int localId)
    {
        for (var index = start; index < statements.Count; index++)
        {
            foreach (var semantic in Semantics(statements[index]))
            {
                if (semantic is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value } && target.Id == localId)
                {
                    return SemanticExpressionWalk.All(value).OfType<SemanticExpression.Local>().Any(local => local.Id == localId);
                }

                if (SemanticExpressionWalk.All(semantic).OfType<SemanticExpression.Local>().Any(local => local.Id == localId))
                {
                    return true;
                }
            }
        }

        return false;
    }

    private static IEnumerable<SemanticStatement> Semantics(StructuredStatement statement)
    {
        switch (statement)
        {
            case StructuredStatement.Semantic semantic:
                yield return semantic.Statement;
                break;
            case StructuredStatement.Block block:
                foreach (var child in block.Statements.SelectMany(Semantics))
                {
                    yield return child;
                }

                break;
            case StructuredStatement.If conditional:
                yield return new SemanticStatement.Expression(conditional.Condition, conditional.Evidence);
                foreach (var child in Semantics(conditional.Then).Concat(conditional.Else is { } otherwise ? Semantics(otherwise) : []))
                {
                    yield return child;
                }

                break;
            case StructuredStatement.While loop:
                yield return new SemanticStatement.Expression(loop.Condition, loop.Evidence);
                foreach (var child in Semantics(loop.Body))
                {
                    yield return child;
                }

                break;
            case StructuredStatement.DoWhile loop:
                yield return new SemanticStatement.Expression(loop.Condition, loop.Evidence);
                foreach (var child in Semantics(loop.Body))
                {
                    yield return child;
                }

                break;
            case StructuredStatement.For loop:
                yield return loop.Initializer;
                yield return new SemanticStatement.Expression(loop.Condition, loop.Evidence);
                yield return loop.Iterator;
                foreach (var child in Semantics(loop.Body))
                {
                    yield return child;
                }

                break;
            case StructuredStatement.ForEach loop:
                yield return new SemanticStatement.Expression(loop.Collection, loop.Evidence);
                foreach (var child in Semantics(loop.Body))
                {
                    yield return child;
                }

                break;
            case StructuredStatement.Using scoped:
                yield return new SemanticStatement.Expression(scoped.Initializer, scoped.Evidence);
                foreach (var child in Semantics(scoped.Body))
                {
                    yield return child;
                }

                break;
            case StructuredStatement.Switch selection:
                yield return new SemanticStatement.Expression(selection.Selector, selection.Evidence);
                foreach (var child in selection.Cases.SelectMany(item => Semantics(item.Body)).Concat(Semantics(selection.Default)))
                {
                    yield return child;
                }

                break;
            case StructuredStatement.Try guarded:
                foreach (var child in StructuredBlocks.Children(guarded).SelectMany(Semantics))
                {
                    yield return child;
                }

                break;
        }
    }
}
