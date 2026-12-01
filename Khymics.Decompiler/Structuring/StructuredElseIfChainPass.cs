using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// else-if 链：<c>if (c) { if (d) … } else { Y }</c>——then 臂只有一个 if、else 臂不是单个 if 时，条件取反、两臂对调，
/// 让那个 if 落进 else，发射成 <c>else if</c>。自底向上做，一整条链就摊平了：
/// 源码 <c>if (a == null) m = "a"; else if (b == null) m = "b"; … else { … }</c> 编译后两条路哪条是 then 取决于 clang 的分支极性，
/// 归约器照 CFG 摆，常摆成正条件一路往 then 里嵌（UpgradeUI.EnsureReferences 嵌了 13 层）。
/// 对调只改写法不改语义（条件取反、两臂互换）；被挪进 else 的那个 if 少缩进一层，挪到 then 的那臂层数不变，
/// 所以嵌套深度只减不增。两臂都是单个 if（已经是链）、没有 else、else 只有不可见句的不动。
/// 「单个 if」与发射端写 else if 的口径一致：不可见句不算，只包一层的块剥开看。判据只看结构。
/// </summary>
public sealed class StructuredElseIfChainPass : IControlFlowRewrite
{
    public StructuredStatement.Block Rewrite(StructuredStatement.Block body, StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        return Block(body);
    }

    private static StructuredStatement.Block Block(StructuredStatement.Block block)
    {
        var changed = false;
        var output = new List<StructuredStatement>(block.Statements.Length);
        foreach (var statement in block.Statements)
        {
            var next = Statement(statement);
            changed |= !ReferenceEquals(next, statement);
            output.Add(next);
        }

        return changed ? block with { Statements = [.. output] } : block;
    }

    private static StructuredStatement Statement(StructuredStatement statement)
    {
        switch (statement)
        {
            case StructuredStatement.Block nested:
                return Block(nested);
            case StructuredStatement.If conditional:
            {
                var then = Block(conditional.Then);
                var otherwise = conditional.Else is { } elseBlock ? Block(elseBlock) : null;
                return Chain(ReferenceEquals(then, conditional.Then) && ReferenceEquals(otherwise, conditional.Else)
                    ? conditional
                    : conditional with { Then = then, Else = otherwise });
            }
            case StructuredStatement.While loop when Block(loop.Body) is var body && !ReferenceEquals(body, loop.Body):
                return loop with { Body = body };
            case StructuredStatement.DoWhile loop when Block(loop.Body) is var body && !ReferenceEquals(body, loop.Body):
                return loop with { Body = body };
            case StructuredStatement.For loop when Block(loop.Body) is var body && !ReferenceEquals(body, loop.Body):
                return loop with { Body = body };
            case StructuredStatement.ForEach loop when Block(loop.Body) is var body && !ReferenceEquals(body, loop.Body):
                return loop with { Body = body };
            case StructuredStatement.Using scope when Block(scope.Body) is var body && !ReferenceEquals(body, scope.Body):
                return scope with { Body = body };
            case StructuredStatement.Switch selection:
            {
                var cases = selection.Cases.Select(item => (Item: item, Body: Block(item.Body))).ToList();
                var fallback = Block(selection.Default);
                return cases.All(pair => ReferenceEquals(pair.Body, pair.Item.Body)) && ReferenceEquals(fallback, selection.Default)
                    ? selection
                    : selection with { Cases = [.. cases.Select(pair => pair.Item with { Body = pair.Body })], Default = fallback };
            }
            case StructuredStatement.Try guarded:
            {
                var body = Block(guarded.Body);
                var handler = Block(guarded.Handler);
                return ReferenceEquals(body, guarded.Body) && ReferenceEquals(handler, guarded.Handler)
                    ? guarded
                    : guarded with { Body = body, Handler = handler };
            }
            default:
                return statement;
        }
    }

    /// <summary>写出来缩进几层：else 臂的单个 if 写成 else if，不多一层。</summary>
    private static int Depth(StructuredStatement.Block block) =>
        block.Statements.IsEmpty ? 0 : block.Statements.Max(Depth);

    private static int Depth(StructuredStatement statement) =>
        statement switch
        {
            StructuredStatement.Block nested => Depth(nested),
            StructuredStatement.If conditional => Math.Max(
                1 + Depth(conditional.Then),
                conditional.Else is not { } otherwise ? 0 : SoleIf(otherwise) is { } chained ? Depth(chained) : 1 + Depth(otherwise)),
            StructuredStatement.While loop => 1 + Depth(loop.Body),
            StructuredStatement.DoWhile loop => 1 + Depth(loop.Body),
            StructuredStatement.For loop => 1 + Depth(loop.Body),
            StructuredStatement.ForEach loop => 1 + Depth(loop.Body),
            StructuredStatement.Using scope => 1 + Depth(scope.Body),
            StructuredStatement.Switch selection => 1 + Math.Max(selection.Cases.Select(item => Depth(item.Body)).DefaultIfEmpty(0).Max(), Depth(selection.Default)),
            StructuredStatement.Try guarded => 1 + Math.Max(Depth(guarded.Body), Depth(guarded.Handler)),
            _ => 0
        };

    /// <summary>else 臂是单个 if，而 then 臂不是或比它浅：这条 else-if 链就该留在 else。</summary>
    internal static bool KeepsChainInElse(StructuredStatement.Block then, StructuredStatement.Block otherwise) =>
        SoleIf(otherwise) is not null && (SoleIf(then) is null || Depth(otherwise) > Depth(then));

    private static StructuredStatement.If Chain(StructuredStatement.If conditional)
    {
        // 两臂都是单个 if 时也有一臂能落进 else：让嵌得深的那条链写成 else if，缩进少的留在 then。
        if (conditional.Else is not { } otherwise
            || SoleIf(conditional.Then) is null
            || SoleIf(otherwise) is not null && Depth(conditional.Then) <= Depth(otherwise)
            || otherwise.Statements.All(StructuredContinuation.IsInvisible))
        {
            return conditional;
        }

        return conditional with
        {
            Condition = StructuredStatementFactory.Negate(conditional.Condition),
            Then = otherwise,
            Else = conditional.Then
        };
    }

    /// <summary>块里唯一一条可见语句是 if（只包一层的块剥开看）。</summary>
    private static StructuredStatement.If? SoleIf(StructuredStatement.Block block)
    {
        StructuredStatement.If? found = null;
        foreach (var statement in block.Statements)
        {
            if (StructuredContinuation.IsInvisible(statement))
            {
                continue;
            }

            if (found is not null)
            {
                return null;
            }

            switch (statement)
            {
                case StructuredStatement.If inner:
                    found = inner;
                    break;
                case StructuredStatement.Block nested when SoleIf(nested) is { } wrapped:
                    found = wrapped;
                    break;
                default:
                    return null;
            }
        }

        return found;
    }
}
