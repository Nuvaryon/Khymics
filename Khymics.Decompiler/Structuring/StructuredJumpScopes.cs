using System.Collections.Immutable;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 一处语句上 <c>break</c> / <c>continue</c> 的归属：最内层可 break 的结构（循环、switch、dispatcher）
/// 和最内层循环，按引用身份比较，只在同一棵树里求出来的两处之间才能比。
///
/// 把一段带 <c>break</c> / <c>continue</c> 的代码搬到 <c>goto</c> 处（抄尾巴、表私有标签内联、
/// latch 的 <c>goto</c> 改 <c>continue</c>）时，两处的归属必须相同；否则搬过去的跳转改绑到
/// goto 外面那层内层循环 / switch 上，变成死循环或多执行副作用。
/// dispatcher 发射成 <c>while (true) switch</c>，两种跳转都会被它接住；
/// finally 里的跳转出不了 finally，进去之后两者都换成这个 try 本身。
/// 判据只看语句结构，跟 Unity / metadata 版本无关。
/// </summary>
internal readonly record struct JumpScope(object? Breakable, object? Loop)
{
    /// <summary>以 <paramref name="marker"/> 为根：根上的 break / continue 都归它。</summary>
    public static JumpScope Root(object? marker) => new(marker, marker);

    /// <summary>进入 <paramref name="statement"/> 的子块 <paramref name="child"/> 之后的归属。</summary>
    public JumpScope Enter(StructuredStatement statement, StructuredStatement.Block child) =>
        statement switch
        {
            StructuredStatement.While
                or StructuredStatement.DoWhile
                or StructuredStatement.For
                or StructuredStatement.ForEach => new JumpScope(statement, statement),
            StructuredStatement.Switch => this with { Breakable = statement },
            StructuredStatement.Try guarded
                when guarded.EffectiveFinally is { } fin && ReferenceEquals(child, fin) => new JumpScope(statement, statement),
            _ => this
        };

    /// <summary>子块连同各自的归属。</summary>
    public static IEnumerable<(StructuredStatement.Block Block, JumpScope Scope)> Children(
        StructuredStatement statement,
        JumpScope scope)
    {
        foreach (var child in StructuredBlocks.Children(statement))
        {
            yield return (child, scope.Enter(statement, child));
        }
    }

    /// <summary>树里每个标签所在处的归属。</summary>
    public static Dictionary<string, JumpScope> Labels(StructuredStatement.Block root, JumpScope scope)
    {
        var labels = new Dictionary<string, JumpScope>(StringComparer.Ordinal);
        CollectLabels(root, scope, labels);
        return labels;
    }

    /// <summary>树里每处 <c>goto target</c> 的归属，按出现顺序。</summary>
    public static List<JumpScope> GotoSites(StructuredStatement.Block root, JumpScope scope, string target)
    {
        var sites = new List<JumpScope>();
        CollectGotoSites(root, scope, target, sites);
        return sites;
    }

    private static void CollectLabels(StructuredStatement statement, JumpScope scope, Dictionary<string, JumpScope> labels)
    {
        if (statement is StructuredStatement.Label label)
        {
            labels.TryAdd(label.Name, scope);
            return;
        }

        if (statement is StructuredStatement.Block block)
        {
            foreach (var item in block.Statements)
            {
                CollectLabels(item, scope, labels);
            }

            return;
        }

        foreach (var (child, inner) in Children(statement, scope))
        {
            CollectLabels(child, inner, labels);
        }
    }

    private static void CollectGotoSites(StructuredStatement statement, JumpScope scope, string target, List<JumpScope> sites)
    {
        if (statement is StructuredStatement.Goto jump)
        {
            if (jump.TargetLabel == target)
            {
                sites.Add(scope);
            }

            return;
        }

        if (statement is StructuredStatement.Block block)
        {
            foreach (var item in block.Statements)
            {
                CollectGotoSites(item, scope, target, sites);
            }

            return;
        }

        foreach (var (child, inner) in Children(statement, scope))
        {
            CollectGotoSites(child, inner, target, sites);
        }
    }
}

/// <summary>一段代码里没被它自己的循环 / switch 接住的 <c>break</c> / <c>continue</c>。</summary>
internal readonly record struct FreeJumps(bool Break, bool Continue)
{
    public bool Any => Break || Continue;

    public static FreeJumps Of(IEnumerable<StructuredStatement> statements)
    {
        var free = new FreeJumps(false, false);
        foreach (var statement in statements)
        {
            free = free.Union(Of(statement));
        }

        return free;
    }

    public static FreeJumps Of(StructuredStatement statement) =>
        Scan(statement, new JumpScope(null, null));

    /// <summary>
    /// 原在 <paramref name="origin"/> 处的这段代码搬到 <paramref name="site"/> 处，自由跳转仍落到同一个结构。
    /// 没有自由跳转时总成立。
    /// </summary>
    public bool SameMeaning(JumpScope origin, JumpScope site) =>
        (!Break || ReferenceEquals(origin.Breakable, site.Breakable))
        && (!Continue || ReferenceEquals(origin.Loop, site.Loop));

    private FreeJumps Union(FreeJumps other) => new(Break || other.Break, Continue || other.Continue);

    // 根的归属是 (null, null)：扫到的跳转只要还归 null 就是自由的。
    private static FreeJumps Scan(StructuredStatement statement, JumpScope scope)
    {
        switch (statement)
        {
            case StructuredStatement.Break:
                return new FreeJumps(scope.Breakable is null, false);
            case StructuredStatement.Continue:
                return new FreeJumps(false, scope.Loop is null);
            case StructuredStatement.Block block:
                var free = new FreeJumps(false, false);
                foreach (var item in block.Statements)
                {
                    free = free.Union(Scan(item, scope));
                }

                return free;
            default:
                var nested = new FreeJumps(false, false);
                foreach (var (child, inner) in JumpScope.Children(statement, scope))
                {
                    nested = nested.Union(Scan(child, inner));
                }

                return nested;
        }
    }
}

internal static class StructuredRewrite
{
    /// <summary>
    /// 规范子块映射：把语句的各个直接子块（含 <c>Try.Catches</c> 全部子句与 <c>Try.Finally</c>、<c>Using</c>、<c>ForEach</c>）
    /// 交给 <paramref name="map"/>；全部子块按引用未变化时原样返回 <paramref name="statement"/>。
    /// </summary>
    public static StructuredStatement MapBlocks(
        StructuredStatement statement,
        Func<StructuredStatement.Block, StructuredStatement.Block> map)
    {
        switch (statement)
        {
            case StructuredStatement.Block block:
                return map(block);
            case StructuredStatement.If conditional:
            {
                var then = map(conditional.Then);
                var alt = conditional.Else is { } otherwise ? map(otherwise) : null;
                return ReferenceEquals(then, conditional.Then) && ReferenceEquals(alt, conditional.Else)
                    ? conditional
                    : conditional with { Then = then, Else = alt };
            }
            case StructuredStatement.While loop:
            {
                var body = map(loop.Body);
                return ReferenceEquals(body, loop.Body) ? loop : loop with { Body = body };
            }
            case StructuredStatement.DoWhile loop:
            {
                var body = map(loop.Body);
                return ReferenceEquals(body, loop.Body) ? loop : loop with { Body = body };
            }
            case StructuredStatement.For loop:
            {
                var body = map(loop.Body);
                return ReferenceEquals(body, loop.Body) ? loop : loop with { Body = body };
            }
            case StructuredStatement.ForEach loop:
            {
                var body = map(loop.Body);
                return ReferenceEquals(body, loop.Body) ? loop : loop with { Body = body };
            }
            case StructuredStatement.Using resource:
            {
                var body = map(resource.Body);
                return ReferenceEquals(body, resource.Body) ? resource : resource with { Body = body };
            }
            case StructuredStatement.Switch selection:
            {
                var changed = false;
                var cases = ImmutableArray.CreateBuilder<StructuredStatement.SwitchCase>(selection.Cases.Length);
                foreach (var item in selection.Cases)
                {
                    var body = map(item.Body);
                    changed |= !ReferenceEquals(body, item.Body);
                    cases.Add(ReferenceEquals(body, item.Body) ? item : item with { Body = body });
                }

                var fallback = map(selection.Default);
                changed |= !ReferenceEquals(fallback, selection.Default);
                return changed ? selection with { Cases = cases.MoveToImmutable(), Default = fallback } : selection;
            }
            case StructuredStatement.Try guarded:
            {
                var body = map(guarded.Body);
                var handler = map(guarded.Handler);
                var changed = !ReferenceEquals(body, guarded.Body) || !ReferenceEquals(handler, guarded.Handler);
                var catches = guarded.Catches;
                if (!guarded.Catches.IsDefaultOrEmpty)
                {
                    var builder = ImmutableArray.CreateBuilder<StructuredStatement.CatchClause>(guarded.Catches.Length);
                    foreach (var clause in guarded.Catches)
                    {
                        var cb = map(clause.Body);
                        changed |= !ReferenceEquals(cb, clause.Body);
                        builder.Add(ReferenceEquals(cb, clause.Body) ? clause : clause with { Body = cb });
                    }

                    catches = builder.MoveToImmutable();
                }

                var fin = guarded.Finally is { } f ? map(f) : null;
                changed |= !ReferenceEquals(fin, guarded.Finally);
                return changed
                    ? guarded with { Body = body, Handler = handler, Catches = catches, Finally = fin }
                    : guarded;
            }
            default:
                return statement;
        }
    }

    /// <summary>把语句的各个子块换成 <paramref name="map"/>（子块，子块处的归属）的结果；没有子块的语句原样返回。</summary>
    public static StructuredStatement MapChildren(
        StructuredStatement statement,
        JumpScope scope,
        Func<StructuredStatement.Block, JumpScope, StructuredStatement.Block> map) =>
        statement switch
        {
            StructuredStatement.Block block => map(block, scope),
            StructuredStatement.If conditional => conditional with
            {
                Then = map(conditional.Then, scope.Enter(conditional, conditional.Then)),
                Else = conditional.Else is { } otherwise ? map(otherwise, scope.Enter(conditional, otherwise)) : null
            },
            StructuredStatement.While loop => loop with { Body = map(loop.Body, scope.Enter(loop, loop.Body)) },
            StructuredStatement.DoWhile loop => loop with { Body = map(loop.Body, scope.Enter(loop, loop.Body)) },
            StructuredStatement.For loop => loop with { Body = map(loop.Body, scope.Enter(loop, loop.Body)) },
            StructuredStatement.ForEach loop => loop with { Body = map(loop.Body, scope.Enter(loop, loop.Body)) },
            StructuredStatement.Using resource => resource with { Body = map(resource.Body, scope.Enter(resource, resource.Body)) },
            StructuredStatement.Switch selection => selection with
            {
                Cases = [.. selection.Cases.Select(item => item with { Body = map(item.Body, scope.Enter(selection, item.Body)) })],
                Default = map(selection.Default, scope.Enter(selection, selection.Default))
            },
            StructuredStatement.Try guarded => guarded with
            {
                Body = map(guarded.Body, scope.Enter(guarded, guarded.Body)),
                Handler = map(guarded.Handler, scope.Enter(guarded, guarded.Handler)),
                Catches = guarded.Catches.IsDefaultOrEmpty
                    ? guarded.Catches
                    : [.. guarded.Catches.Select(c => c with { Body = map(c.Body, scope.Enter(guarded, c.Body)) })],
                Finally = guarded.Finally is { } fin ? map(fin, scope.Enter(guarded, fin)) : null
            },
            _ => statement
        };
}
