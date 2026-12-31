using System.Collections.Immutable;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 减少嵌套：一条臂走完就离开（return / throw / break / continue / goto）的 if，另一条臂接在 if 后面写，
/// 不再包在 else 或 if 里——源码的守卫子句（<c>if (x == null) { Log(); return false; } 主体…</c>）。
///
/// 块图只给出两条路，哪条写成 then 取决于 clang 的分支极性和布局；归约器照 CFG 摆出来，
/// 常把主体包进 <c>if (c) { 主体 } else { Log(); }</c>、把方法 / 循环剩下的整段包进最后一个 if。
/// 四个游戏的源码里几乎没有「臂已离开还写 else」。void 方法 / 循环体末尾两种写法按主体语句数分得很清楚
/// （g1–g3 源码：主体 1 句时包体对守卫 154:50、283:24、285:52，2 句时大致各半，3 句起 5:30、14:47、42:68，之后守卫占绝对多数），
/// 于是主体 ≥ <see cref="HeavyWeight"/> 句写 <c>if (!c) return;</c> / <c>if (!c) continue;</c> 守卫，只剩 1 句写包体，2 句照 CFG 不动。
/// 按 C# 的可达性重排，不改语义：
/// <list type="bullet">
/// <item>then 臂不会落出：else 臂接到 if 后面。</item>
/// <item>只有 else 臂不会落出：条件取反，else 臂做守卫，then 臂接到后面。两臂都不会落出：轻的那臂做守卫。</item>
/// <item>无 else、then 臂不会落出又重，后面剩下的一小段也不会落出（或落出就是 return / continue）：两段对调。</item>
/// <item>if 落出之后紧跟一句关键字出口（<c>return</c> 简单值、<c>continue</c>，或 void 方法末尾 / 循环体末尾隐含的那一句）：
/// 重的那臂接到后面，轻的那臂（无 else 时为空）带一份出口做守卫。</item>
/// <item>反过来，块末的 <c>if (c) return; X;</c>（守卫只是隐含出口、后面只剩一句）写成包体 <c>if (!c) X;</c>。</item>
/// </list>
/// 「重」「轻」按递归语句数（复合语句算一句加它的内容）：重 ≥ <see cref="HeavyWeight"/>，轻 ≤ <see cref="LightWeight"/>，
/// 两者之间不动——小 if 本来就常写成包体。往深处挪的语句里有标签就不动（goto 会看不见它）；
/// finally 体、switch 分支里不造 return / continue。判据只看结构与语句数，不绑类型名、方法名或 Unity 版本。
/// </summary>
public sealed class StructuredReduceNestingPass : IControlFlowRewrite
{
    /// <summary>值得为它多写一份出口、让它少缩进一层的臂：递归语句数至少这么多。</summary>
    private const int HeavyWeight = 3;

    /// <summary>挪进守卫的那一段最多这么多句（不算补上的出口）。</summary>
    private const int LightWeight = 2;

    /// <summary>then 臂的语句数至少是后面那段的这么多倍时，后面那段不必是「一小段」也做守卫。</summary>
    private const int OverwhelmingRatio = 3;

    /// <summary>同一位置连续改写的上限（else 外提之后还可能对调一次）。</summary>
    private const int MaximumRoundsPerStatement = 4;

    /// <summary>块正常落出之后执行的是什么。</summary>
    private enum Exit
    {
        /// <summary>块后面还有别的代码，或者不能在这里写跳转（finally、switch 分支）。</summary>
        None,

        /// <summary>void 方法体末尾：落出就是 <c>return;</c>。</summary>
        Return,

        /// <summary>循环体末尾：落出就是下一圈（<c>continue;</c>）。</summary>
        Continue
    }

    public StructuredStatement.Block Rewrite(
        StructuredStatement.Block body,
        StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        return Block(body, StructuredStatementFactory.IsVoid(context.Semantic.ReturnType) ? Exit.Return : Exit.None);
    }

    private static StructuredStatement.Block Block(StructuredStatement.Block block, Exit fallthrough)
    {
        var items = block.Statements.ToList();
        var changed = false;
        for (var index = 0; index < items.Count; index++)
        {
            for (var round = 0;
                round < MaximumRoundsPerStatement
                && items[index] is StructuredStatement.If conditional
                && Reduce(conditional, items, index, fallthrough) is { } reduced;
                round++)
            {
                items.RemoveRange(index, reduced.Consumed);
                items.InsertRange(index, reduced.Statements);
                changed = true;
            }

            var last = StructuredContinuation.PreviousVisible(items, items.Count);
            var rewritten = Statement(items[index], index == last ? fallthrough : Exit.None);
            if (!ReferenceEquals(rewritten, items[index]))
            {
                items[index] = rewritten;
                changed = true;
            }
        }

        return changed ? StructuredStatementFactory.Block(items) : block;
    }

    private static StructuredStatement Statement(StructuredStatement statement, Exit fallthrough)
    {
        switch (statement)
        {
            case StructuredStatement.Block nested:
                return Block(nested, fallthrough);
            case StructuredStatement.If conditional:
            {
                var then = Block(conditional.Then, fallthrough);
                var otherwise = conditional.Else is { } elseBlock ? Block(elseBlock, fallthrough) : null;
                return ReferenceEquals(then, conditional.Then) && ReferenceEquals(otherwise, conditional.Else)
                    ? statement
                    : conditional with { Then = then, Else = otherwise };
            }

            case StructuredStatement.While loop:
                return Block(loop.Body, Exit.Continue) is var whileBody && ReferenceEquals(whileBody, loop.Body)
                    ? statement
                    : loop with { Body = whileBody };
            case StructuredStatement.DoWhile loop:
                return Block(loop.Body, Exit.Continue) is var doBody && ReferenceEquals(doBody, loop.Body)
                    ? statement
                    : loop with { Body = doBody };
            case StructuredStatement.For loop:
                return Block(loop.Body, Exit.Continue) is var forBody && ReferenceEquals(forBody, loop.Body)
                    ? statement
                    : loop with { Body = forBody };
            case StructuredStatement.ForEach loop:
                return Block(loop.Body, Exit.Continue) is var eachBody && ReferenceEquals(eachBody, loop.Body)
                    ? statement
                    : loop with { Body = eachBody };
            case StructuredStatement.Using resource:
                // using 体里 return / continue 先 Dispose 再走，和落出 using 之后再走是同一回事。
                return Block(resource.Body, fallthrough) is var usingBody && ReferenceEquals(usingBody, resource.Body)
                    ? statement
                    : resource with { Body = usingBody };
            case StructuredStatement.Try guarded:
            {
                // try 体与 catch 体里的 return / continue 与落出 try 之后再走相同（finally 照样先跑）；finally / fault 体里不许跳出。
                var body = Block(guarded.Body, fallthrough);
                var handler = Block(guarded.Handler, guarded.IsFinally || guarded.IsFault ? Exit.None : fallthrough);
                var changed = !ReferenceEquals(body, guarded.Body) || !ReferenceEquals(handler, guarded.Handler);
                var catches = guarded.Catches;
                if (!guarded.Catches.IsDefaultOrEmpty)
                {
                    var builder = ImmutableArray.CreateBuilder<StructuredStatement.CatchClause>(guarded.Catches.Length);
                    foreach (var clause in guarded.Catches)
                    {
                        var cb = Block(clause.Body, fallthrough);
                        changed |= !ReferenceEquals(cb, clause.Body);
                        builder.Add(ReferenceEquals(cb, clause.Body) ? clause : clause with { Body = cb });
                    }

                    catches = builder.MoveToImmutable();
                }

                var fin = guarded.Finally is { } finallyBlock ? Block(finallyBlock, Exit.None) : null;
                changed |= !ReferenceEquals(fin, guarded.Finally);
                return changed
                    ? guarded with { Body = body, Handler = handler, Catches = catches, Finally = fin }
                    : statement;
            }

            case StructuredStatement.Switch selection:
            {
                // 分支落出是离开 switch，不是 return / continue。
                var cases = selection.Cases.Select(item => item with { Body = Block(item.Body, Exit.None) }).ToList();
                var otherwise = Block(selection.Default, Exit.None);
                return cases.Zip(selection.Cases).All(pair => ReferenceEquals(pair.First.Body, pair.Second.Body))
                    && ReferenceEquals(otherwise, selection.Default)
                    ? statement
                    : selection with { Cases = [.. cases], Default = otherwise };
            }

            default:
                return statement;
        }
    }

    /// <summary>
    /// <paramref name="items"/>[<paramref name="index"/>] 这个 if 的一次改写：返回替换 if（连同吃掉的后续语句，共
    /// <c>Consumed</c> 句）的语句表，不改时为空。
    /// </summary>
    private static (List<StructuredStatement> Statements, int Consumed)? Reduce(
        StructuredStatement.If conditional,
        List<StructuredStatement> items,
        int index,
        Exit fallthrough)
    {
        var rest = items.Skip(index + 1).ToList();
        // if 是块里最后一句、块落出就是 return / continue：臂末尾那句同样的出口只是把落出写了出来，先去掉再看形状；
        // 去掉之后没有可做的改写，再按原样看一次（离开的臂照样能让 else 外提）。
        if (rest.All(StructuredContinuation.IsInvisible)
            && WithoutImplicitExit(conditional, fallthrough) is { } trimmed
            && Reduce(trimmed, rest, fallthrough) is { } reduced)
        {
            return reduced;
        }

        return Reduce(conditional, rest, fallthrough);
    }

    private static (List<StructuredStatement> Statements, int Consumed)? Reduce(
        StructuredStatement.If conditional,
        List<StructuredStatement> rest,
        Exit fallthrough)
    {
        var thenLeaves = StructuredContinuation.EndsWithTransfer(conditional.Then);
        if (conditional.Else is { } otherwise)
        {
            var elseLeaves = StructuredContinuation.EndsWithTransfer(otherwise);
            if (thenLeaves || elseLeaves)
            {
                // 至少一臂离开：离开的那臂做守卫（都离开时取轻的，一样重保留原极性），另一臂接到 if 后面。
                return !thenLeaves || elseLeaves && Weight(otherwise) < Weight(conditional.Then)
                    ? ([Guard(StructuredStatementFactory.Negate(conditional.Condition), otherwise.Statements, conditional), .. conditional.Then.Statements], 1)
                    : ([conditional with { Else = null }, .. otherwise.Statements], 1);
            }

            // 两臂都落出、后面是一句出口：重臂接到后面，轻臂带一份出口做守卫。
            if (KeywordExit(rest, fallthrough, conditional) is not { } exit)
            {
                return null;
            }

            var (thenWeight, elseWeight) = (Weight(conditional.Then), Weight(otherwise));
            var heavyThen = thenWeight >= HeavyWeight && elseWeight <= LightWeight;
            if (!heavyThen && !(elseWeight >= HeavyWeight && thenWeight <= LightWeight))
            {
                return null;
            }

            var (condition, light, heavy) = heavyThen
                ? (StructuredStatementFactory.Negate(conditional.Condition), otherwise, conditional.Then)
                : (conditional.Condition, conditional.Then, otherwise);
            return (
                [Guard(condition, [.. light.Statements, Copy(exit.Statement)], conditional), .. heavy.Statements, .. exit.Explicit ? rest : []],
                exit.Explicit ? 1 + rest.Count : 1);
        }

        if (thenLeaves && WrapsTheLastStatement(conditional, rest, fallthrough) is { } wrapped)
        {
            return wrapped;
        }

        if (thenLeaves)
        {
            // 重的 then 臂离开，后面只剩一小段也离开（或落出就是 return / continue）：小段做守卫，then 臂接到后面。
            // 后面那段不算小、但 then 臂比它重得多时也一样（`if (s != "a") { 其余所有分支…; return; } a 的处理; return;` 一层套一层）。
            var thenWeight = Weight(conditional.Then);
            var restWeight = rest.Sum(Weight);
            if (thenWeight < HeavyWeight
                || rest.All(StructuredContinuation.IsInvisible)
                || restWeight > LightWeight && thenWeight < OverwhelmingRatio * restWeight
                || rest.Any(StructuredLabels.ContainsLabel))
            {
                return null;
            }

            List<StructuredStatement> moved;
            if (StructuredContinuation.EndsWithTransfer(StructuredStatementFactory.Block(rest)))
            {
                moved = rest;
            }
            else if (Implicit(fallthrough, conditional) is { } implied)
            {
                moved = [.. rest, implied];
            }
            else
            {
                return null;
            }

            return ([Guard(StructuredStatementFactory.Negate(conditional.Condition), moved, conditional), .. conditional.Then.Statements], 1 + rest.Count);
        }

        // 重的 then 臂落出、后面是一句出口：取反做守卫，then 臂接到后面。
        if (Weight(conditional.Then) < HeavyWeight || KeywordExit(rest, fallthrough, conditional) is not { } after)
        {
            return null;
        }

        return (
            [Guard(StructuredStatementFactory.Negate(conditional.Condition), [Copy(after.Statement)], conditional), .. conditional.Then.Statements, .. after.Explicit ? rest : []],
            after.Explicit ? 1 + rest.Count : 1);
    }

    /// <summary>
    /// 两臂末尾与块的隐含出口相同的那句（void 方法末尾的 <c>return;</c>、循环体末尾的 <c>continue;</c>）去掉；都没有时为空。
    /// </summary>
    private static StructuredStatement.If? WithoutImplicitExit(StructuredStatement.If conditional, Exit fallthrough)
    {
        if (fallthrough == Exit.None)
        {
            return null;
        }

        var then = Trim(conditional.Then);
        var otherwise = conditional.Else is { } elseBlock ? Trim(elseBlock) : null;
        return ReferenceEquals(then, conditional.Then) && ReferenceEquals(otherwise, conditional.Else)
            ? null
            : conditional with { Then = then, Else = otherwise };

        StructuredStatement.Block Trim(StructuredStatement.Block block)
        {
            var last = StructuredContinuation.PreviousVisible(block.Statements, block.Statements.Length);
            var implicitExit = last >= 0 && (fallthrough, block.Statements[last]) switch
            {
                (Exit.Return, StructuredStatement.Semantic { Statement: SemanticStatement.Return { Value: null } }) => true,
                (Exit.Continue, StructuredStatement.Continue) => true,
                _ => false
            };
            return implicitExit ? StructuredStatementFactory.Block(block.Statements.RemoveAt(last)) : block;
        }
    }

    /// <summary>
    /// 块末 <c>if (c) return; X;</c>（守卫的 then 只有块的隐含出口那一句，后面只剩一句不离开的 X，可再跟一句同样的隐含出口）：
    /// 写成 <c>if (!c) { X; }</c>。
    /// </summary>
    private static (List<StructuredStatement> Statements, int Consumed)? WrapsTheLastStatement(
        StructuredStatement.If conditional,
        List<StructuredStatement> rest,
        Exit fallthrough)
    {
        if (fallthrough == Exit.None
            || conditional.Else is not null
            || conditional.Then.Statements.Where(item => !StructuredContinuation.IsInvisible(item)).ToList() is not [var exit]
            || !IsImplicit(exit, fallthrough))
        {
            return null;
        }

        var visible = rest.Where(item => !StructuredContinuation.IsInvisible(item)).ToList();
        var trailing = visible.Count > 0 && IsImplicit(visible[^1], fallthrough) ? visible[^1] : null;
        var work = trailing is null ? visible : visible[..^1];
        if (work is not [var only]
            || Weight(only) != 1
            || StructuredContinuation.AlwaysTransfers(only)
            || StructuredLabels.ContainsLabel(only))
        {
            return null;
        }

        // 发射时不写出来的语句（合成的 noreturn 终结符、占位）留在原处之后。
        var wrap = Guard(StructuredStatementFactory.Negate(conditional.Condition), [only], conditional);
        return ([wrap, .. rest.Where(item => StructuredContinuation.IsInvisible(item) || ReferenceEquals(item, trailing))], 1 + rest.Count);

        static bool IsImplicit(StructuredStatement statement, Exit kind) =>
            (kind, statement) switch
            {
                (Exit.Return, StructuredStatement.Semantic { Statement: SemanticStatement.Return { Value: null } }) => true,
                (Exit.Continue, StructuredStatement.Continue) => true,
                _ => false
            };
    }

    private static StructuredStatement.If Guard(
        SemanticExpression condition,
        IEnumerable<StructuredStatement> statements,
        StructuredStatement.If original) =>
        new(condition, StructuredStatementFactory.Block(statements), null, original.Evidence);

    /// <summary>
    /// if 落出之后执行的那一句出口：后面只剩一句（不算看不见的）<c>return</c> 简单值 / <c>continue</c>，
    /// 或者后面没有了而块落出就是 return / continue。<c>Explicit</c> 为真时那句出口在 <paramref name="rest"/> 里。
    /// </summary>
    private static (StructuredStatement Statement, bool Explicit)? KeywordExit(
        List<StructuredStatement> rest,
        Exit fallthrough,
        StructuredStatement origin)
    {
        var visible = rest.Where(item => !StructuredContinuation.IsInvisible(item)).ToList();
        if (visible.Count == 1 && IsKeywordExit(visible[0]))
        {
            return (visible[0], true);
        }

        return visible.Count == 0 && Implicit(fallthrough, origin) is { } implied ? (implied, false) : null;
    }

    private static StructuredStatement? Implicit(Exit fallthrough, StructuredStatement origin)
    {
        var evidence = origin.Evidence;
        return fallthrough switch
        {
            Exit.Return => new StructuredStatement.Semantic(new SemanticStatement.Return(null, evidence), evidence),
            Exit.Continue => new StructuredStatement.Continue(evidence),
            _ => null
        };
    }

    /// <summary>可以照抄进守卫的出口：<c>continue</c>、<c>return</c> / <c>yield break</c>、返回一个简单值。</summary>
    private static bool IsKeywordExit(StructuredStatement statement) =>
        statement switch
        {
            StructuredStatement.Continue => true,
            StructuredStatement.Semantic { Statement: SemanticStatement.Return { Value: var value } } =>
                value is null || IsSimple(value),
            _ => false
        };

    /// <summary>常量、局部、形参，以及只包着它们的返回值转换（<c>abi.return_cast(0)</c> 即 <c>false</c>）/ <c>default</c> / <c>yield break</c>。</summary>
    private static bool IsSimple(SemanticExpression value) =>
        value switch
        {
            SemanticExpression.Constant or SemanticExpression.Local or SemanticExpression.Parameter => true,
            SemanticExpression.RuntimeIntrinsic { Name: "abi.return_cast" or "yield.break" or "Default" } intrinsic =>
                intrinsic.Arguments.All(IsSimple),
            _ => false
        };

    /// <summary>抄一份出口：同一个语句对象不出现在树的两处（有的趟按引用认语句）。</summary>
    private static StructuredStatement Copy(StructuredStatement exit) =>
        exit switch
        {
            StructuredStatement.Semantic semantic => semantic with { Statement = semantic.Statement with { } },
            _ => exit with { }
        };

    /// <summary>递归语句数：叶子语句一句，复合语句一句加它的内容；标签与发射时不写出来的语句不算。</summary>
    private static int Weight(StructuredStatement statement) =>
        statement switch
        {
            StructuredStatement.Block block => block.Statements.Sum(Weight),
            StructuredStatement.Label => 0,
            _ when StructuredContinuation.IsInvisible(statement) => 0,
            StructuredStatement.If conditional => 1 + Weight(conditional.Then) + (conditional.Else is { } otherwise ? Weight(otherwise) : 0),
            StructuredStatement.While loop => 1 + Weight(loop.Body),
            StructuredStatement.DoWhile loop => 1 + Weight(loop.Body),
            StructuredStatement.For loop => 1 + Weight(loop.Body),
            StructuredStatement.ForEach loop => 1 + Weight(loop.Body),
            StructuredStatement.Using resource => 1 + Weight(resource.Body),
            StructuredStatement.Try guarded => 1 + StructuredBlocks.Children(guarded).Sum(Weight),
            StructuredStatement.Switch selection => 1 + selection.Cases.Sum(item => Weight(item.Body)) + Weight(selection.Default),
            _ => 1
        };
}
