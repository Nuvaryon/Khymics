using System.Collections.Immutable;
using System.Text.RegularExpressions;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// il2cpp 的 <c>try { B } finally { F }</c> 落到 C++ 里是 catch-all + 再抛：
/// <c>try { B } catch (Exception e) { F; throw e; }</c>，正常路上每个离开 try 的出口（落出 try 体、
/// try 里的 return / break / continue / 跳出去的 goto，即 IL 的 leave）各带一份 F。
/// 那份 F 可能在 try 后面紧跟着，也可能在 try 体里出口之前——clang 把 F 抄到各出口，LSDA 还把正常路上
/// 那份 F 的调用登记给同一个 catch（2022.3 的 leave 目标写法、2021+ 的 FinallyHelper 都会这样）。
/// 每个正常出口都找到一份 F 时就是源码的 finally：拿掉这些副本。异常路那一份也有时被 clang 复制成不同的
/// SSA 版本，比较时忽略局部编号。有出口找不到 F 的（F 在别处、不是 finally）保持 catch 写法。
/// 形状来自 il2cpp 的 IL2CPP_LEAVE / RETHROW_IF_UNHANDLED 宏与 FinallyHelper，2020–6000 一致。
/// </summary>
public sealed partial class TryFinallyPass : IStructuredResugaringPass
{
    public StructuredStatement.Block Rewrite(
        StructuredStatement.Block body,
        StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        // 外层先成了 finally，内层处理器里重抛前那句清零才看得出是死写（见 DeadOnUnwind）：到不动点为止（封顶防意外）。
        for (var round = 0; round < 3; round++)
        {
            var gotos = new Dictionary<string, int>(StringComparer.Ordinal);
            StructuredLabels.CountGotos(body, gotos);
            var run = new TryFinallyPass
            {
                _rootBody = body,
                _uses = StructuredExpressionWalk.CountLocals(body),
                _definitions = CollectDefinitions(body),
                _gotos = gotos,
                _unwinding = Unwinding.Of(body),
                _methodName = TraceMisses ? context.Semantic.Method.ToString() : null
            };
            var next = run.RewriteBlock(body);
            if (StructuredDump.Key(next) == StructuredDump.Key(body))
            {
                return next;
            }

            body = next;
        }

        return body;
    }

    /// <summary>
    /// 重抛之后哪些局部再也读不到：方法里每个处理器都以抛出收尾（catch-all 再抛）或是 finally——没有接住了就往下走的 catch，
    /// 异常一路展开到方法外面，路上只跑这些处理器。除了正在认的这一个，别的处理器都没提到、也没被 lambda 捕获的局部，
    /// 重抛前那次写就没人读。
    /// </summary>
    private sealed class Unwinding
    {
        private readonly Dictionary<int, int> _handlers = [];
        private readonly HashSet<int> _captured = [];
        private bool _swallows;

        public static Unwinding Of(StructuredStatement.Block body)
        {
            var result = new Unwinding();
            result.Visit(body);
            foreach (var lambda in StructuredExpressionWalk.All(body).OfType<SemanticExpression.Lambda>())
            {
                foreach (var captured in SemanticExpressionWalk.All(lambda).OfType<SemanticExpression.Local>())
                {
                    result._captured.Add(captured.Id);
                }
            }

            return result;
        }

        /// <summary><paramref name="local"/> 只在正在认的那个处理器里出现、重抛之后读不到。</summary>
        public bool Dead(int local) =>
            !_swallows
            && !_captured.Contains(local)
            && _handlers.GetValueOrDefault(local) <= 1;

        private void Visit(StructuredStatement statement)
        {
            if (statement is StructuredStatement.Try guarded)
            {
                foreach (var clause in guarded.AllCatches())
                {
                    var settledClause = clause.Exception is { } clauseEx
                        ? SettledRethrow(clause.Body.Statements, clauseEx.Id)
                        : clause.Body.Statements;
                    if (!guarded.IsFault && HandlerMayCompleteWithoutThrowing(settledClause))
                    {
                        _swallows = true;
                    }

                    var clauseLocals = new HashSet<int>();
                    if (clause.Filter is { } filter)
                    {
                        foreach (var local in SemanticExpressionWalk.All(filter).OfType<SemanticExpression.Local>())
                        {
                            clauseLocals.Add(local.Id);
                        }
                    }

                    foreach (var local in StructuredExpressionWalk.All(StructuredStatementFactory.Block(settledClause))
                        .OfType<SemanticExpression.Local>())
                    {
                        clauseLocals.Add(local.Id);
                    }

                    foreach (var id in clauseLocals)
                    {
                        _handlers[id] = _handlers.GetValueOrDefault(id) + 1;
                    }
                }

                if (guarded.EffectiveFinally is { } fin)
                {
                    foreach (var local in StructuredExpressionWalk.All(fin)
                        .OfType<SemanticExpression.Local>()
                        .Select(local => local.Id)
                        .Distinct())
                    {
                        _handlers[local] = _handlers.GetValueOrDefault(local) + 1;
                    }
                }
            }

            if (statement is StructuredStatement.Block block)
            {
                foreach (var item in block.Statements)
                {
                    Visit(item);
                }

                return;
            }

            foreach (var child in StructuredBlocks.Children(statement))
            {
                Visit(child);
            }
        }

        private static bool HandlerMayCompleteWithoutThrowing(ImmutableArray<StructuredStatement> statements)
        {
            var last = statements.LastOrDefault(item => !StructuredContinuation.IsInvisible(item));
            if (last is not StructuredStatement.Semantic { Statement: SemanticStatement.Throw })
            {
                return true;
            }

            // 即使末句是 throw，handler 内部若有提早 return / break / continue / 跳出 handler 的 goto，也会吞掉异常并读到局部值。
            var innerLabels = CollectLabels(StructuredStatementFactory.Block(statements));
            var mayExit = false;
            void Scan(StructuredStatement node, int loops, int switches)
            {
                if (mayExit)
                {
                    return;
                }

                switch (node)
                {
                    case StructuredStatement.Semantic { Statement: SemanticStatement.Return }:
                        mayExit = true;
                        break;
                    case StructuredStatement.Break when loops == 0 && switches == 0:
                    case StructuredStatement.Continue when loops == 0:
                    case StructuredStatement.GotoCase when switches == 0:
                        mayExit = true;
                        break;
                    case StructuredStatement.Goto jump when !innerLabels.Contains(jump.TargetLabel):
                        mayExit = true;
                        break;
                    case StructuredStatement.Block block:
                        foreach (var child in block.Statements)
                        {
                            Scan(child, loops, switches);
                        }

                        break;
                    case StructuredStatement.If conditional:
                        Scan(conditional.Then, loops, switches);
                        if (conditional.Else is { } otherwise)
                        {
                            Scan(otherwise, loops, switches);
                        }

                        break;
                    case StructuredStatement.While loop:
                        Scan(loop.Body, loops + 1, switches);
                        break;
                    case StructuredStatement.DoWhile loop:
                        Scan(loop.Body, loops + 1, switches);
                        break;
                    case StructuredStatement.For loop:
                        Scan(loop.Body, loops + 1, switches);
                        break;
                    case StructuredStatement.ForEach loop:
                        Scan(loop.Body, loops + 1, switches);
                        break;
                    case StructuredStatement.Using scoped:
                        Scan(scoped.Body, loops, switches);
                        break;
                    case StructuredStatement.Switch selection:
                        foreach (var item in selection.Cases)
                        {
                            Scan(item.Body, loops, switches + 1);
                        }

                        Scan(selection.Default, loops, switches + 1);
                        break;
                    case StructuredStatement.Try inner:
                        Scan(inner.Body, loops, switches);
                        Scan(inner.Handler, loops, switches);
                        if (!inner.Catches.IsDefaultOrEmpty)
                        {
                            foreach (var c in inner.Catches)
                            {
                                Scan(c.Body, loops, switches);
                            }
                        }

                        if (inner.Finally is { } fin)
                        {
                            Scan(fin, loops, switches);
                        }

                        break;
                }
            }

            foreach (var stmt in statements)
            {
                Scan(stmt, 0, 0);
            }

            return mayExit;
        }
    }

    private enum DefinitionKind
    {
        Expression,
        Opaque
    }

    private readonly record struct Definition(DefinitionKind Kind, SemanticExpression? Expression);

    private StructuredStatement.Block? _rootBody;

    private Unwinding? _unwinding;

    /// <summary>整份方法体里每个局部的全部赋值：判两份 F 里编号不同的局部是不是同一颗值（见 <see cref="DistinctValues"/>）。</summary>
    private Dictionary<int, List<Definition>>? _definitions;

    /// <summary>整份方法体里各标签被 goto 引用的次数。</summary>
    private Dictionary<string, int>? _gotos;

    /// <summary>整份方法体里各局部出现的次数（判断返回值临时变量是不是只为这次 return 而设）。</summary>
    private Dictionary<int, int>? _uses;

    /// <summary>IL2CPP_TRACE_FINALLY=1：catch-all + 再抛像 finally、却没收成的 try 卡在哪一步（[finally-miss]）。</summary>
    private static readonly bool TraceMisses = Environment.GetEnvironmentVariable("IL2CPP_TRACE_FINALLY") == "1";

    private string? _methodName;

    private StructuredStatement.Block RewriteBlock(StructuredStatement.Block block)
    {
        var statements = DistributeSharedCopies(block.Statements).Select(RewriteNested).ToList();
        var output = new List<StructuredStatement>(statements.Count);
        for (var index = 0; index < statements.Count; index++)
        {
            if (statements[index] is StructuredStatement.Try { Body.Statements.IsEmpty: true } emptyTry
                && !StructuredBlocks.Children(emptyTry).Any(StructuredLabels.ContainsLabel))
            {
                if (emptyTry.EffectiveFinally is { } emptyFinally)
                {
                    output.AddRange(emptyFinally.Statements);
                }

                continue;
            }

            if (statements[index] is StructuredStatement.Try guarded && TryFinallyBody(guarded, out var finallyBody))
            {
                // finally 体为空（Dispose 是空方法被内联掉了）：catch-all + 再抛什么都不做，整个 try 拆掉。
                if (finallyBody.Statements.All(StructuredContinuation.IsInvisible))
                {
                    output.AddRange(guarded.Body.Statements);
                    continue;
                }

                if (TryAsFinallyFlexible(guarded, finallyBody, statements, index, output, out var consumed))
                {
                    index += consumed;
                    continue;
                }

                // 出口前的 F 被守卫翻转写成了提前跳出（见 FoldEarlyExits）：换回去再认一次，认不出就照旧。
                var unfolded = statements.Take(index).ToList();
                unfolded.Add(guarded with { Body = FoldEarlyExitsDeep(guarded.Body) });
                unfolded.AddRange(FoldEarlyExits(statements.Skip(index + 1).ToList()));
                if (TryAsFinallyFlexible((StructuredStatement.Try)unfolded[index], finallyBody, unfolded, index, output, out consumed))
                {
                    statements = unfolded;
                    index += consumed;
                    continue;
                }

                if (TraceMisses)
                {
                    TraceMiss(guarded, finallyBody, statements, index);
                }
            }
            else if (statements[index] is StructuredStatement.Try outerCatch
                && TryNestedFinallyInCatch(outerCatch, out var innerIndex, out var innerTry, out var nestedFinally))
            {
                if (nestedFinally.Statements.All(StructuredContinuation.IsInvisible))
                {
                    output.Add(outerCatch with
                    {
                        Handler = StructuredStatementFactory.Block([
                            .. outerCatch.Handler.Statements.Take(innerIndex),
                            .. innerTry.Body.Statements,
                            .. outerCatch.Handler.Statements.Skip(innerIndex + 1)
                        ])
                    });
                    continue;
                }

                if (TryAsCatchFinallyFlexible(outerCatch, innerTry, innerIndex, nestedFinally, statements, index, output, out var consumed))
                {
                    index += consumed;
                    continue;
                }

                var unfoldedCatch = statements.Take(index).ToList();
                unfoldedCatch.Add(outerCatch with { Body = FoldEarlyExitsDeep(outerCatch.Body) });
                unfoldedCatch.AddRange(FoldEarlyExits(statements.Skip(index + 1).ToList()));
                if (TryAsCatchFinallyFlexible((StructuredStatement.Try)unfoldedCatch[index], innerTry, innerIndex, nestedFinally, unfoldedCatch, index, output, out consumed))
                {
                    statements = unfoldedCatch;
                    index += consumed;
                    continue;
                }

                if (TraceMisses)
                {
                    var (vars, _) = BuildEquivalentVariants(nestedFinally);
                    var strippedCheck = StripExitCopies(((StructuredStatement.Try)unfoldedCatch[index]).Body, nestedFinally, vars);
                    Console.Error.WriteLine(
                        $"[finally-catch-miss] {_methodName} innerIsFinally={innerTry.IsFinally} variants={vars.Count} "
                        + $"strippedOuter={(strippedCheck is null ? "null" : $"copies={strippedCheck.Copies},falls={strippedCheck.FallsThrough}")} "
                        + $"finally={StructuredDump.Key(nestedFinally)}");
                }
            }
            else if (statements[index] is StructuredStatement.Try asyncClause
                && TryFoldAsyncTryClause(asyncClause, statements, index, output, out var asyncConsumed))
            {
                index += asyncConsumed;
                continue;
            }
            else if (statements[index] is StructuredStatement.Try flagGuarded
                && TryFoldFlagDispatchedFinally(flagGuarded, statements, index, output, out var flagConsumed))
            {
                index += flagConsumed;
                continue;
            }

            output.Add(statements[index]);
        }

        return StructuredStatementFactory.Block(output);
    }

    /// <summary>
    /// 没收成的原因：有出口前找不到那份 F（exit），落出 try 体的那条路上找不到（fallthrough），或别的（other）。
    /// 打出 F 的首句，便于按 Dispose / Monitor.Exit / 别的清理归类。
    /// </summary>
    private void TraceMiss(StructuredStatement.Try guarded, StructuredStatement.Block finallyBody, List<StructuredStatement> statements, int index)
    {
        var stripped = StripExitCopies(guarded.Body, finallyBody);
        var reason = stripped is null
            ? "exit"
            : stripped.FallsThrough && MatchTrailingCopy(statements, index + 1 + NonThrowingRun(statements, index + 1), finallyBody) == 0 && MatchTrailingCopy(statements, index + 1, finallyBody) == 0
                ? "fallthrough"
                : "other";
        var first = finallyBody.Statements.FirstOrDefault(item => !StructuredContinuation.IsInvisible(item));
        var shown = first is null ? "-" : StructuredDump.Render(StructuredStatementFactory.Block([first])).ReplaceLineEndings(" ");
        Console.Error.WriteLine($"[finally-miss] {_methodName}\t{reason}\t{(shown.Length > 160 ? shown[..160] : shown)}");
    }

    /// <summary>
    /// clang 把两条臂各自 try 后面那份相同的 F 并成一份、放到汇合之后：
    /// <c>if (c) { …; try { A } catch { F; throw; } } else { …; try { B } catch { F; throw; } } F;</c>
    /// （两条臂各有一个 foreach，枚举器同型、落在同一格上，两份 Dispose 一模一样）。if 的每条臂都以这样的 try 收尾、
    /// 它们的 F 都是 if 后面那一段时，把那一段还给各臂（接在各自的 try 后面），两种写法等价；之后各臂按常规认 finally。
    /// </summary>
    private ImmutableArray<StructuredStatement> DistributeSharedCopies(ImmutableArray<StructuredStatement> statements)
    {
        for (var index = 0; index < statements.Length - 1; index++)
        {
            if (statements[index] is not StructuredStatement.If { Else: not null } conditional
                || SharedCopyLength(conditional, statements, index + 1) is not (> 0 and var length))
            {
                continue;
            }

            var copy = statements.Skip(index + 1).Take(length).ToImmutableArray();
            if (copy.Any(item => CollectLabels(item).Count > 0))
            {
                continue;
            }

            statements =
            [
                .. statements.Take(index),
                AppendToArms(conditional, copy),
                .. statements.Skip(index + 1 + length)
            ];
        }

        return statements;
    }

    /// <summary>if 的每条臂（else 里再套的 if / else 同理）末尾的 try 都拿 <paramref name="after"/> 起的同一段当 F：那一段的语句数；不是就 0。</summary>
    private int SharedCopyLength(StructuredStatement.If conditional, IReadOnlyList<StructuredStatement> statements, int after)
    {
        int Arm(StructuredStatement.Block arm)
        {
            var last = arm.Statements.LastOrDefault(item => !StructuredContinuation.IsInvisible(item));
            switch (last)
            {
                case StructuredStatement.If { Else: not null } nested:
                    return SharedCopyLength(nested, statements, after);
                case StructuredStatement.Try { IsFinally: false, IsFault: false, Finally: null } guarded
                    when guarded.Catches.IsDefaultOrEmpty && TryFinallyBody(guarded, out var finallyBody):
                    // 和 TryAsFinally 一样，那份 F 之前可以夹着不会抛的语句（它们随 F 一起还给各臂，先后不变）。
                    var nonThrowing = NonThrowingRun(statements, after);
                    foreach (var candidate in new[] { finallyBody, NullGuarded(finallyBody), Unguarded(finallyBody) })
                    {
                        for (var absorbed = 0; candidate is not null && absorbed <= nonThrowing; absorbed++)
                        {
                            if (MatchTrailingCopy(statements, after + absorbed, candidate) is > 0 and var matched)
                            {
                                return absorbed + matched;
                            }
                        }
                    }

                    return 0;
                default:
                    return 0;
            }
        }

        var then = Arm(conditional.Then);
        return then > 0 && Arm(conditional.Else!) == then ? then : 0;
    }

    private static StructuredStatement.If AppendToArms(StructuredStatement.If conditional, ImmutableArray<StructuredStatement> copy)
    {
        StructuredStatement.Block Arm(StructuredStatement.Block arm)
        {
            var last = arm.Statements.Length - 1;
            while (StructuredContinuation.IsInvisible(arm.Statements[last]))
            {
                last--;
            }

            return arm.Statements[last] is StructuredStatement.If { Else: not null } nested
                ? arm with { Statements = arm.Statements.SetItem(last, AppendToArms(nested, copy)) }
                : arm with { Statements = arm.Statements.InsertRange(last + 1, copy) };
        }

        return conditional with { Then = Arm(conditional.Then), Else = Arm(conditional.Else!) };
    }

    /// <summary>
    /// 「<c>if (c) J; rest; J</c>」与「<c>if (!c) { rest } J</c>」等价：J 是同一句跳转（return / break / continue / goto / throw），
    /// rest 落出去也到那句 J。减嵌套的守卫翻转常把出口前那份 F 写成前者——FindApplicationChildNodeWithPath 的 foreach 之后是
    /// <c>if (d == null) continue; d.Dispose(); continue;</c>，F 是 <c>if (d != null) d.Dispose();</c>。认 finally 时换回后者再比。
    /// 从离 J 最近的守卫往前折；rest 里有标签的不折（别处可能跳进来）。
    /// </summary>
    private static List<StructuredStatement> FoldEarlyExits(List<StructuredStatement> statements)
    {
        var current = statements;
        while (true)
        {
            var last = StructuredContinuation.PreviousVisible(current, current.Count);
            if (last < 1 || !IsJump(current[last]))
            {
                return current;
            }

            var exit = StructuredDump.Key(current[last]);
            var guard = -1;
            for (var index = last - 1; index >= 0 && guard < 0; index--)
            {
                if (current[index] is StructuredStatement.If { Else: null } conditional
                    && conditional.Then.Statements.Where(item => !StructuredContinuation.IsInvisible(item)).ToArray() is [var jump]
                    && StructuredDump.Key(jump) == exit)
                {
                    guard = index;
                }
            }

            var rest = guard < 0 ? [] : current.GetRange(guard + 1, last - guard - 1);
            if (guard < 0 || rest.Any(item => CollectLabels(item).Count > 0))
            {
                return current;
            }

            var early = (StructuredStatement.If)current[guard];
            var folded = current.Take(guard).ToList();
            folded.Add(new StructuredStatement.If(
                StructuredStatementFactory.Negate(early.Condition),
                StructuredStatementFactory.Block(rest),
                null,
                early.Evidence));
            folded.AddRange(current.Skip(last));
            current = folded;
        }
    }

    private static bool IsJump(StructuredStatement statement) =>
        statement is StructuredStatement.Break or StructuredStatement.Continue or StructuredStatement.Goto or StructuredStatement.GotoCase
            or StructuredStatement.Semantic { Statement: SemanticStatement.Return or SemanticStatement.Throw };

    private static StructuredStatement.Block FoldEarlyExitsDeep(StructuredStatement.Block block) =>
        StructuredStatementFactory.Block(FoldEarlyExits(block.Statements.Select(FoldEarlyExitsNested).ToList()));

    private static StructuredStatement FoldEarlyExitsNested(StructuredStatement statement) =>
        statement switch
        {
            StructuredStatement.Block nested => FoldEarlyExitsDeep(nested),
            StructuredStatement.If conditional => conditional with
            {
                Then = FoldEarlyExitsDeep(conditional.Then),
                Else = conditional.Else is { } otherwise ? FoldEarlyExitsDeep(otherwise) : null
            },
            StructuredStatement.While loop => loop with { Body = FoldEarlyExitsDeep(loop.Body) },
            StructuredStatement.DoWhile loop => loop with { Body = FoldEarlyExitsDeep(loop.Body) },
            StructuredStatement.For loop => loop with { Body = FoldEarlyExitsDeep(loop.Body) },
            StructuredStatement.ForEach loop => loop with { Body = FoldEarlyExitsDeep(loop.Body) },
            StructuredStatement.Using scoped => scoped with { Body = FoldEarlyExitsDeep(scoped.Body) },
            StructuredStatement.Switch selection => selection with
            {
                Cases = selection.Cases.Select(item => item with { Body = FoldEarlyExitsDeep(item.Body) }).ToImmutableArray(),
                Default = FoldEarlyExitsDeep(selection.Default)
            },
            StructuredStatement.Try guarded => guarded with
            {
                Body = FoldEarlyExitsDeep(guarded.Body),
                Handler = FoldEarlyExitsDeep(guarded.Handler),
                Catches = guarded.Catches.IsDefault
                    ? guarded.Catches
                    : [.. guarded.Catches.Select(c => c with { Body = FoldEarlyExitsDeep(c.Body) })],
                Finally = guarded.Finally is { } fin ? FoldEarlyExitsDeep(fin) : null
            },
            _ => statement
        };

    /// <summary>
    /// 路径敏感 finally 匹配：对单个资源清理块同时允许「带判空（<c>if (x != null) x.Dispose()</c>）」与
    /// 「去判空（<c>x.Dispose()</c>）」两种等价变体按各自出口独立匹配（LLVM 常在已证明非空的正常出口删去判空、
    /// 而另一出口或异常路保留判空）；只要任一路径或处理器带判空，均发射安全的判空形态。
    /// </summary>
    private bool TryAsFinallyFlexible(
        StructuredStatement.Try guarded,
        StructuredStatement.Block finallyBody,
        List<StructuredStatement> statements,
        int index,
        List<StructuredStatement> output,
        out int consumed)
    {
        if (TryAsFinally(guarded, finallyBody, statements, index, output, out consumed)
            || NullGuarded(finallyBody) is { } guardedBody
            && TryAsFinally(guarded, guardedBody, statements, index, output, out consumed)
            || Unguarded(finallyBody) is { } unguardedBody
            && TryAsFinally(guarded, unguardedBody, statements, index, output, out consumed, emitted: finallyBody))
        {
            return true;
        }

        // 混合路径回退：部分出口带判空、部分出口已去判空。
        var (variants, safeEmitted) = BuildEquivalentVariants(finallyBody);
        return variants.Count > 1
            && TryAsFinally(guarded, safeEmitted, statements, index, output, out consumed, emitted: safeEmitted, variants: variants);
    }

    private bool TryAsCatchFinallyFlexible(
        StructuredStatement.Try outer,
        StructuredStatement.Try inner,
        int innerIndex,
        StructuredStatement.Block finallyBody,
        List<StructuredStatement> statements,
        int index,
        List<StructuredStatement> output,
        out int consumed)
    {
        if (TryAsCatchFinally(outer, inner, innerIndex, finallyBody, statements, index, output, out consumed)
            || NullGuarded(finallyBody) is { } guardedBody
            && TryAsCatchFinally(outer, inner, innerIndex, guardedBody, statements, index, output, out consumed)
            || Unguarded(finallyBody) is { } unguardedBody
            && TryAsCatchFinally(outer, inner, innerIndex, unguardedBody, statements, index, output, out consumed, emitted: finallyBody))
        {
            return true;
        }

        var (variants, safeEmitted) = BuildEquivalentVariants(finallyBody);
        return variants.Count > 1
            && TryAsCatchFinally(outer, inner, innerIndex, safeEmitted, statements, index, output, out consumed, emitted: safeEmitted, variants: variants);
    }

    private static (List<List<StructuredStatement>> Variants, StructuredStatement.Block SafeEmitted) BuildEquivalentVariants(
        StructuredStatement.Block finallyBody)
    {
        var baseVisible = finallyBody.Statements.Where(item => !StructuredContinuation.IsInvisible(item)).ToList();
        if (Unguarded(finallyBody) is { } bare)
        {
            var bareVisible = bare.Statements.Where(item => !StructuredContinuation.IsInvisible(item)).ToList();
            if (bareVisible.Count > 0)
            {
                return ([baseVisible, bareVisible], finallyBody);
            }
        }
        else if (NullGuarded(finallyBody) is { } guarded)
        {
            var guardedVisible = guarded.Statements.Where(item => !StructuredContinuation.IsInvisible(item)).ToList();
            if (guardedVisible.Count > 0)
            {
                return ([guardedVisible, baseVisible], guarded);
            }
        }

        return ([baseVisible], finallyBody);
    }

    /// <summary>
    /// 每个正常出口都找到一份 <paramref name="finallyBody"/> 时收成 try/finally 写进 <paramref name="output"/>，
    /// <paramref name="consumed"/> 是额外吃掉的后续语句数。
    /// </summary>
    /// <param name="emitted">写进 finally 的体；不给就是比对用的 <paramref name="finallyBody"/>（见 <see cref="Unguarded"/>）。</param>
    private bool TryAsFinally(
        StructuredStatement.Try guarded,
        StructuredStatement.Block finallyBody,
        List<StructuredStatement> statements,
        int index,
        List<StructuredStatement> output,
        out int consumed,
        StructuredStatement.Block? emitted = null,
        IReadOnlyList<List<StructuredStatement>>? variants = null)
    {
        consumed = 0;
        if (StripExitCopies(guarded.Body, finallyBody, variants) is not { } stripped)
        {
            return false;
        }

        // 落出 try 体的那条路：F 要么已在体尾拿掉，要么紧跟在 try 后面。try 和那份 F 之间
        // 夹着不会抛的语句（LSDA 只登记调用点，体末没有调用的那几句落在区间外）：它们在 try 里
        // 和在 try 外没有分别，并进 try 体再找 F。F 自己也可能不会抛（<c>_isInUpdate = false</c>，sanandreas WorldSystem.Update）：
        // 只并到第一份 F 之前，不把它也吞进去。
        var absorbed = 0;
        var trailing = 0;
        if (stripped.FallsThrough)
        {
            var nonThrowing = NonThrowingRun(statements, index + 1);
            while ((trailing = MatchTrailingCopy(statements, index + 1 + absorbed, finallyBody, variants)) == 0 && absorbed < nonThrowing)
            {
                absorbed++;
            }
        }
        if (!((!stripped.FallsThrough || trailing > 0) && (stripped.Copies > 0 || trailing > 0)))
        {
            return false;
        }

        var run = WithoutUnhandledMarkers(guarded, statements.Skip(index + 1).Take(absorbed).ToList());
        var body = absorbed == 0
            ? stripped.Body
            : StructuredStatementFactory.Block([.. stripped.Body.Statements, .. run]);
        var after = index + absorbed + trailing + 1;
        if (TryFoldReturn(body, statements, after) is { } returning)
        {
            output.Add(new StructuredStatement.Try(returning, emitted ?? finallyBody, guarded.Evidence, null, null, IsFinally: true));
            consumed = after - index;
            return true;
        }

        // 体尾是一句不带值的 return / yield break（共用的返回块被抄进了 try 体）：`try { S; return; } finally { F }` 与
        // `try { S } finally { F } return;` 是一回事，写成后者——try 体里只剩那个循环，foreach / using 才认得出来。
        var exit = StructuredContinuation.PreviousVisible(body.Statements, body.Statements.Length);
        if (exit > 0 && IsValuelessReturn(body.Statements[exit]))
        {
            output.Add(new StructuredStatement.Try(
                StructuredStatementFactory.Block(body.Statements.RemoveAt(exit)),
                emitted ?? finallyBody,
                guarded.Evidence,
                null,
                null,
                IsFinally: true));
            output.Add(body.Statements[exit]);
            consumed = absorbed + trailing;
            return true;
        }

        output.Add(new StructuredStatement.Try(body, emitted ?? finallyBody, guarded.Evidence, null, null, IsFinally: true));
        consumed = absorbed + trailing;
        return true;
    }

    private bool TryNestedFinallyInCatch(
        StructuredStatement.Try outer,
        out int innerIndex,
        out StructuredStatement.Try inner,
        out StructuredStatement.Block finallyBody)
    {
        innerIndex = -1;
        inner = default!;
        finallyBody = default!;
        if (outer.IsFinally || outer.IsFault || !outer.Catches.IsDefaultOrEmpty || outer.Finally is not null || !IsCatchAllType(outer.CatchType))
        {
            return false;
        }

        var handlerStatements = outer.Handler.Statements;
        for (var i = 0; i < handlerStatements.Length; i++)
        {
            var statement = handlerStatements[i];
            if (statement is StructuredStatement.Try candidate && innerIndex < 0)
            {
                if (!candidate.IsFinally && TryFinallyBody(candidate, out var candidateFinally))
                {
                    innerIndex = i;
                    inner = candidate;
                    finallyBody = candidateFinally;
                    continue;
                }

                if (candidate.IsFinally && !candidate.IsFault && candidate.Catches.IsDefaultOrEmpty && candidate.Finally is null)
                {
                    innerIndex = i;
                    inner = candidate;
                    finallyBody = candidate.Handler;
                    continue;
                }
            }

            if (innerIndex >= 0 && inner.IsFinally && IsValuelessReturn(statement)
                && handlerStatements.Skip(i + 1).All(StructuredContinuation.IsInvisible))
            {
                continue;
            }

            if (!IsNonThrowingArm(statement))
            {
                return false;
            }
        }

        return innerIndex >= 0;
    }

    private static bool IsCatchAllType(TypeConstraint? catchType) =>
        catchType is null
            or TypeConstraint.Unknown
            or TypeConstraint.ManagedReference { Type: null or { Namespace: "System", Name: "Exception" or "Object" } };

    /// <summary>
    /// ECMA-334 §13.11：<c>try { A } catch (Exception e) { C } finally { F }</c> 等价于
    /// <c>try { try { A } catch (Exception e) { C } } finally { F }</c>。因为 catch-all 拦截了 A 的全部托管异常，
    /// clang 的 LSDA 只把 C 的调用点登记给外层 finally，生成 <c>try { A } catch (Exception e) { P; try { B } catch (Exception e2) { F; throw e2; } Q } F;</c>
    /// （P、Q 为不会抛出的前置/后置语句，例如 <c>as</c>）。A 与 B 的正常出口均有同一份 F 且 F 不引用 e 时，收成外层 finally。
    /// </summary>
    private bool TryAsCatchFinally(
        StructuredStatement.Try outer,
        StructuredStatement.Try inner,
        int innerIndex,
        StructuredStatement.Block finallyBody,
        List<StructuredStatement> statements,
        int index,
        List<StructuredStatement> output,
        out int consumed,
        StructuredStatement.Block? emitted = null,
        IReadOnlyList<List<StructuredStatement>>? variants = null)
    {
        consumed = 0;
        var finalHandler = emitted ?? finallyBody;
        if (outer.Exception is { } outerException && Mentions(finalHandler, outerException.Id))
        {
            return false;
        }

        if (StripExitCopies(outer.Body, finallyBody, variants) is not { } strippedOuter)
        {
            return false;
        }

        // 当内层 try 已被自底向上折叠成 `try { B } finally { F }` 时，B 的所有正常出口与落出均已由内层 finally 覆盖，
        // 无需再从 B 里剥离 F，也不得在 outer 之后再配尾随 F（否则 inner 落出会执行两次 F）。
        if (inner.IsFinally)
        {
            if (strippedOuter.FallsThrough)
            {
                return false;
            }

            var trailingHandler = outer.Handler.Statements.Skip(innerIndex + 1)
                .Where(item => !StructuredContinuation.IsInvisible(item))
                .ToList();
            if (trailingHandler.Count > 1 || (trailingHandler.Count == 1 && !IsValuelessReturn(trailingHandler[0])))
            {
                return false;
            }

            if (strippedOuter.Copies == 0 && StructuredContinuation.CanCompleteNormally(strippedOuter.Body))
            {
                return false;
            }

            var mergedFinallyHandler = StructuredStatementFactory.Block([
                .. outer.Handler.Statements.Take(innerIndex),
                .. inner.Body.Statements,
                .. outer.Handler.Statements.Skip(innerIndex + 1)
            ]);
            var liftedTryCatch = outer with
            {
                Body = strippedOuter.Body,
                Handler = mergedFinallyHandler
            };
            output.Add(new StructuredStatement.Try(
                StructuredStatementFactory.Block([liftedTryCatch]),
                finalHandler,
                outer.Evidence.Union(inner.Evidence),
                null,
                null,
                IsFinally: true));
            consumed = 0;
            return true;
        }

        if (StripExitCopies(inner.Body, finallyBody, variants) is not { } strippedInner)
        {
            return false;
        }

        var outerTailCovered = !strippedOuter.FallsThrough && StructuredContinuation.CanCompleteNormally(strippedOuter.Body);
        var innerTailCovered = !strippedInner.FallsThrough && StructuredContinuation.CanCompleteNormally(strippedInner.Body);
        var needsTrailing = strippedOuter.FallsThrough || strippedInner.FallsThrough;
        if (needsTrailing && (outerTailCovered || innerTailCovered))
        {
            return false;
        }

        if (innerTailCovered
            && outer.Handler.Statements.Skip(innerIndex + 1).Any(item => !StructuredContinuation.IsInvisible(item)))
        {
            return false;
        }

        var absorbed = 0;
        var trailing = 0;
        if (needsTrailing)
        {
            var nonThrowing = NonThrowingRun(statements, index + 1);
            while ((trailing = MatchTrailingCopy(statements, index + 1 + absorbed, finallyBody, variants)) == 0 && absorbed < nonThrowing)
            {
                absorbed++;
            }

            if (trailing == 0)
            {
                return false;
            }
        }
        else if (strippedOuter.Copies + strippedInner.Copies == 0)
        {
            return false;
        }

        var run = WithoutUnhandledMarkers(inner, statements.Skip(index + 1).Take(absorbed).ToList());
        var mergedHandler = StructuredStatementFactory.Block([
            .. outer.Handler.Statements.Take(innerIndex),
            .. strippedInner.Body.Statements,
            .. outer.Handler.Statements.Skip(innerIndex + 1)
        ]);
        var innerTryCatch = outer with
        {
            Body = strippedOuter.Body,
            Handler = mergedHandler
        };
        var outerBody = run.Count == 0
            ? StructuredStatementFactory.Block([innerTryCatch])
            : StructuredStatementFactory.Block([innerTryCatch, .. run]);
        output.Add(new StructuredStatement.Try(
            outerBody,
            finalHandler,
            outer.Evidence.Union(inner.Evidence),
            null,
            null,
            IsFinally: true));
        consumed = absorbed + trailing;
        return true;
    }

    private static bool IsValuelessReturn(StructuredStatement statement) =>
        statement is StructuredStatement.Semantic
        {
            Statement: SemanticStatement.Return
            {
                Value: null or SemanticExpression.RuntimeIntrinsic { Name: "yield.break", Arguments.IsDefaultOrEmpty: true }
            }
        };

    /// <summary>
    /// 正常路上给异常局部赋的 null（il2cpp 的 <c>__last_unhandled_exception = 0</c>，供 finally 之后的 RETHROW_IF_UNHANDLED 判断）：
    /// 收成 finally 之后再抛的判断没了，这个局部除了处理器（已拿掉）和这几句再没别处出现时，它们是死写，一并删掉——
    /// 留在 using 体尾（<c>Exception exception = null;</c>）还挡住 foreach 的识别。
    /// </summary>
    private List<StructuredStatement> WithoutUnhandledMarkers(StructuredStatement.Try guarded, List<StructuredStatement> run)
    {
        if (guarded.Exception is not SemanticExpression.Local { Id: var caught }
            || Mentions(guarded.Body, caught))
        {
            return run;
        }

        bool IsMarker(StructuredStatement statement) =>
            statement is StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: var target, Value: var value } }
            && IsLocal(target, caught)
            && IsNull(value);

        return _uses?.GetValueOrDefault(caught) == StructuredExpressionWalk.CountLocals(guarded).GetValueOrDefault(caught) + run.Count(IsMarker)
            ? run.Where(statement => !IsMarker(statement)).ToList()
            : run;
    }

    /// <summary>
    /// 源码的 finally 常是 <c>if (x != null) x.Dispose();</c>（foreach / using）。落地点那份里 x 已证非空，clang 把判空删了，
    /// 只剩 <c>x.Dispose();</c>；正常路上的副本还带着判空。取带判空的写法当 finally 体：异常路上判空恒真，两份一回事。
    /// F 的第一句以某个局部为接收者时才这样试。
    /// </summary>
    private static SemanticExpression.Local? UnwrapLocalReceiver(SemanticExpression? receiver) =>
        receiver switch
        {
            SemanticExpression.Local local => local,
            SemanticExpression.Unary { Operator: "cast" or "copy", Operand: var inner } => UnwrapLocalReceiver(inner),
            _ => null
        };

    private static SemanticExpression.Local? NullNotEqualTarget(SemanticExpression condition) =>
        condition switch
        {
            SemanticExpression.Binary { Operator: "!=", Left: var left, Right: var right } when IsNull(right) => UnwrapLocalReceiver(left),
            SemanticExpression.Binary { Operator: "!=", Left: var left, Right: var right } when IsNull(left) => UnwrapLocalReceiver(right),
            _ => null
        };

    private static StructuredStatement.Block? NullGuarded(StructuredStatement.Block finallyBody)
    {
        var first = finallyBody.Statements.FirstOrDefault(item => !StructuredContinuation.IsInvisible(item));
        if (first is not StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Expression { Value: SemanticExpression.Call call }
            }
            || UnwrapLocalReceiver(call.Receiver) is not { } receiver
            || receiver.Type is not (TypeConstraint.ManagedReference or TypeConstraint.Unknown))
        {
            return null;
        }

        var evidence = call.Evidence;
        var condition = new SemanticExpression.Binary(
            "!=",
            receiver,
            new SemanticExpression.Constant(0L, receiver.Type, evidence),
            new TypeConstraint.Integer(1, Signedness.Unsigned, evidence),
            evidence);
        return StructuredStatementFactory.Block([new StructuredStatement.If(condition, finallyBody, null, evidence)]);
    }

    /// <summary>
    /// 反过来的那一种：落地点那份是 <c>if (x != null) { x.M(); … }</c>，正常路上的副本只有体——x 在正常路上已被解引用过
    /// （Tracker 的 <c>streamReader.ReadToEnd()</c>），clang 证出非空、删了判空。按体去比各出口，finally 写带判空的那份
    /// （源码 using / foreach 的写法）：正常路上判空恒真，两份一回事。
    /// </summary>
    private static StructuredStatement.Block? Unguarded(StructuredStatement.Block finallyBody) =>
        finallyBody.Statements.Where(item => !StructuredContinuation.IsInvisible(item)).ToArray() is
            [StructuredStatement.If { Else: null } guard]
        && NullNotEqualTarget(guard.Condition) is { } receiver
        && guard.Then.Statements.FirstOrDefault(item => !StructuredContinuation.IsInvisible(item)) is StructuredStatement.Semantic
        {
            Statement: SemanticStatement.Expression { Value: SemanticExpression.Call call }
        }
        && UnwrapLocalReceiver(call.Receiver) is { } called
        && called.Id == receiver.Id
            ? guard.Then
            : null;

    private StructuredStatement RewriteNested(StructuredStatement statement) =>
        statement switch
        {
            StructuredStatement.Block nested => RewriteBlock(nested),
            StructuredStatement.If conditional => conditional with
            {
                Then = RewriteBlock(conditional.Then),
                Else = conditional.Else is { } otherwise ? RewriteBlock(otherwise) : null
            },
            StructuredStatement.While loop => loop with { Body = RewriteBlock(loop.Body) },
            StructuredStatement.DoWhile loop => loop with { Body = RewriteBlock(loop.Body) },
            StructuredStatement.For loop => loop with { Body = RewriteBlock(loop.Body) },
            StructuredStatement.ForEach loop => loop with { Body = RewriteBlock(loop.Body) },
            StructuredStatement.Using scoped => scoped with { Body = RewriteBlock(scoped.Body) },
            StructuredStatement.Switch selection => selection with
            {
                Cases = selection.Cases.Select(item => item with { Body = RewriteBlock(item.Body) }).ToImmutableArray(),
                Default = RewriteBlock(selection.Default)
            },
            StructuredStatement.Try guarded => guarded with
            {
                Body = RewriteBlock(guarded.Body),
                Handler = RewriteBlock(guarded.Handler),
                Catches = guarded.Catches.IsDefault
                    ? guarded.Catches
                    : [.. guarded.Catches.Select(c => c with { Body = RewriteBlock(c.Body) })],
                Finally = guarded.Finally is { } fin ? RewriteBlock(fin) : null
            },
            _ => statement
        };

    /// <summary><c>catch (Exception e) { F; throw e; }</c>：取出 F。带类型过滤的 <c>catch (IOException)</c> 绝不能误转成 <c>finally</c>。</summary>
    private bool TryFinallyBody(
        StructuredStatement.Try guarded,
        out StructuredStatement.Block finallyBody)
    {
        finallyBody = guarded.Handler;
        if (guarded.IsFinally || guarded.IsFault || !guarded.Catches.IsDefaultOrEmpty || guarded.Finally is not null || guarded.Exception is not { } exception || !IsCatchAllType(guarded.CatchType))
        {
            return false;
        }

        var statements = SettledRethrow(guarded.Handler.Statements, exception.Id);
        var last = statements.Length - 1;
        while (last >= 0 && StructuredContinuation.IsInvisible(statements[last]))
        {
            last--;
        }

        if (last < 0
            || statements[last] is not StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Throw { Value: SemanticExpression.Local thrown }
            }
            || thrown.Id != exception.Id)
        {
            return false;
        }

        var body = DropDeadResets(FoldEarlyRethrows(statements.RemoveRange(last, statements.Length - last), exception.Id), exception.Id);
        if (Mentions(StructuredStatementFactory.Block(body), exception.Id))
        {
            // F 里还用到 e 的是真 catch。
            return false;
        }

        finallyBody = StructuredStatementFactory.Block(body);
        return true;
    }

    /// <summary>
    /// 重抛前给局部的复位（landing pad 把返回值变量清成 null，紧接着清理、重抛）：之后的 F 里没再提到它、重抛之后也读不到
    /// （<see cref="Unwinding"/>），不是 F 的一部分。留着它正常出口就找不到同样的 F（JRaw.Create 的内层 using）。
    /// </summary>
    private ImmutableArray<StructuredStatement> DropDeadResets(ImmutableArray<StructuredStatement> statements, int exception)
    {
        var kept = statements.ToBuilder();
        for (var index = kept.Count - 1; index >= 0; index--)
        {
            if (kept[index] is StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: var target, Value: var value } }
                && ResetLocal(target) is { } reset
                && Pure(value, exception)
                && !kept.Skip(index + 1).Any(item => StructuredLiveness.Mentions(item, reset))
                && _unwinding?.Dead(reset) == true)
            {
                kept.RemoveAt(index);
            }
        }

        return kept.Count == statements.Length ? statements : kept.ToImmutable();
    }

    /// <summary>
    /// 写的是哪个局部：局部本身，或值类型局部的字段（landing pad 把异常指针存进和某个结构体局部共用的那格栈，
    /// 帧恢复写成 <c>position.Type = (JsonContainerType)e</c>——LLVM 按生存期复用栈格，JsonPosition.BuildPath）。
    /// </summary>
    private static int? ResetLocal(SemanticExpression target) =>
        target switch
        {
            SemanticExpression.Local local => local.Id,
            SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.Local { Type: TypeConstraint.ManagedValue } owner } => owner.Id,
            _ => null
        };

    /// <summary>求值没有副作用、也不会抛：常量、局部、默认值、它们的转换，接住的异常（不会是 null）上的字段读。</summary>
    private static bool Pure(SemanticExpression value, int exception) =>
        value switch
        {
            SemanticExpression.Constant or SemanticExpression.Local => true,
            SemanticExpression.RuntimeIntrinsic { Name: "Default", Arguments.Length: 0 } => true,
            SemanticExpression.Unary { Operator: "cast" or "box", Operand: var operand } => Pure(operand, exception),
            SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.Local { Id: var receiver } } => receiver == exception,
            _ => false
        };

    /// <summary>
    /// 处理器里的 <c>if (e != null) throw e;</c>（il2cpp 的 RETHROW_IF_UNHANDLED）：接住的异常不会是 null（<c>throw null</c> 抛的也是
    /// NullReferenceException），处理器里没改写过 e 时这句一定抛，else 臂和后面的语句都到不了——那是 finally 之后的代码被 clang 抄进处理器的一份
    /// （<c>GUILayout.Space(10f); continue;</c>，sanandreas VehicleSpawnerWindow 的 foreach）。收成 <c>throw …;</c> 后面才认得出 finally。
    /// 这里不查抛的是不是 e、之前有没有改写 e：调用方只收「最后一句是 <c>throw e;</c>、前面的 F 一次也不提 e」的处理器，
    /// 改写过 e（提到了 e）或抛的是别的值时都不会被认成 finally。
    /// </summary>
    private static ImmutableArray<StructuredStatement> SettledRethrow(ImmutableArray<StructuredStatement> statements, int exception)
    {
        for (var index = 0; index < statements.Length; index++)
        {
            if (statements[index] is StructuredStatement.If guard
                && guard.Condition is SemanticExpression.Binary { Operator: "!=" } test
                && (IsLocal(test.Left, exception) && IsNull(test.Right) || IsNull(test.Left) && IsLocal(test.Right, exception))
                && guard.Then.Statements.Where(item => !StructuredContinuation.IsInvisible(item)).ToArray() is
                    [StructuredStatement.Semantic { Statement: SemanticStatement.Throw } rethrow])
            {
                return [.. statements.Take(index), rethrow];
            }
        }

        return statements;
    }

    private static bool IsLocal(SemanticExpression expression, int local) =>
        expression is SemanticExpression.Local { Id: var id } && id == local;

    private static bool IsNull(SemanticExpression expression) =>
        expression is SemanticExpression.Constant { Value: null }
        || Khymics.Decompiler.Semantics.SemanticConstants.TryInt64(expression, out var value) && value == 0;

    /// <summary>
    /// 处理器里 F 的条件部分常被 clang 写成提前再抛：<c>if (!taken) throw e; Exit(); throw e;</c>。
    /// 「<c>if (c) throw e; rest; throw e;</c>」与「<c>if (!c) { rest } throw e;</c>」总是等价（rest 落出去也是那句 throw），
    /// 换成后者，F 才是不提 e 的 <c>if (taken) Exit();</c>。
    /// </summary>
    private static ImmutableArray<StructuredStatement> FoldEarlyRethrows(ImmutableArray<StructuredStatement> body, int exception)
    {
        for (var index = 0; index < body.Length; index++)
        {
            if (body[index] is StructuredStatement.If { Else: null } guard
                && guard.Then.Statements.Where(item => !StructuredContinuation.IsInvisible(item)).ToArray() is
                    [StructuredStatement.Semantic { Statement: SemanticStatement.Throw { Value: SemanticExpression.Local thrown } }]
                && thrown.Id == exception)
            {
                var rest = FoldEarlyRethrows(body[(index + 1)..], exception);
                return
                [
                    .. body.Take(index),
                    new StructuredStatement.If(
                        StructuredStatementFactory.Negate(guard.Condition),
                        StructuredStatementFactory.Block(rest),
                        null,
                        guard.Evidence)
                ];
            }
        }

        return body;
    }

    private sealed record Stripped(StructuredStatement.Block Body, int Copies, bool FallsThrough);

    /// <summary>
    /// 拿掉 try 体里每个正常出口前的那份 F。出口是 return、跳出 try 体的 break / continue / goto，以及落出体尾。
    /// 有一个 return / 跳出没带 F 就不是 finally（返回 null）；体尾没带 F 时记成 <see cref="Stripped.FallsThrough"/>，
    /// 由调用方去 try 后面找。
    /// </summary>
    private Stripped? StripExitCopies(
        StructuredStatement.Block body,
        StructuredStatement.Block finallyBody,
        IReadOnlyList<List<StructuredStatement>>? variants = null)
    {
        var effectiveVariants = variants is { Count: > 0 }
            ? variants
            : [finallyBody.Statements.Where(item => !StructuredContinuation.IsInvisible(item)).ToList()];
        if (effectiveVariants.All(v => v.Count == 0))
        {
            return null;
        }

        var stripper = new ExitStripper(this, effectiveVariants, CollectLabels(body), AssignedLocals(finallyBody), AssignedParameters(finallyBody));
        var stripped = stripper.Block(body, loops: 0, switches: 0);
        if (stripped is null)
        {
            return null;
        }

        var tail = stripper.Tail(stripped);
        return tail is null ? null : new Stripped(tail.Value.Body, stripper.Copies, !tail.Value.Covered);
    }

    private sealed class ExitStripper(
        TryFinallyPass owner,
        IReadOnlyList<List<StructuredStatement>> variants,
        HashSet<string> innerLabels,
        HashSet<int> assignedByFinally,
        HashSet<int> assignedParamsByFinally)
    {
        public int Copies { get; private set; }

        /// <summary>递归处理一个块：每个离开 try 的跳转之前拿掉一份 F。loops / switches 是当前所在的嵌套层数。</summary>
        public StructuredStatement.Block? Block(StructuredStatement.Block block, int loops, int switches)
        {
            var output = new List<StructuredStatement>(block.Statements.Length);
            foreach (var statement in block.Statements)
            {
                if (IsExit(statement, loops, switches))
                {
                    if (statement is StructuredStatement.Semantic { Statement: SemanticStatement.Return { Value: { } value } }
                        && !IndependentOfFinally(value))
                    {
                        return null;
                    }

                    if (!RemoveTrailingCopy(output))
                    {
                        var prev = StructuredContinuation.PreviousVisible(output, output.Count);
                        if (prev < 0
                            || output[prev] is not StructuredStatement.If { Else: not null } branch
                            || Tail(StructuredStatementFactory.Block([branch])) is not { Covered: true, Body.Statements: [var strippedBranch] })
                        {
                            return null;
                        }

                        output[prev] = strippedBranch;
                    }

                    Copies++;
                    output.Add(statement);
                    continue;
                }

                var next = Nested(statement, loops, switches);
                if (next is null)
                {
                    return null;
                }

                output.Add(next);
            }

            return StructuredStatementFactory.Block(output);
        }

        private StructuredStatement? Nested(StructuredStatement statement, int loops, int switches)
        {
            switch (statement)
            {
                case StructuredStatement.Block nested:
                    return Block(nested, loops, switches);
                case StructuredStatement.If conditional:
                {
                    var then = Block(conditional.Then, loops, switches);
                    var otherwise = conditional.Else is { } elseBlock ? Block(elseBlock, loops, switches) : null;
                    return then is null || conditional.Else is not null && otherwise is null
                        ? null
                        : conditional with { Then = then, Else = otherwise };
                }

                case StructuredStatement.While loop:
                    return Block(loop.Body, loops + 1, switches) is { } whileBody ? loop with { Body = whileBody } : null;
                case StructuredStatement.DoWhile loop:
                    return Block(loop.Body, loops + 1, switches) is { } doBody ? loop with { Body = doBody } : null;
                case StructuredStatement.For loop:
                    return Block(loop.Body, loops + 1, switches) is { } forBody ? loop with { Body = forBody } : null;
                case StructuredStatement.ForEach loop:
                    return Block(loop.Body, loops + 1, switches) is { } eachBody ? loop with { Body = eachBody } : null;
                case StructuredStatement.Using resource:
                    return Block(resource.Body, loops, switches) is { } usingBody ? resource with { Body = usingBody } : null;
                case StructuredStatement.Switch selection:
                {
                    var cases = ImmutableArray.CreateBuilder<StructuredStatement.SwitchCase>(selection.Cases.Length);
                    foreach (var item in selection.Cases)
                    {
                        if (Block(item.Body, loops, switches + 1) is not { } caseBody)
                        {
                            return null;
                        }

                        cases.Add(item with { Body = caseBody });
                    }

                    return Block(selection.Default, loops, switches + 1) is { } defaultBody
                        ? selection with { Cases = cases.MoveToImmutable(), Default = defaultBody }
                        : null;
                }

                case StructuredStatement.Try guarded:
                {
                    var inner = Block(guarded.Body, loops, switches);
                    if (inner is null)
                    {
                        return null;
                    }

                    if (!guarded.Catches.IsDefaultOrEmpty)
                    {
                        var catches = ImmutableArray.CreateBuilder<StructuredStatement.CatchClause>(guarded.Catches.Length);
                        foreach (var clause in guarded.Catches)
                        {
                            if (Block(clause.Body, loops, switches) is not { } clauseBody)
                            {
                                return null;
                            }

                            catches.Add(clause with { Body = clauseBody });
                        }

                        StructuredStatement.Block? finBody = null;
                        if (guarded.Finally is { } fin)
                        {
                            finBody = Block(fin, loops, switches);
                            if (finBody is null)
                            {
                                return null;
                            }
                        }

                        return guarded with { Body = inner, Catches = catches.MoveToImmutable(), Finally = finBody };
                    }

                    var handler = Block(guarded.Handler, loops, switches);
                    if (handler is null)
                    {
                        return null;
                    }

                    StructuredStatement.Block? extraFin = null;
                    if (guarded.Finally is { } extra && !ReferenceEquals(extra, guarded.Handler))
                    {
                        extraFin = Block(extra, loops, switches);
                        if (extraFin is null)
                        {
                            return null;
                        }
                    }

                    return guarded with { Body = inner, Handler = handler, Finally = extraFin };
                }

                default:
                    return statement;
            }
        }

        /// <summary>
        /// 落出体尾的那条路：体尾是一份 F 就拿掉（Covered）；体尾是 if/else 时两臂各自落出，各自要有 F。
        /// 体尾一定转移走（return / throw / 跳转）时没有落出的路。两臂只有一臂带 F 的不是 finally。
        /// </summary>
        public (StructuredStatement.Block Body, bool Covered)? Tail(StructuredStatement.Block block)
        {
            var statements = block.Statements.ToList();
            var last = StructuredContinuation.PreviousVisible(statements, statements.Count);
            if (last < 0)
            {
                return (block, false);
            }

            if (!StructuredContinuation.CanCompleteNormally(statements[last]))
            {
                return (block, true);
            }

            var trimmed = new List<StructuredStatement>(statements);
            if (RemoveTrailingCopy(trimmed))
            {
                Copies++;
                return (StructuredStatementFactory.Block(trimmed), true);
            }

            if (statements[last] is StructuredStatement.If { Else: { } otherwise } conditional)
            {
                var then = Tail(conditional.Then);
                var elseTail = Tail(otherwise);
                if (then is null || elseTail is null)
                {
                    return null;
                }

                if (then.Value.Covered != elseTail.Value.Covered)
                {
                    // 一臂自己转移走（出口前的 F 上面已经拿掉）：它没有落出的路，落出 try 体的只有另一臂，那一臂没带 F 就去 try 后面找。
                    return Transfers(then.Value.Covered ? conditional.Then : otherwise) ? (block, false) : null;
                }

                if (!then.Value.Covered)
                {
                    return (block, false);
                }

                statements[last] = conditional with { Then = then.Value.Body, Else = elseTail.Value.Body };
                return (StructuredStatementFactory.Block(statements), true);
            }

            return (block, false);
        }

        private static bool Transfers(StructuredStatement.Block block)
        {
            var statements = block.Statements.ToList();
            var last = StructuredContinuation.PreviousVisible(statements, statements.Count);
            return last >= 0 && !StructuredContinuation.CanCompleteNormally(statements[last]);
        }

        /// <summary>块末尾（跳过不可见语句）是不是任一等价变体 F：是就拿掉。</summary>
        private bool RemoveTrailingCopy(List<StructuredStatement> statements)
        {
            foreach (var expected in variants)
            {
                if (expected.Count == 0)
                {
                    continue;
                }

                var positions = new List<int>(expected.Count);
                var cursor = statements.Count;
                var matched = true;
                for (var index = expected.Count - 1; index >= 0; index--)
                {
                    cursor = StructuredContinuation.PreviousVisible(statements, cursor);
                    if (cursor < 0 || !owner.SameShape(statements[cursor], expected[index]))
                    {
                        matched = false;
                        break;
                    }

                    positions.Add(cursor);
                }

                if (matched)
                {
                    foreach (var position in positions)
                    {
                        statements.RemoveAt(position);
                    }

                    return true;
                }
            }

            return false;
        }

        private bool IsExit(StructuredStatement statement, int loops, int switches) =>
            statement switch
            {
                StructuredStatement.Semantic { Statement: SemanticStatement.Return } => true,
                StructuredStatement.Break => loops == 0 && switches == 0,
                StructuredStatement.Continue => loops == 0,
                StructuredStatement.GotoCase => switches == 0,
                StructuredStatement.Goto jump => !innerLabels.Contains(jump.TargetLabel),
                _ => false
            };

        /// <summary>返回值在 F 前后都一样：只由常量、F 没赋值的形参和 F 没赋值的局部经无异常纯运算组成。</summary>
        private bool IndependentOfFinally(SemanticExpression value) =>
            // 迭代器的 `yield break` 写成带标记值的 return：它不返回值。
            value is SemanticExpression.RuntimeIntrinsic { Name: "yield.break", Arguments.IsDefaultOrEmpty: true }
            || SemanticExpressionWalk.All(value).All(expression => expression switch
            {
                SemanticExpression.Local { Type: not TypeConstraint.ManagedByRef } local => !assignedByFinally.Contains(local.Id),
                SemanticExpression.Parameter { Type: not TypeConstraint.ManagedByRef } param => !assignedParamsByFinally.Contains(param.Index),
                SemanticExpression.Constant => true,
                SemanticExpression.Unary unary =>
                    unary.Operator is not ("*" or "deref" or "cast" or "unbox" or "unbox_any" or "checked_cast" or "box"
                        or "++" or "--" or "post++" or "post--" or "pre_inc" or "post_inc" or "pre_dec" or "post_dec"),
                SemanticExpression.Binary binary =>
                    binary.Operator is not ("/" or "%" or "/u" or "%u" or "div" or "rem" or "udiv" or "urem" or "sdiv" or "srem" or "div.un" or "rem.un")
                    || IsPureFloatDiv(binary),
                _ => false
            });
    }

    private static bool IsPureFloatDiv(SemanticExpression.Binary binary) =>
        binary.Operator is "/" or "%" or "div" or "rem"
        && binary.Type is TypeConstraint.Float
        && binary.Left.Type is not TypeConstraint.Integer
        && binary.Right.Type is not TypeConstraint.Integer;

    private static HashSet<string> CollectLabels(StructuredStatement statement)
    {
        var labels = new List<string>();
        StructuredLabels.CollectLabels(statement, labels);
        return new HashSet<string>(labels, StringComparer.Ordinal);
    }

    private static HashSet<int> AssignedLocals(StructuredStatement statement)
    {
        var result = new HashSet<int>();
        foreach (var sem in Semantics(statement))
        {
            var writes = Khymics.Decompiler.Semantics.SemanticVariableWrites.Of(sem);
            result.UnionWith(writes.Locals);
        }

        CollectHeaderWrittenLocals(statement, result);
        return result;
    }

    private static void CollectHeaderWrittenLocals(StructuredStatement statement, HashSet<int> locals)
    {
        switch (statement)
        {
            case StructuredStatement.ForEach { Item: { } item }:
                locals.Add(item.Id);
                break;
            case StructuredStatement.Using { Resource: var resource }:
                locals.Add(resource.Id);
                break;
            case StructuredStatement.Try guarded:
                foreach (var clause in guarded.AllCatches())
                {
                    if (clause.Exception is { } ex)
                    {
                        locals.Add(ex.Id);
                    }
                }

                break;
            case StructuredStatement.Block block:
                foreach (var child in block.Statements)
                {
                    CollectHeaderWrittenLocals(child, locals);
                }

                return;
        }

        foreach (var child in StructuredBlocks.Children(statement))
        {
            CollectHeaderWrittenLocals(child, locals);
        }
    }

    private static HashSet<int> AssignedParameters(StructuredStatement statement)
    {
        var result = new HashSet<int>();
        foreach (var sem in Semantics(statement))
        {
            var writes = Khymics.Decompiler.Semantics.SemanticVariableWrites.Of(sem);
            result.UnionWith(writes.Parameters);
        }

        return result;
    }

    /// <summary>
    /// 从 <paramref name="start"/> 起连续几句不会抛异常的语句：给局部 / 静态字段 / this 的字段赋常量、局部或形参，
    /// 没有调用、没有数组 / 对象访问（那些可能抛）。
    /// </summary>
    private static int NonThrowingRun(IReadOnlyList<StructuredStatement> statements, int start)
    {
        var count = 0;
        while (start + count < statements.Count && IsNonThrowing(statements[start + count]))
        {
            count++;
        }

        return count;
    }

    /// <summary>
    /// 不会抛的一句：上面那种赋值；或条件只比较常量 / 局部 / 形参、两臂也都是这样的 if
    /// （<c>if (value == -2) _isSupportedCache = false;</c> 落在 using 体末、最后一次调用之后）。
    /// </summary>
    private static bool IsNonThrowing(StructuredStatement statement) =>
        statement switch
        {
            StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: var target, Value: var value } } =>
                IsNonThrowingTarget(target) && IsNonThrowingValue(value),
            StructuredStatement.If conditional =>
                IsNonThrowingCondition(conditional.Condition)
                && conditional.Then.Statements.All(IsNonThrowingArm)
                && (conditional.Else is null || conditional.Else.Statements.All(IsNonThrowingArm)),
            _ => false
        };

    private static bool IsNonThrowingArm(StructuredStatement statement) =>
        IsNonThrowing(statement) || StructuredContinuation.IsInvisible(statement);

    private static bool IsNonThrowingCondition(SemanticExpression condition) =>
        condition switch
        {
            SemanticExpression.Binary { Operator: "==" or "!=" or "<" or "<=" or ">" or ">=" or "&&" or "||" } binary =>
                IsNonThrowingCondition(binary.Left) && IsNonThrowingCondition(binary.Right),
            SemanticExpression.Unary { Operator: "!" } unary => IsNonThrowingCondition(unary.Operand),
            _ => IsNonThrowingValue(condition)
        };

    /// <summary>
    /// 常量 / 局部 / 形参、静态字段（类初始化早已做完）、任意接收者的实例字段与数组元素，以及其上的算术和数值转换：
    /// 夹在 try 区间与正常路那份 F 之间时不会在这里抛。LSDA 只登记调用点；il2cpp 的空引用 / 越界检查失败时抛出的
    /// 是调用（<c>NullCheck</c> / <c>IL2CPP_ARRAY_BOUNDS_CHECK</c>），那次调用落在 try 的区间里，源码里这次访问本就在
    /// try 体里（AdnTokenAdsInfo 构造函数 <c>lock</c> 体末的 <c>adnAdsCount.RvCount = num;</c>）。
    /// 调用、分配、运行时内建、引用转换都可能抛，不算。
    /// </summary>
    private static bool IsNonThrowingValue(SemanticExpression value) =>
        SemanticExpressionWalk.All(value).All(node => node switch
        {
            SemanticExpression.Constant => true,
            SemanticExpression.Local { Type: not TypeConstraint.ManagedByRef } => true,
            SemanticExpression.Parameter { Type: not TypeConstraint.ManagedByRef } => true,
            SemanticExpression.Field or SemanticExpression.ArrayElement => true,
            SemanticExpression.Binary binary =>
                binary.Operator is not ("/" or "%" or "/u" or "%u" or "div" or "rem" or "udiv" or "urem" or "sdiv" or "srem" or "div.un" or "rem.un")
                || IsPureFloatDiv(binary),
            // ECMA-335 §III.4.6：isinst（C# `as`）永不抛出异常，不匹配时只返回 null；
            // 但 ++/-- 会写状态，解引用与从引用/Unknown 拆箱/转型可能抛 InvalidCastException/NRE。
            SemanticExpression.Unary unary =>
                unary.Operator is not ("*" or "deref" or "cast" or "unbox" or "unbox_any" or "checked_cast" or "box"
                    or "++" or "--" or "post++" or "post--" or "pre_inc" or "post_inc" or "pre_dec" or "post_dec")
                || (unary.Operator == "cast"
                    && unary.Type is TypeConstraint.Integer or TypeConstraint.Float or TypeConstraint.Enum
                    && unary.Operand.Type is TypeConstraint.Integer or TypeConstraint.Float or TypeConstraint.Enum),
            _ => false
        });

    /// <summary>
    /// <c>try { …; x = E; } finally { F } return x;</c> 而 x 别处不用：就是源码 try 里的 <c>return E;</c>
    /// （C# 的 return 先求值、再跑 finally、再返回，次序一样）。返回改写后的 try 体，不成返回 null。
    /// </summary>
    private StructuredStatement.Block? TryFoldReturn(
        StructuredStatement.Block body,
        IReadOnlyList<StructuredStatement> statements,
        int next)
    {
        var last = StructuredContinuation.PreviousVisible(body.Statements, body.Statements.Length);
        if (next >= statements.Count
            || statements[next] is not StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Return { Value: SemanticExpression.Local returned } returning
            }
            || last < 0
            || body.Statements[last] is not StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Assign { Target: SemanticExpression.Local assigned, Value: var value } assign
            }
            || assigned.Id != returned.Id
            || _uses is not { } uses
            || uses.GetValueOrDefault(returned.Id) != 2)
        {
            return null;
        }

        return StructuredStatementFactory.Block(
            body.Statements.SetItem(
                last,
                new StructuredStatement.Semantic(new SemanticStatement.Return(value, returning.Evidence.Union(assign.Evidence)), assign.Evidence)));
    }

    private static bool IsNonThrowingTarget(SemanticExpression target) =>
        target is SemanticExpression.Local or SemanticExpression.Field or SemanticExpression.ArrayElement
        && IsNonThrowingValue(target);

    /// <summary>
    /// try 后面紧跟的语句是不是 F 的一份副本：逐条按渲染文本比对（忽略 SSA 版本号），
    /// 返回吃掉的语句数，对不上返回 0。
    /// </summary>
    private int MatchTrailingCopy(
        IReadOnlyList<StructuredStatement> statements,
        int start,
        StructuredStatement.Block finallyBody,
        IReadOnlyList<List<StructuredStatement>>? variants = null)
    {
        var effectiveVariants = variants is { Count: > 0 }
            ? variants
            : [finallyBody.Statements.Where(item => !StructuredContinuation.IsInvisible(item)).ToList()];
        foreach (var expected in effectiveVariants)
        {
            if (expected.Count == 0)
            {
                continue;
            }

            var cursor = start;
            var matched = true;
            foreach (var item in expected)
            {
                while (cursor < statements.Count && StructuredContinuation.IsInvisible(statements[cursor]))
                {
                    cursor++;
                }

                if (cursor >= statements.Count || !SameShape(statements[cursor], item))
                {
                    matched = false;
                    break;
                }

                cursor++;
            }

            if (matched)
            {
                return cursor - start;
            }
        }

        return 0;
    }

    /// <summary>
    /// 按渲染文本比，忽略局部编号：异常路那份 F 常是同一个变量的另一个 SSA 版本。但寄存器名相同的两颗局部也可能是两个变量
    /// （嵌套 using 里先后放进 x0 的 activity 与 service）：同一位置上编号不同、且有证据是两颗不同的值时不算同一份——
    /// 否则内层 using 正常路上的 <c>service.Dispose()</c> 会被当成外层 F <c>activity.Dispose()</c> 的副本删掉。
    /// </summary>
    private bool SameShape(StructuredStatement left, StructuredStatement right)
    {
        var leftText = StructuredDump.Key(left);
        var rightText = StructuredDump.Key(right);
        // 局部按「名字#编号」渲染。同一颗局部（编号相同）在两处可以带着不同的名字——一处还挂着寄存器名 `x19#781`、另一处没有名字 `t#781`
        // （g4 JSONNode.DeepChildren：处理器里 `t#781.Dispose()`，正常路上 `x19#781.Dispose()`）：先连名字一起抹掉比骨架，再逐个比局部。
        if (LocalToken().Replace(leftText, "#") != LocalToken().Replace(rightText, "#"))
        {
            return false;
        }

        var leftLocals = LocalToken().Matches(leftText);
        var rightLocals = LocalToken().Matches(rightText);
        if (leftLocals.Count != rightLocals.Count)
        {
            return false;
        }

        for (var index = 0; index < leftLocals.Count; index++)
        {
            var (leftId, rightId) = (LocalId(leftLocals[index]), LocalId(rightLocals[index]));
            if (leftId != rightId
                && (leftLocals[index].Groups["name"].Value != rightLocals[index].Groups["name"].Value || DistinctValues(leftId, rightId)))
            {
                return false;
            }
        }

        return true;
    }

    private static int LocalId(Match match) => int.Parse(match.Groups["id"].ValueSpan, System.Globalization.CultureInfo.InvariantCulture);

    [GeneratedRegex(@"(?<name>[A-Za-z_][A-Za-z0-9_]*)#(?<id>\d+)")]
    private static partial Regex LocalToken();

    /// <summary>
    /// 两颗不同局部只有在能证明同源（拷贝链汇到同一根，或同为相同非分配纯表达式的单赋值，或均未在方法内赋值——测试/形参 SSA 副本）时才算同一值；
    /// 任一根存在多次赋值（<c>Count &gt;= 2</c>，如不同作用域/循环里的独立局部变量 <c>t#12</c> 与 <c>t#45</c>）或各持不同表达式/分配时，
    /// 绝不混为一谈而误删活的清理调用。
    /// </summary>
    private bool DistinctValues(int left, int right)
    {
        if (left == right || _definitions is null)
        {
            return false;
        }

        var leftRoot = CopyRoot(left);
        var rightRoot = CopyRoot(right);
        if (leftRoot == rightRoot)
        {
            return false;
        }

        var leftDefs = _definitions.GetValueOrDefault(leftRoot);
        var rightDefs = _definitions.GetValueOrDefault(rightRoot);
        if (leftDefs is not { Count: 1 } || rightDefs is not { Count: 1 })
        {
            return true;
        }

        var leftDef = leftDefs[0];
        var rightDef = rightDefs[0];
        if (leftDef.Kind == DefinitionKind.Opaque || rightDef.Kind == DefinitionKind.Opaque)
        {
            return true;
        }

        return Normalize(Render(leftDef.Expression!)) != Normalize(Render(rightDef.Expression!)) || IsAllocation(leftDef.Expression!);
    }

    private static bool IsAllocation(SemanticExpression value) =>
        value is SemanticExpression.NewObject { Type: TypeConstraint.ManagedReference }
            or SemanticExpression.NewArray
            or SemanticExpression.Call
            or SemanticExpression.StackAlloc
            or SemanticExpression.Lambda
            or SemanticExpression.Await
            or SemanticExpression.Unary { Operator: "box" }
            || (value is SemanticExpression.RuntimeIntrinsic intrinsic
                && (SemanticAliasing.IsCallIntrinsic(intrinsic) || !SemanticAliasing.IsPureIntrinsicForAliasing(intrinsic)));

    private static string Render(SemanticExpression value) =>
        StructuredDump.Key(new StructuredStatement.Semantic(new SemanticStatement.Expression(value, value.Evidence), value.Evidence));

    private int CopyRoot(int id)
    {
        var seen = new HashSet<int>();
        while (seen.Add(id)
            && SingleDefinition(id) is { Kind: DefinitionKind.Expression, Expression: SemanticExpression.Local copied })
        {
            id = copied.Id;
        }

        return id;
    }

    private Definition? SingleDefinition(int id) =>
        _definitions is not null && _definitions.TryGetValue(id, out var values) && values.Count == 1 ? values[0] : null;

    private static Dictionary<int, List<Definition>> CollectDefinitions(StructuredStatement.Block body)
    {
        var result = new Dictionary<int, List<Definition>>();

        void Add(int id, Definition def)
        {
            if (!result.TryGetValue(id, out var list))
            {
                result[id] = list = [];
            }

            list.Add(def);
        }

        void AddOpaque(int id) => Add(id, new Definition(DefinitionKind.Opaque, null));
        void AddExpr(int id, SemanticExpression expr) => Add(id, new Definition(DefinitionKind.Expression, expr));

        void RecordOpaqueRoot(SemanticExpression? expr)
        {
            var cur = expr;
            while (cur is SemanticExpression.Unary { Operator: "*" or "deref", Operand: var inner })
            {
                cur = inner;
            }

            var unwrapped = SemanticAliasing.UnwrapAddressRoot(cur);
            if (unwrapped is SemanticExpression.Local local)
            {
                AddOpaque(local.Id);
            }
            else if (cur is SemanticExpression.Local direct)
            {
                AddOpaque(direct.Id);
            }
        }

        void ScanExpressions(SemanticExpression? expr, bool insideLambda)
        {
            if (expr is null)
            {
                return;
            }

            var stack = new Stack<SemanticExpression>();
            var children = new List<SemanticExpression>(4);
            stack.Push(expr);
            while (stack.Count > 0)
            {
                var node = stack.Pop();
                if (node is SemanticExpression.Lambda lambda)
                {
                    foreach (var stmt in lambda.BodyStatements)
                    {
                        ScanSemantic(stmt, inLambda: true);
                    }

                    if (lambda.StructuredBody is { } structured)
                    {
                        ScanStatement(structured, inLambda: true);
                    }

                    continue;
                }

                switch (node)
                {
                    case SemanticExpression.Call call:
                        if (call.StructureReturn is { } callSret)
                        {
                            RecordOpaqueRoot(callSret);
                        }

                        if (call.Receiver is { } receiver
                            && call.InlinedAccessor != InlinedAccessorKind.Getter
                            && receiver.Type is TypeConstraint.ManagedValue or TypeConstraint.ManagedByRef)
                        {
                            RecordOpaqueRoot(receiver);
                        }

                        for (var i = 0; i < call.Arguments.Length; i++)
                        {
                            if (IsExplicitByRefCallArg(call.Arguments[i], i, call.ParameterTypes))
                            {
                                RecordOpaqueRoot(call.Arguments[i]);
                            }
                        }

                        break;

                    case SemanticExpression.NewObject created:
                        for (var i = 0; i < created.Arguments.Length; i++)
                        {
                            if (IsExplicitByRefCallArg(created.Arguments[i], i, created.ParameterTypes))
                            {
                                RecordOpaqueRoot(created.Arguments[i]);
                            }
                        }

                        break;

                    case SemanticExpression.AddressOf address:
                        RecordOpaqueRoot(address.Target);
                        break;

                    case SemanticExpression.Unary unary
                        when SemanticAliasing.IsAddressTakenUnary(unary) || SemanticAliasing.IsMutatingUnary(unary):
                        RecordOpaqueRoot(unary.Operand);
                        break;

                    case SemanticExpression.RuntimeIntrinsic intrinsic:
                        if (intrinsic.StructureReturn is { } intrinsicSret)
                        {
                            RecordOpaqueRoot(intrinsicSret);
                        }

                        var writesArgs = SemanticAliasing.IsCallIntrinsic(intrinsic)
                            || intrinsic.Name == "address_of"
                            || intrinsic.Name.StartsWith("store.", StringComparison.Ordinal)
                            || intrinsic.Name.StartsWith("atomic.", StringComparison.Ordinal)
                            || !SemanticAliasing.IsPureIntrinsicForAliasing(intrinsic);
                        foreach (var arg in intrinsic.Arguments)
                        {
                            if (writesArgs || arg.Type is TypeConstraint.ManagedByRef)
                            {
                                RecordOpaqueRoot(arg);
                            }
                        }

                        break;
                }

                children.Clear();
                children.AddRange(SemanticExpressionWalk.Children(node));
                for (var i = children.Count - 1; i >= 0; i--)
                {
                    stack.Push(children[i]);
                }
            }
        }

        void ScanSemantic(SemanticStatement sem, bool inLambda)
        {
            switch (sem)
            {
                case SemanticStatement.Assign assign:
                    if (assign.Target is SemanticExpression.Local local)
                    {
                        var isByRefIndirect = local.Type is TypeConstraint.ManagedByRef
                            && assign.Value is not (SemanticExpression.Local { Type: TypeConstraint.ManagedByRef }
                                or SemanticExpression.Parameter { Type: TypeConstraint.ManagedByRef });
                        if (inLambda || isByRefIndirect)
                        {
                            AddOpaque(local.Id);
                        }
                        else
                        {
                            AddExpr(local.Id, assign.Value);
                        }
                    }
                    else
                    {
                        RecordOpaqueRoot(assign.Target);
                    }

                    break;

                case SemanticStatement.StoreIntrinsic store:
                    foreach (var arg in store.Arguments)
                    {
                        RecordOpaqueRoot(arg);
                    }

                    break;
            }

            foreach (var root in SemanticExpressionWalk.Roots(sem))
            {
                ScanExpressions(root, inLambda);
            }
        }

        void ScanStatement(StructuredStatement statement, bool inLambda)
        {
            switch (statement)
            {
                case StructuredStatement.Semantic sem:
                    ScanSemantic(sem.Statement, inLambda);
                    break;
                case StructuredStatement.Block block:
                    foreach (var innerStmt in block.Statements)
                    {
                        ScanStatement(innerStmt, inLambda);
                    }

                    return;
                case StructuredStatement.If branch:
                    ScanExpressions(branch.Condition, inLambda);
                    break;
                case StructuredStatement.While loop:
                    ScanExpressions(loop.Condition, inLambda);
                    break;
                case StructuredStatement.DoWhile loop:
                    ScanExpressions(loop.Condition, inLambda);
                    break;
                case StructuredStatement.For loop:
                    ScanSemantic(loop.Initializer, inLambda);
                    if (!loop.ExtraInitializers.IsDefaultOrEmpty)
                    {
                        foreach (var extra in loop.ExtraInitializers)
                        {
                            ScanSemantic(extra, inLambda);
                        }
                    }

                    ScanExpressions(loop.Condition, inLambda);
                    ScanSemantic(loop.Iterator, inLambda);
                    if (!loop.ExtraIterators.IsDefaultOrEmpty)
                    {
                        foreach (var extra in loop.ExtraIterators)
                        {
                            ScanSemantic(extra, inLambda);
                        }
                    }

                    break;
                case StructuredStatement.ForEach loop:
                    if (loop.Item is { } item)
                    {
                        AddOpaque(item.Id);
                    }

                    ScanExpressions(loop.Collection, inLambda);
                    break;
                case StructuredStatement.Using scope:
                    if (inLambda)
                    {
                        AddOpaque(scope.Resource.Id);
                    }
                    else
                    {
                        AddExpr(scope.Resource.Id, scope.Initializer);
                    }

                    ScanExpressions(scope.Initializer, inLambda);
                    break;
                case StructuredStatement.GotoCase gotoCase:
                    ScanExpressions(gotoCase.CaseValue, inLambda);
                    break;
                case StructuredStatement.Switch selection:
                    ScanExpressions(selection.Selector, inLambda);
                    foreach (var arm in selection.Cases)
                    {
                        foreach (var match in arm.Matches)
                        {
                            ScanExpressions(match, inLambda);
                        }
                    }

                    break;
                case StructuredStatement.Try guarded:
                    if (!guarded.Catches.IsDefaultOrEmpty)
                    {
                        foreach (var clause in guarded.Catches)
                        {
                            if (clause.Exception is { } ex)
                            {
                                AddOpaque(ex.Id);
                            }

                            ScanExpressions(clause.Filter, inLambda);
                        }
                    }
                    else if (!guarded.IsFinally && !guarded.IsFault && guarded.Exception is { } ex)
                    {
                        AddOpaque(ex.Id);
                    }

                    break;
            }

            foreach (var child in StructuredBlocks.Children(statement))
            {
                ScanStatement(child, inLambda);
            }
        }

        ScanStatement(body, inLambda: false);
        return result;
    }

    private static bool IsExplicitByRefCallArg(
        SemanticExpression arg,
        int index,
        ImmutableArray<TypeConstraint> parameterTypes) =>
        arg.Type is TypeConstraint.ManagedByRef
        || (!parameterTypes.IsDefault
            && index < parameterTypes.Length
            && parameterTypes[index] is TypeConstraint.ManagedByRef);

    private bool TryFoldFlagDispatchedFinally(
        StructuredStatement.Try guarded,
        List<StructuredStatement> statements,
        int index,
        List<StructuredStatement> output,
        out int consumed)
    {
        consumed = 0;
        if (guarded.IsFinally
            || guarded.IsFault
            || !guarded.Catches.IsDefaultOrEmpty
            || guarded.Finally is not null
            || guarded.Exception is not { } caughtEx
            || !IsCatchAllType(guarded.CatchType))
        {
            return false;
        }

        var handlerVisible = guarded.Handler.Statements
            .Where(s => !StructuredContinuation.IsInvisible(s))
            .ToList();
        if (handlerVisible is not
            [
                StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local flagLocal,
                        Value: SemanticExpression.Local srcLocal
                    }
                }
            ]
            || srcLocal.Id != caughtEx.Id
            || flagLocal.Id == caughtEx.Id)
        {
            return false;
        }

        var labelIdx = StructuredContinuation.NextVisible(statements, index);
        if (labelIdx >= statements.Count || statements[labelIdx] is not StructuredStatement.Label { Name: var epilogueLabel })
        {
            return false;
        }

        var epiIdx = StructuredContinuation.NextVisible(statements, labelIdx);
        if (epiIdx >= statements.Count)
        {
            return false;
        }

        StructuredStatement.Try? outerCatch = null;
        IReadOnlyList<StructuredStatement> epilogueStmts;
        int endConsumedIndex;
        if (statements[epiIdx] is StructuredStatement.Try candidateOuter
            && !candidateOuter.IsFinally
            && !candidateOuter.IsFault
            && candidateOuter.Catches.IsDefaultOrEmpty
            && candidateOuter.Finally is null
            && !Mentions(candidateOuter.Handler, flagLocal.Id))
        {
            outerCatch = candidateOuter;
            epilogueStmts = candidateOuter.Body.Statements;
            endConsumedIndex = epiIdx;
        }
        else
        {
            var collected = new List<StructuredStatement>();
            var cur = epiIdx;
            while (cur < statements.Count && statements[cur] is not StructuredStatement.Label)
            {
                collected.Add(statements[cur]);
                cur++;
            }

            epilogueStmts = collected;
            endConsumedIndex = epiIdx + collected.Count - 1;
        }

        if (!TryParseFlagEpilogue(epilogueStmts, flagLocal.Id, caughtEx.Id, out var finallyStmts, out var normalTail))
        {
            return false;
        }

        var innerLabels = CollectLabels(guarded.Body);
        if (StructuredContinuation.CanCompleteNormally(guarded.Body)
            || HasNonEpilogueEscapingExit(guarded.Body, epilogueLabel, innerLabels, loops: 0, switches: 0))
        {
            return false;
        }

        var strippedBody = StripFlagEpilogueExits(guarded.Body, flagLocal.Id, epilogueLabel, out var exitCount);
        if (strippedBody is null || exitCount == 0)
        {
            return false;
        }

        if (_gotos is null || _gotos.GetValueOrDefault(epilogueLabel) != exitCount)
        {
            return false;
        }

        // flag 只能用于此次 epilogue 分派（及作用域提升留下的前置 `flag = Default()/0` 死初始化，含外层或所在嵌套块内）。
        var epilogueBlock = StructuredStatementFactory.Block(epilogueStmts);
        var flagMentionsInGuarded = StructuredExpressionWalk.CountLocals(guarded).GetValueOrDefault(flagLocal.Id);
        var flagMentionsInEpilogue = StructuredExpressionWalk.CountLocals(epilogueBlock).GetValueOrDefault(flagLocal.Id);
        var initCount = _rootBody is not null
            ? CountFlagInitAssignments(_rootBody, flagLocal.Id)
                - CountFlagInitAssignments(guarded, flagLocal.Id)
                - CountFlagInitAssignments(epilogueBlock, flagLocal.Id)
            : CountFlagInitAssignments(StructuredStatementFactory.Block(output), flagLocal.Id);
        if (initCount < 0
            || _uses is null
            || _uses.GetValueOrDefault(flagLocal.Id) != flagMentionsInGuarded + flagMentionsInEpilogue + initCount)
        {
            return false;
        }

        var tryFinally = new StructuredStatement.Try(
            strippedBody,
            StructuredStatementFactory.Block(finallyStmts),
            guarded.Evidence,
            null,
            null,
            IsFinally: true);
        if (outerCatch is not null)
        {
            output.Add(outerCatch with
            {
                Body = StructuredStatementFactory.Block([tryFinally, .. normalTail])
            });
        }
        else
        {
            output.Add(tryFinally);
            output.AddRange(normalTail);
        }

        consumed = endConsumedIndex - index;
        return true;
    }

    private static int CountFlagInitAssignments(StructuredStatement root, int flagId)
    {
        var count = 0;
        foreach (var stmt in Semantics(root))
        {
            if (stmt is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local target,
                    Value: var value
                }
                && target.Id == flagId
                && (value is SemanticExpression.RuntimeIntrinsic { Name: "Default" or "Uninitialized" } || IsNull(value)))
            {
                count++;
            }
        }

        return count;
    }

    private static bool TryParseFlagEpilogue(
        IReadOnlyList<StructuredStatement> statements,
        int flagId,
        int caughtExId,
        out List<StructuredStatement> finallyStmts,
        out List<StructuredStatement> normalTail)
    {
        finallyStmts = [];
        normalTail = [];
        var visible = statements.Where(s => !StructuredContinuation.IsInvisible(s)).ToList();
        var dispatchIdx = -1;
        for (var i = 0; i < visible.Count; i++)
        {
            if (visible[i] is StructuredStatement.If conditional
                && (IsFlagEqualsZero(conditional.Condition, flagId) || IsFlagNotEqualsZero(conditional.Condition, flagId)))
            {
                dispatchIdx = i;
                break;
            }

            if (Mentions(visible[i], flagId) || Mentions(visible[i], caughtExId) || CollectLabels(visible[i]).Count > 0)
            {
                return false;
            }

            finallyStmts.Add(visible[i]);
        }

        if (dispatchIdx < 0 || finallyStmts.Count == 0)
        {
            return false;
        }

        var dispatch = (StructuredStatement.If)visible[dispatchIdx];
        var afterDispatch = visible.Skip(dispatchIdx + 1).ToList();
        if (IsFlagEqualsZero(dispatch.Condition, flagId))
        {
            if (dispatch.Else is not null)
            {
                if (!IsSingleThrowOf(dispatch.Else.Statements, flagId) || afterDispatch.Count != 0)
                {
                    return false;
                }
            }
            else if (!IsSingleThrowOf(afterDispatch, flagId))
            {
                return false;
            }

            if (StructuredContinuation.CanCompleteNormally(dispatch.Then))
            {
                return false;
            }

            normalTail.AddRange(dispatch.Then.Statements);
        }
        else
        {
            if (dispatch.Else is not null)
            {
                return false;
            }

            if (!IsSingleThrowOf(dispatch.Then.Statements, flagId) || afterDispatch.Count == 0)
            {
                return false;
            }

            var tailBlock = StructuredStatementFactory.Block(afterDispatch);
            if (StructuredContinuation.CanCompleteNormally(tailBlock))
            {
                return false;
            }

            normalTail.AddRange(afterDispatch);
        }

        return normalTail.Count > 0
            && normalTail.All(s => !Mentions(s, flagId) && !Mentions(s, caughtExId));
    }

    private static bool IsFlagEqualsZero(SemanticExpression condition, int flagId) =>
        condition switch
        {
            SemanticExpression.Binary { Operator: "==", Left: var l, Right: var r } =>
                (IsLocal(l, flagId) && IsNull(r)) || (IsNull(l) && IsLocal(r, flagId)),
            SemanticExpression.Unary { Operator: "!", Operand: var inner } => IsLocal(inner, flagId),
            _ => false
        };

    private static bool IsFlagNotEqualsZero(SemanticExpression condition, int flagId) =>
        condition switch
        {
            SemanticExpression.Binary { Operator: "!=", Left: var l, Right: var r } =>
                (IsLocal(l, flagId) && IsNull(r)) || (IsNull(l) && IsLocal(r, flagId)),
            _ => IsLocal(condition, flagId)
        };

    private static bool IsSingleThrowOf(IReadOnlyList<StructuredStatement> statements, int flagId) =>
        statements.Where(s => !StructuredContinuation.IsInvisible(s)).ToArray() is
            [StructuredStatement.Semantic { Statement: SemanticStatement.Throw { Value: SemanticExpression.Local thrown } }]
        && thrown.Id == flagId;

    private static bool HasNonEpilogueEscapingExit(
        StructuredStatement statement,
        string epilogueLabel,
        HashSet<string> innerLabels,
        int loops,
        int switches)
    {
        switch (statement)
        {
            case StructuredStatement.Semantic { Statement: SemanticStatement.Return }:
                return true;
            case StructuredStatement.Break:
                return loops == 0 && switches == 0;
            case StructuredStatement.Continue:
                return loops == 0;
            case StructuredStatement.GotoCase:
                return switches == 0;
            case StructuredStatement.Goto jump:
                return jump.TargetLabel != epilogueLabel && !innerLabels.Contains(jump.TargetLabel);
            case StructuredStatement.Block block:
                return block.Statements.Any(s => HasNonEpilogueEscapingExit(s, epilogueLabel, innerLabels, loops, switches));
            case StructuredStatement.While or StructuredStatement.DoWhile or StructuredStatement.For or StructuredStatement.ForEach:
                return StructuredBlocks.Children(statement).Any(child => HasNonEpilogueEscapingExit(child, epilogueLabel, innerLabels, loops + 1, switches));
            case StructuredStatement.Switch:
                return StructuredBlocks.Children(statement).Any(child => HasNonEpilogueEscapingExit(child, epilogueLabel, innerLabels, loops, switches + 1));
            default:
                return StructuredBlocks.Children(statement).Any(child => HasNonEpilogueEscapingExit(child, epilogueLabel, innerLabels, loops, switches));
        }
    }

    private static StructuredStatement.Block? StripFlagEpilogueExits(
        StructuredStatement.Block block,
        int flagId,
        string epilogueLabel,
        out int exitCount)
    {
        var count = 0;

        StructuredStatement.Block? VisitBlock(StructuredStatement.Block b)
        {
            var items = new List<StructuredStatement>(b.Statements.Length);
            foreach (var stmt in b.Statements)
            {
                if (stmt is StructuredStatement.Goto jump && jump.TargetLabel == epilogueLabel)
                {
                    var removedReset = false;
                    for (var back = items.Count - 1; back >= 0; back--)
                    {
                        if (StructuredContinuation.IsInvisible(items[back]))
                        {
                            continue;
                        }

                        if (items[back] is StructuredStatement.Semantic
                            {
                                Statement: SemanticStatement.Assign
                                {
                                    Target: SemanticExpression.Local target,
                                    Value: var val
                                }
                            }
                            && target.Id == flagId
                            && IsNull(val))
                        {
                            items.RemoveAt(back);
                            removedReset = true;
                            break;
                        }

                        if (StructuredTryScope.MayThrow(items[back]) || Mentions(items[back], flagId))
                        {
                            break;
                        }
                    }

                    if (!removedReset)
                    {
                        return null;
                    }

                    count++;
                    continue;
                }

                var mapped = VisitStmt(stmt);
                if (mapped is null)
                {
                    return null;
                }

                items.Add(mapped);
            }

            return StructuredStatementFactory.Block(items);
        }

        StructuredStatement? VisitStmt(StructuredStatement stmt)
        {
            var failed = false;
            var mapped = StructuredRewrite.MapBlocks(stmt, child =>
            {
                var res = VisitBlock(child);
                if (res is null)
                {
                    failed = true;
                    return child;
                }

                return res;
            });
            return failed ? null : mapped;
        }

        var result = VisitBlock(block);
        exitCount = count;
        return result;
    }

    private static string Normalize(string rendered) => VersionSuffix().Replace(rendered, "#");

    [GeneratedRegex(@"#\d+")]
    private static partial Regex VersionSuffix();

    private static bool Mentions(StructuredStatement statement, int localId) =>
        StructuredLiveness.Mentions(statement, localId);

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
                foreach (var child in Semantics(conditional.Then))
                {
                    yield return child;
                }

                if (conditional.Else is { } otherwise)
                {
                    foreach (var child in Semantics(otherwise))
                    {
                        yield return child;
                    }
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
                if (!loop.ExtraInitializers.IsDefaultOrEmpty)
                {
                    foreach (var extra in loop.ExtraInitializers)
                    {
                        yield return extra;
                    }
                }

                yield return new SemanticStatement.Expression(loop.Condition, loop.Evidence);
                yield return loop.Iterator;
                if (!loop.ExtraIterators.IsDefaultOrEmpty)
                {
                    foreach (var extra in loop.ExtraIterators)
                    {
                        yield return extra;
                    }
                }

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
            case StructuredStatement.GotoCase gotoCase:
                if (gotoCase.CaseValue is { } caseValue)
                {
                    yield return new SemanticStatement.Expression(caseValue, gotoCase.Evidence);
                }

                break;
            case StructuredStatement.Switch selection:
                yield return new SemanticStatement.Expression(selection.Selector, selection.Evidence);
                foreach (var item in selection.Cases)
                {
                    foreach (var match in item.Matches)
                    {
                        yield return new SemanticStatement.Expression(match, item.Evidence);
                    }

                    foreach (var child in Semantics(item.Body))
                    {
                        yield return child;
                    }
                }

                foreach (var child in Semantics(selection.Default))
                {
                    yield return child;
                }

                break;
            case StructuredStatement.Try guarded:
                foreach (var child in Semantics(guarded.Body).Concat(Semantics(guarded.Handler)))
                {
                    yield return child;
                }

                if (!guarded.Catches.IsDefaultOrEmpty)
                {
                    foreach (var clause in guarded.Catches)
                    {
                        if (clause.Filter is { } filter)
                        {
                            yield return new SemanticStatement.Expression(filter, clause.Evidence);
                        }

                        foreach (var child in Semantics(clause.Body))
                        {
                            yield return child;
                        }
                    }
                }

                if (guarded.Finally is { } fin)
                {
                    foreach (var child in Semantics(fin))
                    {
                        yield return child;
                    }
                }

                break;
        }
    }
}
