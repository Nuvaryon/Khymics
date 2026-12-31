using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 循环头上的出口写回循环条件。查找循环 <c>for (int i = 0; i &lt; arr.Length; i++) { …; if (bad) return false; } return true;</c>
/// 经尾巴复制之后成了 <c>int i = 0; while (true) { if (i &gt;= arr.Length) { return true; } …; if (bad) break; i++; } return false;</c>
/// （StaticShadowMapCache.IsValid）：正常走完的出口被复制进了循环头，break 落到循环后面那段收尾。
///
/// <c>while (true) { if (c) { A } S } T</c>：A 不会落出（以 return / throw 收尾，或以本循环的 break 收尾——那条路去的就是 T；
/// VoodooSauceCore.InstantiateChildClass 的 <c>if (!e.MoveNext()) { if (e == null) break; e.Dispose(); break; }</c> 是 foreach 正常走完时
/// 那份 finally 被放进了循环头）、不含本循环的 continue；S 与 A 里本循环的 break
/// （不算内层循环、switch 里的）一共只有一处，或者 T 很短；T 是块里循环之后的全部语句、以 return / throw 收尾、没有标签。
/// 写成 <c>while (!c) { S（break 换成 T） } A（break 换成 T）</c>：每圈先测 c 两边一样（S 里的 continue 也回到测 c），c 成立时执行 A，
/// break 时执行 T（A 里的 break 本来就是离开循环去 T，TaskCenterManager.AnyTasksReady 的 <c>if (type_id &gt; 1) { num2 = 0; break; }</c>）。
/// 两边都没有 break 时循环只从 A 离开，不需要 T。
/// 循环里有标签 / goto 不动。之后的 for 识别会把 <c>i = 0; while (i &lt; n) { …; i++; }</c> 收成 for。
/// </summary>
public sealed class StructuredExitHeadLoopPass : IStructuredResugaringPass
{
    /// <summary>
    /// 收尾要「抄」时（break 不止一处，或收尾不全是同块后面的语句），收尾最多这么多句——连嵌套在里面的语句一起数：
    /// 抄两句 return 是把出口写清楚，抄一整段带循环的 if-else（LocalizationManager.HasLanguage 循环后面的退路）就是把方法写了两遍。
    /// </summary>
    private const int CopiedTail = 2;

    public StructuredStatement.Block Rewrite(StructuredStatement.Block body, StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        var aliasedLocals = new HashSet<int>();
        var aliasedParams = new HashSet<int>();
        SemanticAliasing.CollectAliased(body, AliasPinOptions.ForStructuringAliasPinning, aliasedLocals, aliasedParams);
        // 方法体落出就是 return。
        var run = new StructuredExitHeadLoopPass
        {
            _occurrences = StructuredExpressionWalk.CountLocals(body),
            _aliasedLocals = aliasedLocals,
            _aliasedParams = aliasedParams
        };
        return run.FoundFlags(
            run.Block(body, [new StructuredStatement.Semantic(new SemanticStatement.Return(null, body.Evidence), body.Evidence)]),
            new StructuredLocalNumbering(body));
    }

    /// <summary>正在改写的方法里每个局部出现的次数（<see cref="SinkPastHeadGuard"/> 用来判「循环外没人提到它」）。</summary>
    private IReadOnlyDictionary<int, int>? _occurrences;
    private IReadOnlySet<int>? _aliasedLocals;
    private IReadOnlySet<int>? _aliasedParams;

    /// <summary>
    /// 搜索循环的尾巴太长、抄不了（<see cref="SearchLoopWithExitHead"/> 放弃的那些）：源码就是一个旗标。
    /// <c>while (true) { if (c) { 找到的臂（含 continue） } else { 没找到的臂 } 尾 }</c> 写成
    /// <c>found = false; while (c) { 找到的臂; found = true; break; } if (!found) { 没找到的臂 } 尾</c>。两臂里不能有本循环的 break（那些路不走尾）。
    /// </summary>
    private StructuredStatement.Block FoundFlags(StructuredStatement.Block block, StructuredLocalNumbering numbering)
    {
        var statements = new List<StructuredStatement>(block.Statements.Length);
        foreach (var original in block.Statements)
        {
            var statement = FoundFlagsIn(original, numbering);
            if (statement is StructuredStatement.While
                {
                    Condition: SemanticExpression.Constant { Value: true },
                    Body.Statements: [StructuredStatement.If { Else: { } otherwise } fork, .. var tail]
                } loop
                && tail.Length > 0
                && tail[^1] is StructuredStatement.Break or StructuredStatement.Semantic { Statement: SemanticStatement.Return or SemanticStatement.Throw }
                && ContinuesOfLoop(fork.Then) > 0 != ContinuesOfLoop(otherwise) > 0
                && Jumps(fork, insideLoop: false, breaksOnly: true) == 0
                && !tail.Any(item => ContinuesOfLoop(item) > 0)
                && tail.SkipLast(1).Sum(item => Jumps(item, insideLoop: false, breaksOnly: true)) == 0
                && !StructuredLabels.ContainsJumpOrLabel(loop.Body)
                && numbering.Allocate(StructuredExpressionWalk.All(loop.Body).OfType<SemanticExpression.Local>().FirstOrDefault()?.Id ?? 0) is { } id)
            {
                var (exit, stay, test) = ContinuesOfLoop(fork.Then) > 0
                    ? (otherwise, fork.Then, fork.Condition)
                    : (fork.Then, otherwise, StructuredStatementFactory.Negate(fork.Condition));
                var evidence = loop.Evidence;
                var flag = new SemanticExpression.Local(id, "found", new TypeConstraint.Integer(1, Signedness.Unsigned, evidence), evidence);
                StructuredStatement Set(bool value) =>
                    new StructuredStatement.Semantic(new SemanticStatement.Assign(flag, new SemanticExpression.Constant(value, flag.Type, evidence), evidence), evidence);
                statements.Add(Set(false));
                statements.Add(new StructuredStatement.While(
                    test,
                    new StructuredStatement.Block(
                        [.. stay.Statements, .. ReachesEnd(stay) ? new[] { Set(true), new StructuredStatement.Break(evidence) } : []],
                        stay.Evidence),
                    evidence));
                statements.Add(new StructuredStatement.If(StructuredStatementFactory.Negate(flag), exit, null, evidence));
                statements.AddRange(tail[^1] is StructuredStatement.Break ? tail[..^1] : tail);
                continue;
            }

            statements.Add(statement);
        }

        return block with { Statements = [.. statements] };
    }

    private StructuredStatement FoundFlagsIn(StructuredStatement statement, StructuredLocalNumbering numbering) =>
        statement switch
        {
            StructuredStatement.Block block => FoundFlags(block, numbering),
            StructuredStatement.If conditional => conditional with
            {
                Then = FoundFlags(conditional.Then, numbering),
                Else = conditional.Else is { } otherwise ? FoundFlags(otherwise, numbering) : null
            },
            StructuredStatement.While loop => loop with { Body = FoundFlags(loop.Body, numbering) },
            StructuredStatement.DoWhile loop => loop with { Body = FoundFlags(loop.Body, numbering) },
            StructuredStatement.For loop => loop with { Body = FoundFlags(loop.Body, numbering) },
            StructuredStatement.ForEach loop => loop with { Body = FoundFlags(loop.Body, numbering) },
            StructuredStatement.Using scope => scope with { Body = FoundFlags(scope.Body, numbering) },
            StructuredStatement.Switch selection => selection with
            {
                Cases = [.. selection.Cases.Select(item => item with { Body = FoundFlags(item.Body, numbering) })],
                Default = FoundFlags(selection.Default, numbering)
            },
            StructuredStatement.Try guarded => guarded.MapBlocks(block => FoundFlags(block, numbering)),
            _ => statement
        };

    /// <summary>
    /// 搜索循环：<c>while (true) { if (c) { 接着找或找到 } else { 没找到 } 尾; break; }</c>——foreach 里找到就处理、找不到走另一臂（AddPackBuyTimes 的
    /// <c>foreach (x in list) if (x.id == id) { x.Num++; Save(); return; } list.Add(…); Save();</c>，clang 把两臂的尾巴并了）。
    /// 只有一臂有本循环的 continue，那一臂是留在循环里的；另一臂是头上的出口。写成 <c>if (出口条件) { 出口臂; 尾; break; } 留下的臂; 尾; break;</c>，
    /// 下面就是普通的头上出口。尾要抄一份，太长不动（落不到尾的臂不用抄）。
    /// </summary>
    private StructuredStatement.While? SearchLoopWithExitHead(StructuredStatement.While loop)
    {
        if (loop is not
            {
                Condition: SemanticExpression.Constant { Value: true },
                Body.Statements: [StructuredStatement.If { Else: { } otherwise } fork, .. var tail, StructuredStatement.Break last]
            })
        {
            return null;
        }

        var thenContinues = ContinuesOfLoop(fork.Then) > 0;
        var elseContinues = ContinuesOfLoop(otherwise) > 0;
        if (thenContinues == elseContinues
            || tail.Any(statement => ContinuesOfLoop(statement) > 0))
        {
            return null;
        }

        var (exit, stay, test) = thenContinues
            ? (otherwise, fork.Then, StructuredStatementFactory.Negate(fork.Condition))
            : (fork.Then, otherwise, fork.Condition);
        if (ReachesEnd(exit) && ReachesEnd(stay) && tail.Sum(Size) > CopiedTail)
        {
            return null;
        }

        var guard = new StructuredStatement.If(
            test,
            new StructuredStatement.Block(
                [.. exit.Statements, .. ReachesEnd(exit) ? [.. tail, last] : Array.Empty<StructuredStatement>()],
                exit.Evidence),
            null,
            fork.Evidence);
        return loop with
        {
            Body = loop.Body with
            {
                Statements = [guard, .. stay.Statements, .. ReachesEnd(stay) ? [.. tail, last] : Array.Empty<StructuredStatement>()]
            }
        };
    }

    /// <summary>块走得到末尾之后：末句（if / else 两臂都）是 return / throw / break / continue / goto 就走不到。</summary>
    private static bool ReachesEnd(StructuredStatement.Block block) =>
        block.Statements.Length == 0
        || block.Statements[^1] switch
        {
            StructuredStatement.Semantic { Statement: SemanticStatement.Return or SemanticStatement.Throw } => false,
            StructuredStatement.Break or StructuredStatement.Continue or StructuredStatement.Goto => false,
            StructuredStatement.Block inner => ReachesEnd(inner),
            StructuredStatement.If { Else: { } otherwise } fork => ReachesEnd(fork.Then) || ReachesEnd(otherwise),
            _ => true
        };

    /// <summary>
    /// 体末是本循环唯一的 break、前面有 continue 的 <c>while (true)</c>：break 之前那几句（不含本循环的 continue）只在离开循环时执行一次，
    /// 是两个出口共用的收尾被放进了循环（查找循环：<c>while (true) { if (i &lt; n) { if (!m) { i++; continue; } 找到; } 收尾; break; }</c>，
    /// colordots HeartsUI.InitializeFailPanel）。挪到循环后面：<c>while (true) { …; break; } 收尾</c>，break 只这一处，执行顺序不变。
    /// </summary>
    /// <para>
    /// 收尾里还可以有顶层的 <c>if (c) break;</c>（g3 MenuProgressRewards.RefreshMenu：<c>收尾1; if (i &lt; n) break; 收尾2; break;</c>）：同样只在离开时走，
    /// 挪出去之后写成 <c>收尾1; if (!c) { 收尾2 }</c>。本循环别的 break 只许是这些。
    /// </para>
    private (StructuredStatement.While Loop, IReadOnlyList<StructuredStatement> Moved)? TailBeforeOnlyBreak(StructuredStatement.While loop)
    {
        if (loop is not { Condition: SemanticExpression.Constant { Value: true }, Body.Statements: [.. var items, StructuredStatement.Break] }
            || ContinuesOfLoop(loop.Body) == 0
            || StructuredLabels.ContainsJumpOrLabel(loop.Body))
        {
            return null;
        }

        var start = items.Length;
        while (start > 0 && ContinuesOfLoop(items[start - 1]) == 0 && !HasGoto(items[start - 1]))
        {
            start--;
        }

        var tail = items[start..];
        var guarded = tail.Count(IsBreakGuard);
        // 收尾以 `if (c) break;` 结尾时两条路都离开，写出去就只剩求值 c：不改（c 里的调用不能丢）。
        if (start == items.Length
            || start == 0
            || IsBreakGuard(tail[^1])
            || Jumps(loop.Body, insideLoop: false, breaksOnly: true) != 1 + guarded
            || tail.Any(item => !IsBreakGuard(item) && Jumps(item, insideLoop: false, breaksOnly: true) > 0))
        {
            return null;
        }

        var kept = new StructuredStatement.Block([.. items[..start], new StructuredStatement.Break(loop.Evidence)], loop.Body.Evidence);
        return (loop with { Body = kept }, Guarded(tail));
    }

    /// <summary>给局部赋值、不含跳转的一句。</summary>
    private static bool IsLocalDefinition(StructuredStatement statement) =>
        statement is StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local } };

    private static bool IsBreakGuard(StructuredStatement statement) =>
        statement is StructuredStatement.If { Else: null, Then.Statements: [StructuredStatement.Break] };

    /// <summary>挪出循环的收尾里 <c>if (c) break; 其余</c> 写成 <c>if (!c) { 其余 }</c>。</summary>
    private IReadOnlyList<StructuredStatement> Guarded(ImmutableArray<StructuredStatement> tail)
    {
        var at = tail.IndexOf(tail.FirstOrDefault(IsBreakGuard)!);
        if (at < 0)
        {
            return tail;
        }

        var guard = (StructuredStatement.If)tail[at];
        var rest = Guarded(tail[(at + 1)..]);
        return [.. tail[..at], new StructuredStatement.If(StructuredStatementFactory.Negate(guard.Condition), new StructuredStatement.Block([.. rest], guard.Evidence), null, guard.Evidence)];
    }

    /// <summary>
    /// 体是 <c>if (c) { S; continue; } R; break;</c>（跳过这一项接着找，否则处理完离开）：对调成 <c>if (!c) { R; break; } S;</c>——
    /// 体落到底就是下一圈，与 continue 相同；步进 S 落到体尾，for 识别才认得出（查找循环 <c>for (…; i &lt; n; i++) if (m) { …; break; }</c>）。
    /// </summary>
    private StructuredStatement.Block SkipLast(StructuredStatement.Block body)
    {
        // 测试前可以有几句每圈都先算的局部定义（`index = i; item = arr[i];`）：留在前面，两种写法每圈都先算它们。
        var lead = 0;
        while (lead < body.Statements.Length && IsLocalDefinition(body.Statements[lead]))
        {
            lead++;
        }

        return Swapped(body.Statements[lead..]) is { } swapped
            ? body with { Statements = [.. body.Statements[..lead], .. swapped] }
            : body;
    }

    private ImmutableArray<StructuredStatement>? Swapped(ImmutableArray<StructuredStatement> statements)
    {
        if (statements.IsEmpty)
        {
            return null;
        }

        var body = new StructuredStatement.Block(statements, statements[0].Evidence);

        // if / else 两臂一臂接着找（以 continue 收尾）、一臂落到体末的 break：`if (m) { 找到 } else { i++; continue; } break;` 同上。
        if (body.Statements is [StructuredStatement.If { Else: { } otherwise } fork, StructuredStatement.Break exit]
            && Jumps(fork, insideLoop: false, breaksOnly: true) == 0)
        {
            var (skipArm, foundArm, foundTest) = otherwise.Statements is [.., StructuredStatement.Continue] && ReachesEnd(fork.Then)
                ? (otherwise, fork.Then, fork.Condition)
                : fork.Then.Statements is [.., StructuredStatement.Continue] && ReachesEnd(otherwise)
                    ? (fork.Then, otherwise, StructuredStatementFactory.Negate(fork.Condition))
                    : (null, null, null);
            if (skipArm is not null)
            {
                return
                [
                    new StructuredStatement.If(foundTest!, new StructuredStatement.Block([.. foundArm!.Statements, exit], foundArm.Evidence), null, fork.Evidence),
                    .. skipArm.Statements[..^1]
                ];
            }
        }

        if (body.Statements is not [StructuredStatement.If { Else: null, Then.Statements: [.. var skip, StructuredStatement.Continue] } test, .. var rest, StructuredStatement.Break last]
            || rest.Any(item => ContinuesOfLoop(item) > 0 || Jumps(item, insideLoop: false, breaksOnly: true) > 0))
        {
            return null;
        }

        return
        [
            new StructuredStatement.If(
                StructuredStatementFactory.Negate(test.Condition),
                new StructuredStatement.Block([.. rest, last], test.Then.Evidence),
                null,
                test.Evidence),
            .. skip
        ];
    }

    private static bool HasGoto(StructuredStatement statement) =>
        statement is StructuredStatement.Goto
        || statement is StructuredStatement.Block block && block.Statements.Any(HasGoto)
        || statement is StructuredStatement.If conditional && (HasGoto(conditional.Then) || conditional.Else is { } otherwise && HasGoto(otherwise));

    /// <summary>本循环的 continue 个数：内层循环的不算，switch 里的算。</summary>
    private static int ContinuesOfLoop(StructuredStatement statement) =>
        Jumps(statement, insideLoop: false) - Jumps(statement, insideLoop: false, breaksOnly: true);

    /// <summary>
    /// <paramref name="continuation"/>：块正常落出之后接着执行的语句（以 return / throw 收尾时才给，否则 null）。
    /// 循环体落出是下一圈，给 null。
    /// </summary>
    private StructuredStatement.Block Block(StructuredStatement.Block block, IReadOnlyList<StructuredStatement>? continuation)
    {
        var statements = block.Statements.ToList();
        for (var index = 0; index < statements.Count; index++)
        {
            var after = Continuation(statements.Skip(index + 1).ToList(), continuation);
            statements[index] = Statement(statements[index], after);
            if (statements[index] is StructuredStatement.While candidate && SearchLoopWithExitHead(candidate) is { } normalized)
            {
                statements[index] = normalized;
            }

            if (statements[index] is StructuredStatement.While headed && SinkPastHeadGuard(headed) is { } guarded)
            {
                statements[index] = guarded;
            }

            if (statements[index] is StructuredStatement.While ending && TailBeforeOnlyBreak(ending) is var (shortened, sunk))
            {
                statements[index] = shortened;
                statements.InsertRange(index + 1, sunk);
            }

            // `while (true) { if (c) { A } break; }`：c 不成立就离开，A 落出也离开，A 里的 continue 回到测 c——就是 `while (c) { A; break; }`。
            if (statements[index] is StructuredStatement.While
                {
                    Condition: SemanticExpression.Constant { Value: true },
                    Body.Statements: [StructuredStatement.If { Else: null } entry, StructuredStatement.Break]
                } once
                && Jumps(entry.Then, insideLoop: false, breaksOnly: true) == 0
                && ContinuesOfLoop(entry.Then) > 0
                && !StructuredLabels.ContainsJumpOrLabel(once.Body))
            {
                var inner = new StructuredStatement.Block(
                    [.. entry.Then.Statements, .. ReachesEnd(entry.Then) ? new StructuredStatement[] { new StructuredStatement.Break(once.Evidence) } : []],
                    once.Body.Evidence);
                statements[index] = new StructuredStatement.While(entry.Condition, SkipLast(inner), once.Evidence);
            }

            if (statements[index] is not StructuredStatement.While
                {
                    Condition: SemanticExpression.Constant { Value: true },
                    Body.Statements: [StructuredStatement.If { Else: null } guard, .. var rest]
                } loop
                || FallsThrough(guard.Then) && !EndsWithBreak(guard.Then)
                || Jumps(guard.Then, insideLoop: false) != Jumps(guard.Then, insideLoop: false, breaksOnly: true)
                || StructuredLabels.ContainsJumpOrLabel(loop.Body))
            {
                continue;
            }

            // 循环之后接着执行的收尾（同块后面的语句，落出时再接外层续体）。只有同块后面的语句自己收尾、break 只有一处时是「挪」，
            // 否则是「抄」（收尾不能太长）。改写后同块后面的语句在 A 之后不可达，一并去掉。
            var following = statements.Skip(index + 1).ToList();
            var tail = after?.ToList();
            if (rest.Length > 0 && rest[^1] is StructuredStatement.Continue)
            {
                rest = rest[..^1];
            }

            var breaks = Jumps(new StructuredStatement.Block([.. rest], loop.Evidence), insideLoop: false, breaksOnly: true)
                + Jumps(guard.Then, insideLoop: false, breaksOnly: true);
            var moved = breaks == 1 && following.Count > 0 && tail is not null && tail.Count == following.Count;
            if (breaks > 0
                && (tail is not { Count: > 0 }
                    || FallsThrough(new StructuredStatement.Block([.. tail], loop.Evidence))
                    || tail.Any(StructuredLabels.ContainsJumpOrLabel)
                    || HasBreakInCleanupScope(guard.Then)
                    || rest.Any(item => HasBreakInCleanupScope(item))
                    || !moved && tail.Sum(Size) > CopiedTail))
            {
                continue;
            }

            IReadOnlyList<StructuredStatement> exit = tail ?? [];
            var body = new StructuredStatement.Block([.. rest.Select(statement => ReplaceBreaks(statement, exit))], loop.Body.Evidence);
            var rewritten = new StructuredStatement.While(StructuredStatementFactory.Negate(guard.Condition), body, loop.Evidence);
            statements.RemoveRange(index + 1, statements.Count - index - 1);

            statements[index] = rewritten;
            statements.InsertRange(index + 1, guard.Then.Statements.Select(statement => ReplaceBreaks(statement, exit)));
            break;
        }

        return block with { Statements = [.. statements] };
    }

    /// <summary>
    /// <c>while (true) { t = e; if (c) { A } S }</c>：e 只读局部 / 形参 / 常量，c、A 都不读 t、也不写 e 读到的局部，t 在循环外没人读——
    /// 出口那条路上 t 是死的，这句下沉到判断之后（只在留在循环里的那一侧执行）语义不变，头上的出口才露出来
    /// （g2 StaticShadowMap.BakeRoutine：迭代器恢复留下的 <c>int num = index;</c> 挡在 <c>if (index &gt;= tileCenters.Count) { 收尾 }</c> 前面）。
    /// 下沉的只是不读内存的赋值：c 有副作用也不改它的值。
    /// </summary>
    private StructuredStatement.While? SinkPastHeadGuard(StructuredStatement.While loop)
    {
        if (loop is not { Condition: SemanticExpression.Constant { Value: true } }
            || StructuredLabels.ContainsJumpOrLabel(loop.Body))
        {
            return null;
        }

        var body = loop.Body.Statements;
        var count = 0;
        while (count < body.Length
            && body[count] is StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local { Type: not TypeConstraint.ManagedByRef },
                    Value: var value
                }
            }
            && SemanticExpressionWalk.All(value).All(node => node switch
            {
                SemanticExpression.Local { Type: not TypeConstraint.ManagedByRef } => true,
                SemanticExpression.Parameter { Type: not TypeConstraint.ManagedByRef } => true,
                SemanticExpression.Constant => true,
                SemanticExpression.Binary { Operator: "/" or "%" or "/u" or "%u" or "div" or "rem" or "udiv" or "urem" or "sdiv" or "srem" or "div.un" or "rem.un" } binary =>
                    (binary.Operator is "/" or "%" or "div" or "rem" && binary.Type is TypeConstraint.Float)
                    || (binary.Right is SemanticExpression.Constant divisor && IsSafeIntegerDivisor(divisor.Value)),
                SemanticExpression.Binary => true,
                SemanticExpression.Unary unary => !SemanticAliasing.IsMutatingUnary(unary)
                    && !SemanticAliasing.IsAddressTakenUnary(unary)
                    && unary.Operator is not ("unbox" or "unbox_any" or "checked_cast" or "box" or "cast" or "deref" or "*"),
                _ => false
            }))
        {
            count++;
        }

        if (count == 0 || count >= body.Length || body[count] is not StructuredStatement.If { Else: null } guard)
        {
            return null;
        }

        var prefix = body[..count];
        var assigned = prefix.Select(item => ((SemanticExpression.Local)((SemanticStatement.Assign)((StructuredStatement.Semantic)item).Statement).Target).Id).ToHashSet();
        var operands = prefix.SelectMany(item => SemanticExpressionWalk.All(((SemanticStatement.Assign)((StructuredStatement.Semantic)item).Statement).Value))
            .OfType<SemanticExpression.Local>()
            .Select(local => local.Id)
            .ToHashSet();
        var paramOperands = prefix.SelectMany(item => SemanticExpressionWalk.All(((SemanticStatement.Assign)((StructuredStatement.Semantic)item).Statement).Value))
            .OfType<SemanticExpression.Parameter>()
            .Select(parameter => parameter.Index)
            .ToHashSet();
        bool Reads(StructuredStatement statement) =>
            StructuredExpressionWalk.All(statement).Any(node => node is SemanticExpression.Local { Id: var id } && assigned.Contains(id));
        bool WritesOperand(StructuredStatement statement) =>
            operands.Any(id => StructuredLocalWrites.Writes(statement, id))
            || paramOperands.Any(index => StructuredLocalWrites.Writes(statement, expr => expr is SemanticExpression.Parameter parameter && parameter.Index == index))
            || ((_aliasedLocals is { } aliasedLocals && (operands.Any(aliasedLocals.Contains) || assigned.Any(aliasedLocals.Contains))
                    || _aliasedParams is { } aliasedParams && paramOperands.Any(aliasedParams.Contains))
                && CanMutateAliases(statement));
        var test = new StructuredStatement.Semantic(new SemanticStatement.Expression(guard.Condition, guard.Evidence), guard.Evidence);
        if (Reads(test)
            || Reads(guard.Then)
            || WritesOperand(test)
            || WritesOperand(guard.Then)
            // 前缀里后一句不读前一句赋的（各自独立，整段挪动次序不变也无妨，这里只认最简单的一种）。
            || prefix.Skip(1).Any(item => Reads(item))
            // 循环外（同块其余语句、外层）没人提到这些局部：循环从出口离开时它们的值无关紧要。
            || _occurrences is not { } occurrences
            || StructuredExpressionWalk.CountLocals(loop.Body) is var inside
                && assigned.Any(id => occurrences.GetValueOrDefault(id) != inside.GetValueOrDefault(id)))
        {
            return null;
        }

        return loop with
        {
            Body = loop.Body with { Statements = [guard, .. prefix, .. body[(count + 1)..]] }
        };
    }

    /// <summary>
    /// 一句之后接着执行的语句：同块里后面的语句（落出时再接外面的续体）；以 return / throw 收尾才算数，否则 null。
    /// </summary>
    private IReadOnlyList<StructuredStatement>? Continuation(List<StructuredStatement> following, IReadOnlyList<StructuredStatement>? outer)
    {
        if (following.Count == 0)
        {
            return outer;
        }

        var block = new StructuredStatement.Block([.. following], following[0].Evidence);
        if (!FallsThrough(block))
        {
            return following;
        }

        return outer is null ? null : [.. following, .. outer];
    }

    private StructuredStatement Statement(StructuredStatement statement, IReadOnlyList<StructuredStatement>? continuation) =>
        statement switch
        {
            StructuredStatement.Block block => Block(block, continuation),
            StructuredStatement.If conditional => conditional with
            {
                Then = Block(conditional.Then, continuation),
                Else = conditional.Else is { } otherwise ? Block(otherwise, continuation) : null
            },
            StructuredStatement.While loop => loop with { Body = Block(loop.Body, null) },
            StructuredStatement.DoWhile loop => loop with { Body = Block(loop.Body, null) },
            StructuredStatement.For loop => loop with { Body = Block(loop.Body, null) },
            StructuredStatement.ForEach loop => loop with { Body = Block(loop.Body, null) },
            StructuredStatement.Using scope => scope with { Body = Block(scope.Body, null) },
            StructuredStatement.Switch selection => selection with
            {
                Cases = [.. selection.Cases.Select(item => item with { Body = Block(item.Body, null) })],
                Default = Block(selection.Default, null)
            },
            StructuredStatement.Try guarded => guarded.MapBlocks(block => Block(block, null)),
            _ => statement
        };

    /// <summary>本循环的 break（以及 continue，<paramref name="breaksOnly"/> 为假时）的个数：内层循环、switch 里的不算。</summary>
    private static int Jumps(StructuredStatement statement, bool insideLoop, bool breaksOnly = false) =>
        statement switch
        {
            StructuredStatement.Break => 1,
            StructuredStatement.Continue => breaksOnly ? 0 : 1,
            StructuredStatement.Block block => block.Statements.Sum(child => Jumps(child, insideLoop, breaksOnly)),
            StructuredStatement.If conditional => Jumps(conditional.Then, insideLoop, breaksOnly)
                + (conditional.Else is { } otherwise ? Jumps(otherwise, insideLoop, breaksOnly) : 0),
            StructuredStatement.Using scope => Jumps(scope.Body, insideLoop, breaksOnly),
            StructuredStatement.Try guarded => StructuredBlocks.Children(guarded).Sum(child => Jumps(child, insideLoop, breaksOnly)),
            // 内层循环与 switch 里的 break / continue 指向它们自己（switch 里的 continue 仍指向本循环）。
            StructuredStatement.Switch selection => breaksOnly
                ? 0
                : selection.Cases.Sum(item => Continues(item.Body)) + Continues(selection.Default),
            _ => 0
        };

    /// <summary>switch 里指向外层循环的 continue。</summary>
    private static int Continues(StructuredStatement statement) =>
        statement switch
        {
            StructuredStatement.Continue => 1,
            StructuredStatement.Block block => block.Statements.Sum(Continues),
            StructuredStatement.If conditional => Continues(conditional.Then) + (conditional.Else is { } otherwise ? Continues(otherwise) : 0),
            StructuredStatement.Using scope => Continues(scope.Body),
            StructuredStatement.Try guarded => StructuredBlocks.Children(guarded).Sum(Continues),
            StructuredStatement.Switch selection => selection.Cases.Sum(item => Continues(item.Body)) + Continues(selection.Default),
            _ => 0
        };

    /// <summary>本循环的 break 换成收尾（内层循环、switch 里的不动）。</summary>
    private StructuredStatement ReplaceBreaks(StructuredStatement statement, IReadOnlyList<StructuredStatement> tail) =>
        statement switch
        {
            StructuredStatement.Break => new StructuredStatement.Block([.. tail], statement.Evidence),
            StructuredStatement.Block block => block with { Statements = [.. block.Statements.Select(child => ReplaceBreaks(child, tail))] },
            StructuredStatement.If conditional => conditional with
            {
                Then = (StructuredStatement.Block)ReplaceBreaks(conditional.Then, tail),
                Else = conditional.Else is { } otherwise ? (StructuredStatement.Block)ReplaceBreaks(otherwise, tail) : null
            },
            StructuredStatement.Using scope => scope with { Body = (StructuredStatement.Block)ReplaceBreaks(scope.Body, tail) },
            StructuredStatement.Try guarded => guarded.MapBlocks(block => (StructuredStatement.Block)ReplaceBreaks(block, tail)),
            _ => statement
        };

    /// <summary>块的末句是本循环的 break：那条路离开循环去收尾，改写时 break 换成收尾，同样不落出。</summary>
    private static bool EndsWithBreak(StructuredStatement.Block block) =>
        block.Statements.Length > 0
        && block.Statements[^1] switch
        {
            StructuredStatement.Break => true,
            StructuredStatement.Block inner => EndsWithBreak(inner),
            _ => false
        };

    /// <summary>块能不能正常落出：末句是 return / throw 就不能（break / continue / goto 在这里都算会落到别处，保守）。</summary>
    private static bool FallsThrough(StructuredStatement.Block block) =>
        block.Statements.Length == 0
        || block.Statements[^1] switch
        {
            StructuredStatement.Semantic { Statement: SemanticStatement.Return or SemanticStatement.Throw } => false,
            StructuredStatement.Block inner => FallsThrough(inner),
            _ => true
        };

    /// <summary>语句数，嵌套的块里的语句一起算（复合语句自己算一句）。</summary>
    private static int Size(StructuredStatement statement) =>
        statement switch
        {
            StructuredStatement.Block block => block.Statements.Sum(Size),
            StructuredStatement.If conditional => 1 + Size(conditional.Then) + (conditional.Else is { } otherwise ? Size(otherwise) : 0),
            StructuredStatement.While loop => 1 + Size(loop.Body),
            StructuredStatement.DoWhile loop => 1 + Size(loop.Body),
            StructuredStatement.For loop => 1 + Size(loop.Body),
            StructuredStatement.ForEach loop => 1 + Size(loop.Body),
            StructuredStatement.Using scope => 1 + Size(scope.Body),
            StructuredStatement.Switch selection => 1 + selection.Cases.Sum(item => Size(item.Body)) + Size(selection.Default),
            StructuredStatement.Try guarded => 1 + guarded.AllBlocks().Sum(Size),
            _ => 1
        };

    private static bool HasBreakInCleanupScope(StructuredStatement statement, bool inCleanup = false) =>
        statement switch
        {
            StructuredStatement.Break => inCleanup,
            StructuredStatement.Block block => block.Statements.Any(child => HasBreakInCleanupScope(child, inCleanup)),
            StructuredStatement.If conditional => HasBreakInCleanupScope(conditional.Then, inCleanup)
                || (conditional.Else is { } otherwise && HasBreakInCleanupScope(otherwise, inCleanup)),
            StructuredStatement.Using scope => HasBreakInCleanupScope(scope.Body, inCleanup: true),
            StructuredStatement.Try guarded => StructuredBlocks.Children(guarded).Any(child => HasBreakInCleanupScope(child, inCleanup: true)),
            _ => false
        };

    private static bool CanMutateAliases(StructuredStatement statement) =>
        StructuredExpressionWalk.Semantics(statement).Any(s => s is SemanticStatement.StoreIntrinsic
            || s is SemanticStatement.Assign { Target: not SemanticExpression.Local { Type: not TypeConstraint.ManagedByRef } })
        || StructuredExpressionWalk.All(statement).Any(n =>
            n is SemanticExpression.Call call && !KnownPureCalls.IsPure(call) && !KnownPureCalls.IsReadOnly(call) && call.InlinedAccessor != InlinedAccessorKind.Getter
            || n is SemanticExpression.NewObject created && !KnownPureCalls.IsPure(created)
            || n is SemanticExpression.NewArray or SemanticExpression.Await or SemanticExpression.AddressOf or SemanticExpression.Dereference
            || n is SemanticExpression.RuntimeIntrinsic intrinsic && (SemanticAliasing.IsCallIntrinsic(intrinsic) || !SemanticAliasing.IsPureIntrinsicForAliasing(intrinsic))
            || n is SemanticExpression.Unary u && (SemanticAliasing.IsAddressTakenUnary(u) || SemanticAliasing.IsMutatingUnary(u)));

    private static bool IsSafeIntegerDivisor(object? value) => value switch
    {
        sbyte v => v is not (0 or -1),
        byte v => v != 0,
        short v => v is not (0 or -1),
        ushort v => v != 0,
        int v => v is not (0 or -1),
        uint v => v != 0,
        long v => v is not (0 or -1),
        ulong v => v != 0,
        nint v => v is not (0 or -1),
        nuint v => v != 0,
        _ => false
    };
}
