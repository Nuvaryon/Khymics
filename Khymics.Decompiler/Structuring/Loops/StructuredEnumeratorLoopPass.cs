using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 循环里提前离开的 <c>foreach</c>（<c>foreach (x in c) { if (p(x)) { 找到; break; } }</c>）归约出来不是 <c>while (e.MoveNext())</c>：
/// 跳出循环的那条路和取完的那条路在机器码里汇合，于是循环头的测试被包在循环体里：
/// <list type="bullet">
/// <item><c>do { f = e.MoveNext(); if (!f) break; 体 } while (条件);</c>（f 随后被测，区分两条路）；</item>
/// <item><c>do { if (!e.MoveNext()) { X; break; } 体 } while (条件);</c>；</item>
/// <item><c>while (true) { if (e.MoveNext()) { 体 } else { X } 尾 }</c>：体落下去就是跳出（体里的 continue 才是下一轮），尾只走一次。</item>
/// </list>
/// 这里按控制流等价地写回 <c>while (e.MoveNext())</c>，下一趟就能收成 foreach：取完才做的 X 留在循环后面，用一个标志和提前离开区分；
/// X 只是给局部赋常量时可以提到循环前面（那些局部在体里另用一个局部，离开时才写回）。体里有说不清的跳转（goto、标号、跳出这个循环的 break）就不动。
/// </summary>
public sealed class StructuredEnumeratorLoopPass : IStructuredResugaringPass
{
    public StructuredStatement.Block Rewrite(StructuredStatement.Block body, StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        return RewriteBlock(body, new StructuredLocalNumbering(body), IsVoid(context.Semantic.ReturnType));
    }

    private static bool IsVoid(TypeConstraint type) =>
        type is TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Void" } };

    /// <summary>
    /// 循环走完之后接着的那一句，能代替循环里的 <c>break</c>：后面只有一句 <c>return 局部 / 常量</c>，或者后面什么都没有、这一层是 void 方法体。
    /// 整个尾巴都在循环里（<c>while (true) { if (e.MoveNext()) … else { …; if (k) break; } if (j) break; 尾; break; }</c>）的那种循环提前离开就是方法结束。
    /// </summary>
    private static StructuredStatement? ExitAfter(StructuredStatement.Block block, int index, bool voidBody, EvidenceSet evidence)
    {
        var following = block.Statements.AsSpan()[(index + 1)..];
        return following switch
        {
            [] when voidBody => new StructuredStatement.Semantic(new SemanticStatement.Return(null, evidence), evidence),
            [StructuredStatement.Semantic { Statement: SemanticStatement.Return { Value: null or SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Constant } } simple] => simple,
            _ => null
        };
    }

    private static StructuredStatement.Block RewriteBlock(StructuredStatement.Block block, StructuredLocalNumbering numbering, bool voidBody)
    {
        var output = new List<StructuredStatement>(block.Statements.Length);
        for (var index = 0; index < block.Statements.Length; index++)
        {
            var statement = block.Statements[index];
            // 只有方法体这一层后面什么都没有才等于方法结束。
            var nested = StructuredRewrite.MapChildren(statement, JumpScope.Root(null), (child, _) => RewriteBlock(child, numbering, voidBody: false));
            if (nested is StructuredStatement.DoWhile returning && ReturningDoForm(returning, block.Statements[(index + 1)..]) is { } moved)
            {
                output.AddRange(moved);
                break;
            }

            var exit = ExitAfter(block, index, voidBody, statement.Evidence);
            var replaced = nested switch
            {
                StructuredStatement.DoWhile loop => DoForm(loop, numbering),
                StructuredStatement.While { Condition: SemanticExpression.Constant { Value: true } } loop => ForeverForm(loop, numbering, exit),
                StructuredStatement.While loop when SemanticConstants.TryInt64(loop.Condition, out var always) && always != 0 => ForeverForm(loop, numbering, exit),
                StructuredStatement.Try guarded => HoistedConstants(guarded),
                _ => null
            };
            if (replaced is null)
            {
                output.Add(nested);
                continue;
            }

            output.AddRange(replaced);
        }

        return StructuredStatementFactory.Block(output);
    }

    /// <summary>
    /// 提到循环前面的常量赋值落在 try 里（<c>try { v = null; while (e.MoveNext()) … } finally { … }</c>）：赋常量不会抛，处理器也不看那些局部，挪到 try 前面，try 里才是单独一个循环。
    /// </summary>
    private static List<StructuredStatement>? HoistedConstants(StructuredStatement.Try guarded)
    {
        // 循环后面的常量赋值（调度器放进 try 的 `num = 0.0;`）同样不会抛：挪到 try 后面。
        var end = guarded.Body.Statements.Length;
        while (end > 0 && IsConstantAssign(guarded.Body.Statements[end - 1]))
        {
            end--;
        }

        var noCatchHandlers = guarded.Catches.IsDefaultOrEmpty
            && (guarded.IsFinally || guarded.IsFault || (guarded.Finally is not null && guarded.Handler.Statements.IsDefaultOrEmpty));
        if (noCatchHandlers
            && end < guarded.Body.Statements.Length
            && end > 0
            && guarded.Body.Statements[end - 1] is StructuredStatement.While { Condition: var iterate }
            && StructuredForEachPass.IsAnyMoveNext(iterate)
            && !guarded.Body.Statements[end..].Any(statement => MentionsInNonBody(guarded, TargetOf(statement).Id)))
        {
            var kept = guarded with { Body = StructuredStatementFactory.Block(guarded.Body.Statements[..end]) };
            return [.. HoistedConstants(kept) ?? [kept], .. guarded.Body.Statements[end..]];
        }

        // 循环后面可以再跟一句 return（foreach 里 break 出来之后的 `return result;` 被抄进了 try）。
        var trailing = guarded.Body.Statements is [.., StructuredStatement.Semantic { Statement: SemanticStatement.Return }] ? 1 : 0;
        var body = guarded.Body.Statements[..^trailing];
        if (body is not [.. var leading, StructuredStatement.While { Condition: var condition } loop]
            || leading.IsDefaultOrEmpty
            || !StructuredForEachPass.IsAnyMoveNext(condition)
            || !leading.All(IsConstantAssign)
            || leading.Any(statement => MentionsInNonBody(guarded, TargetOf(statement).Id)))
        {
            return null;
        }

        return [.. leading, guarded with { Body = StructuredStatementFactory.Block([loop, .. guarded.Body.Statements[^trailing..]]) }];
    }

    private static bool MentionsInNonBody(StructuredStatement.Try guarded, int id) =>
        StructuredExpressionWalk.All(guarded with { Body = StructuredStatementFactory.Block([]) })
            .OfType<SemanticExpression.Local>()
            .Any(local => local.Id == id);

    private static SemanticExpression PositiveCondition(SemanticExpression condition, bool negated) =>
        negated && condition is SemanticExpression.Unary { Operator: "!" } unary
            ? unary.Operand
            : condition;

    /// <summary>
    /// <c>do { if (!e.MoveNext()) { X; return; } 体 } while (条件); 后面;</c>，后面也不会落出去：源码是 <c>foreach (…) { 体; if (!条件) { 后面 } } X</c>，
    /// 提前离开的路本来就走不到 X，用不着标志。「后面」是挪进去，不是抄。
    /// </summary>
    private static List<StructuredStatement>? ReturningDoForm(StructuredStatement.DoWhile loop, ImmutableArray<StructuredStatement> following)
    {
        if (loop.Body.Statements is not [StructuredStatement.If { Else: null } test, .. var rest]
            || !StructuredForEachPass.TryMoveNextCondition(test.Condition, out _, out var negated)
            || !negated
            || test.Then.Statements.IsDefaultOrEmpty
            || test.Then.Statements[^1] is StructuredStatement.Break
            || StructuredContinuation.CanCompleteNormally(test.Then.Statements[^1])
            || !Plain(test.Then.Statements)
            || !Plain(rest)
            || following.IsDefaultOrEmpty
            || StructuredContinuation.CanCompleteNormally(following[^1])
            || !Plain(following))
        {
            return null;
        }

        var iterate = PositiveCondition(test.Condition, negated);
        return
        [
            new StructuredStatement.While(
                iterate,
                StructuredStatementFactory.Block(
                [
                    .. rest,
                    new StructuredStatement.If(StructuredStatementFactory.Negate(loop.Condition), StructuredStatementFactory.Block(following), null, loop.Evidence)
                ]),
                loop.Evidence),
            .. test.Then.Statements
        ];
    }

    /// <summary><c>do { 取下一个; 取完就离开; 体 } while (条件);</c></summary>
    private static List<StructuredStatement>? DoForm(StructuredStatement.DoWhile loop, StructuredLocalNumbering numbering)
    {
        var evidence = loop.Evidence;
        var statements = loop.Body.Statements;
        if (statements is [
                StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local flag, Value: var moveNext } },
                StructuredStatement.If exit,
                .. var afterFlag]
            && StructuredForEachPass.IsAnyMoveNext(moveNext))
        {
            ImmutableArray<StructuredStatement> exitBranch;
            ImmutableArray<StructuredStatement> bodyStmts;
            var matched = false;
            if (exit.Else is null && StructuredForEachPass.IsNegationOf(exit.Condition, flag.Id))
            {
                exitBranch = exit.Then.Statements;
                bodyStmts = afterFlag;
                matched = true;
            }
            else if (exit.Else is { } positiveElse
                && afterFlag.IsDefaultOrEmpty
                && exit.Condition is SemanticExpression.Local condLocal
                && condLocal.Id == flag.Id)
            {
                exitBranch = positiveElse.Statements;
                bodyStmts = exit.Then.Statements;
                matched = true;
            }
            else if (exit.Else is { } negatedOtherwise
                && afterFlag.IsDefaultOrEmpty
                && StructuredForEachPass.IsNegationOf(exit.Condition, flag.Id))
            {
                exitBranch = exit.Then.Statements;
                bodyStmts = negatedOtherwise.Statements;
                matched = true;
            }
            else
            {
                exitBranch = default;
                bodyStmts = default;
            }

            if (matched
                // 取完离开那一臂可以多一句把标志写成它已经是的 false。
                && exitBranch is [StructuredStatement.Break]
                    or [StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local, Value: SemanticExpression.Constant } }, StructuredStatement.Break]
                && (exitBranch.Length == 1
                    || exitBranch[0] is StructuredStatement.Semantic
                        {
                            Statement: SemanticStatement.Assign
                            {
                                Target: SemanticExpression.Local rewritten,
                                Value: SemanticExpression.Constant exitConstant
                            }
                        }
                        && rewritten.Id == flag.Id
                        && (exitConstant.Value is false || SemanticConstants.TryInt64(exitConstant, out var exitZero) && exitZero == 0))
                && Plain(bodyStmts)
                && !bodyStmts.Any(statement => StructuredForEachPass.Mentions(statement, flag.Id))
                && !SemanticExpressionWalk.All(loop.Condition).OfType<SemanticExpression.Local>().Any(local => local.Id == flag.Id))
            {
                return
                [
                    Assign(flag, False(flag, evidence), evidence),
                    new StructuredStatement.While(
                        moveNext,
                        StructuredStatementFactory.Block(
                        [
                            .. bodyStmts,
                            new StructuredStatement.If(
                                StructuredStatementFactory.Negate(loop.Condition),
                                StructuredStatementFactory.Block([Assign(flag, True(flag, evidence), evidence), new StructuredStatement.Break(evidence)]),
                                null,
                                evidence)
                        ]),
                        evidence)
                ];
            }
        }

        if (statements is [StructuredStatement.If { Else: { } otherwise } splitTest]
            && StructuredForEachPass.TryMoveNextCondition(splitTest.Condition, out _, out var splitNegated))
        {
            var splitIterate = PositiveCondition(splitTest.Condition, splitNegated);
            var splitBody = splitNegated ? otherwise.Statements : splitTest.Then.Statements;
            var splitExit = splitNegated ? splitTest.Then.Statements : otherwise.Statements;
            if (splitExit is [.. var splitExhausted, StructuredStatement.Break]
                && Plain(splitBody)
                && Plain(splitExhausted))
            {
                return Leave(
                    splitIterate,
                    splitExhausted,
                    splitBody,
                    body => new StructuredStatement.If(StructuredStatementFactory.Negate(body.Condition), body.Leave, null, evidence),
                    loop.Condition,
                    [],
                    evidence,
                    numbering);
            }
        }

        if (statements is not [StructuredStatement.If { Else: null } test, .. var rest]
            || !StructuredForEachPass.TryMoveNextCondition(test.Condition, out _, out var negated)
            || !negated
            || test.Then.Statements is not [.. var exhausted, StructuredStatement.Break]
            || !Plain(rest)
            || !Plain(exhausted))
        {
            return null;
        }

        var iterate = PositiveCondition(test.Condition, negated);
        return Leave(
            iterate,
            exhausted,
            rest,
            body => new StructuredStatement.If(StructuredStatementFactory.Negate(body.Condition), body.Leave, null, evidence),
            loop.Condition,
            [],
            evidence,
            numbering);
    }

    /// <summary><c>while (true) { 声明; if (e.MoveNext()) { 体 } else { X } 尾 }</c></summary>
    private static List<StructuredStatement>? ForeverForm(StructuredStatement.While loop, StructuredLocalNumbering numbering, StructuredStatement? exit)
    {
        var evidence = loop.Evidence;
        var statements = loop.Body.Statements;
        var at = 0;
        while (at < statements.Length && IsDeclaration(statements[at]))
        {
            at++;
        }

        if (at >= statements.Length
            || statements[at] is not StructuredStatement.If test
            || !StructuredForEachPass.TryMoveNextCondition(test.Condition, out _, out var negated))
        {
            return null;
        }

        var iterate = PositiveCondition(test.Condition, negated);

        var declarations = statements[..at];
        var after = statements[(at + 1)..];
        var body = (negated ? test.Else?.Statements : test.Then.Statements) ?? [];
        var otherwise = (negated ? test.Then.Statements : test.Else?.Statements) ?? [];

        // 取完那条路自己就离开（`else { X; break; }`、`if (!e.MoveNext()) { X; return; }`）：体接着尾就是一轮，循环结束才做 X。
        if (!otherwise.IsDefaultOrEmpty && !StructuredContinuation.CanCompleteNormally(otherwise[^1]))
        {
            var leave = otherwise[^1] is StructuredStatement.Break ? otherwise[..^1] : otherwise;
            return !Plain(body, allowContinue: true) || !Plain(after, allowContinue: true) || !Plain(leave)
                ? null
                :
                [
                    .. declarations,
                    new StructuredStatement.While(iterate, StructuredStatementFactory.Block([.. body, .. after]), evidence),
                    .. leave
                ];
        }

        // 否则尾只走一次：它一定离开循环（结尾 break 或 return），循环回去只能是体里的 continue。
        if (after.IsDefaultOrEmpty
            || StructuredContinuation.CanCompleteNormally(after[^1]))
        {
            return null;
        }

        var tail = InvertedTailGuards(after);
        if (exit is not null)
        {
            tail = [.. tail.Select(statement => BreaksToExit(statement, exit))];
            otherwise = [.. otherwise.Select(statement => BreaksToExit(statement, exit))];
        }

        if (!Plain(tail) || !Plain(body, allowContinue: true) || !Plain(otherwise))
        {
            return null;
        }

        if (!CanFallThrough(body))
        {
            return
            [
                .. declarations,
                new StructuredStatement.While(iterate, StructuredStatementFactory.Block(body), evidence),
                .. otherwise,
                .. tail
            ];
        }

        return Leave(
            iterate,
            otherwise,
            body,
            parts => parts.Leave,
            null,
            [.. declarations, .. tail],
            evidence,
            numbering,
            declarations.Length);
    }

    /// <summary>
    /// 结尾是 <c>break</c> 的尾巴（去掉那句）：<c>if (c) break; 其余; break;</c> 就是 <c>if (!c) { 其余 }</c>，从后往前收。
    /// </summary>
    private static ImmutableArray<StructuredStatement> InvertedTailGuards(ImmutableArray<StructuredStatement> statements)
    {
        var tail = statements[^1] is StructuredStatement.Break ? statements[..^1] : statements;
        if (statements[^1] is not StructuredStatement.Break)
        {
            return tail;
        }

        var result = tail.ToList();
        for (var index = result.Count - 1; index >= 0; index--)
        {
            if (result[index] is StructuredStatement.If { Else: null, Then.Statements: [StructuredStatement.Break] } guard)
            {
                var rest = result.Skip(index + 1).ToList();
                result.RemoveRange(index, result.Count - index);
                if (rest.Count > 0)
                {
                    result.Add(new StructuredStatement.If(StructuredStatementFactory.Negate(guard.Condition), StructuredStatementFactory.Block(rest), null, guard.Evidence));
                }
            }
        }

        return [.. result];
    }

    /// <summary>这一层循环自己的 break（内层循环、switch 的不算）换成循环后面那一句。</summary>
    private static StructuredStatement BreaksToExit(StructuredStatement statement, StructuredStatement exit) =>
        statement switch
        {
            StructuredStatement.Break => exit,
            StructuredStatement.While or StructuredStatement.DoWhile or StructuredStatement.For or StructuredStatement.ForEach or StructuredStatement.Switch => statement,
            _ => StructuredRewrite.MapChildren(statement, JumpScope.Root(null), (child, _) => StructuredStatementFactory.Block(child.Statements.Select(item => BreaksToExit(item, exit))))
        };

    private readonly record struct LeaveParts(SemanticExpression Condition, StructuredStatement.Block Leave);

    /// <summary>
    /// 体走到 <paramref name="condition"/> 不成立（没给条件就是走到体尾）算提前离开，取完才做 <paramref name="exhausted"/>。
    /// 结果是 <c>[surrounding 的前 split 句] X 或标志; while (iterate) { 体; 离开 } [取完才做] [surrounding 的其余]</c>。
    /// </summary>
    private static List<StructuredStatement>? Leave(
        SemanticExpression iterate,
        ImmutableArray<StructuredStatement> exhausted,
        ImmutableArray<StructuredStatement> body,
        Func<LeaveParts, StructuredStatement> shape,
        SemanticExpression? condition,
        ImmutableArray<StructuredStatement> surrounding,
        EvidenceSet evidence,
        StructuredLocalNumbering numbering,
        int split = 0)
    {
        var before = surrounding.IsDefaultOrEmpty ? [] : surrounding[..split];
        var following = surrounding.IsDefaultOrEmpty ? [] : surrounding[split..];
        var breakOut = (StructuredStatement)new StructuredStatement.Break(evidence);
        if (exhausted.IsDefaultOrEmpty)
        {
            return
            [
                .. before,
                new StructuredStatement.While(
                    iterate,
                    StructuredStatementFactory.Block([.. body, shape(new LeaveParts(condition ?? Always(evidence), StructuredStatementFactory.Block([breakOut])))]),
                    evidence),
                .. following
            ];
        }

        var renames = new Dictionary<int, SemanticExpression.Local>();
        var written = new List<StructuredStatement>();
        if (exhausted.All(IsConstantAssign))
        {
            var ok = true;
            foreach (var target in exhausted.Select(TargetOf))
            {
                // 体里没提到的局部提到循环前，提前离开的那条路上也被写了——它原来留着循环前的值（RTLFixerTool.ReturnTashkeel 的出口标志
                // `if (!e.MoveNext()) { flag = true; break; }`，提前之后 `if (flag) break;` 恒成立，找到之后那句写再也走不到）。
                // 只有体里先写后读的才能改名、离开时写回；别的用标志区分两条路。
                if (target.Type is TypeConstraint.ManagedByRef
                    || !FirstMentionIsWrite(body, target.Id)
                    || LambdaMentions(body, target.Id)
                    || numbering.Allocate(target.Id) is not { } fresh)
                {
                    ok = false;
                    break;
                }

                renames[target.Id] = target with { Id = fresh, PreferredName = target.PreferredName };
                written.Add(Assign(target, renames[target.Id], evidence));
            }

            if (ok)
            {
                var renamed = body.Select(statement => Renamed(statement, renames)).ToImmutableArray();
                var test = condition is null ? Always(evidence) : RenamedExpression(condition, renames);
                return
                [
                    .. before,
                    .. exhausted,
                    new StructuredStatement.While(
                        iterate,
                        StructuredStatementFactory.Block([.. renamed, shape(new LeaveParts(test, StructuredStatementFactory.Block([.. written, breakOut])))]),
                        evidence),
                    .. following
                ];
            }
        }

        if (numbering.Allocate(((SemanticExpression.Local?)SemanticExpressionWalk.All(iterate).OfType<SemanticExpression.Local>().FirstOrDefault())?.Id ?? 0) is not { } flagId)
        {
            return null;
        }

        var boolean = new TypeConstraint.Integer(1, Signedness.Unsigned, evidence);
        var left = new SemanticExpression.Local(flagId, "flag", boolean, evidence);
        return
        [
            .. before,
            Assign(left, False(left, evidence), evidence),
            new StructuredStatement.While(
                iterate,
                StructuredStatementFactory.Block(
                [
                    .. body,
                    shape(new LeaveParts(condition ?? Always(evidence), StructuredStatementFactory.Block([Assign(left, True(left, evidence), evidence), breakOut])))
                ]),
                evidence),
            new StructuredStatement.If(StructuredStatementFactory.Negate(left), StructuredStatementFactory.Block(exhausted), null, evidence),
            .. following
        ];
    }

    private static SemanticExpression Always(EvidenceSet evidence) =>
        new SemanticExpression.Constant(1L, new TypeConstraint.Integer(1, Signedness.Unsigned, evidence), evidence);

    private static SemanticExpression True(SemanticExpression.Local flag, EvidenceSet evidence) =>
        new SemanticExpression.Constant(1, flag.Type, evidence);

    private static SemanticExpression False(SemanticExpression.Local flag, EvidenceSet evidence) =>
        new SemanticExpression.Constant(0, flag.Type, evidence);

    private static StructuredStatement Assign(SemanticExpression.Local target, SemanticExpression value, EvidenceSet evidence) =>
        new StructuredStatement.Semantic(new SemanticStatement.Assign(target, value, evidence), evidence);

    private static bool IsDeclaration(StructuredStatement statement) =>
        statement is StructuredStatement.Semantic
        {
            Statement: SemanticStatement.Assign
            {
                Target: SemanticExpression.Local,
                Value: SemanticExpression.RuntimeIntrinsic { Name: "Default" or "Uninitialized" }
            }
        };

    private static bool IsConstantAssign(StructuredStatement statement) =>
        statement is StructuredStatement.Semantic
        {
            Statement: SemanticStatement.Assign
            {
                Target: SemanticExpression.Local,
                Value: SemanticExpression.Constant or SemanticExpression.RuntimeIntrinsic { Name: "Default" }
            }
        };

    private static SemanticExpression.Local TargetOf(StructuredStatement statement) =>
        (SemanticExpression.Local)((SemanticStatement.Assign)((StructuredStatement.Semantic)statement).Statement).Target;

    private static bool MentionedIn(SemanticExpression expression, int id) =>
        SemanticExpressionWalk.All(expression).OfType<SemanticExpression.Local>().Any(local => local.Id == id);

    private static bool LambdaMentions(ImmutableArray<StructuredStatement> body, int id) =>
        body.SelectMany(StructuredExpressionWalk.All)
            .OfType<SemanticExpression.Lambda>()
            .Any(lambda => lambda.BodyStatements.SelectMany(SemanticExpressionWalk.All)
                .Concat(lambda.StructuredBody is { } sb ? StructuredExpressionWalk.All(sb) : [])
                .OfType<SemanticExpression.Local>()
                .Any(local => local.Id == id));

    /// <summary>顶层语句里第一次提到这个局部的是给它赋值（值里不读它）：体里不会读到上一轮留下的值。</summary>
    private static bool FirstMentionIsWrite(ImmutableArray<StructuredStatement> body, int id)
    {
        foreach (var statement in body)
        {
            if (statement is StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value } }
                && target.Id == id)
            {
                return !MentionedIn(value, id) && !StructuredLocalWrites.Writes(value, id);
            }

            if (StructuredForEachPass.Mentions(statement, id) || StructuredLocalWrites.Writes(statement, id))
            {
                return false;
            }
        }

        return false;
    }

    private static StructuredStatement Renamed(StructuredStatement statement, IReadOnlyDictionary<int, SemanticExpression.Local> renames) =>
        renames.Count == 0
            ? statement
            : StructuredExpressionMap.Map(statement, expression => expression is SemanticExpression.Local local && renames.TryGetValue(local.Id, out var fresh) ? fresh : expression);

    private static SemanticExpression RenamedExpression(SemanticExpression expression, IReadOnlyDictionary<int, SemanticExpression.Local> renames) =>
        renames.Count == 0
            ? expression
            : SemanticExpressionRewrite.Expression(expression, item => item is SemanticExpression.Local local && renames.TryGetValue(local.Id, out var fresh) ? fresh : item);

    /// <summary>没有 goto / 标号，也没有跳出这一层循环的 break（continue 只有明说才行）。</summary>
    private static bool Plain(ImmutableArray<StructuredStatement> statements, bool allowContinue = false) =>
        statements.All(statement => !StructuredLabels.ContainsJumpOrLabel(statement) && !OwnJump(statement, allowContinue));

    private static bool OwnJump(StructuredStatement statement, bool allowContinue, bool insideSwitch = false) =>
        statement switch
        {
            StructuredStatement.Break => !insideSwitch,
            StructuredStatement.Continue => !allowContinue,
            StructuredStatement.Block block => block.Statements.Any(child => OwnJump(child, allowContinue, insideSwitch)),
            StructuredStatement.If conditional => OwnJump(conditional.Then, allowContinue, insideSwitch)
                || (conditional.Else is { } otherwise && OwnJump(otherwise, allowContinue, insideSwitch)),
            StructuredStatement.Try guarded =>
                OwnJump(guarded.Body, allowContinue, insideSwitch)
                || (guarded.Catches.IsDefaultOrEmpty
                    ? OwnJump(guarded.Handler, allowContinue, insideSwitch)
                    : guarded.Catches.Any(c => OwnJump(c.Body, allowContinue, insideSwitch)))
                || (guarded.EffectiveFinally is { } fin && OwnJump(fin, allowContinue, insideSwitch)),
            StructuredStatement.Using scoped => OwnJump(scoped.Body, allowContinue, insideSwitch),
            StructuredStatement.Switch selection => selection.Cases.Any(item => OwnJump(item.Body, allowContinue, insideSwitch: true))
                || OwnJump(selection.Default, allowContinue, insideSwitch: true),
            _ => false
        };

    /// <summary>体能不能走到末尾（走到末尾就是跳出）。</summary>
    private static bool CanFallThrough(ImmutableArray<StructuredStatement> body) =>
        body.IsDefaultOrEmpty || StructuredContinuation.CanCompleteNormally(body[^1]);
}
