using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 循环体里的自回边：<c>L: 守卫; 步进; goto L</c>，出口只有
/// <c>continue/return/throw</c>。il2cpp（2020–6000）把源码
/// <c>while (i &lt; n &amp;&amp; c != '\n') i++;</c> 编成标签回边，
/// 命中结束条件时 <c>continue</c> 外层 for。
///
/// 各条 continue 尾巴必须相同，才能改成 <c>break</c> 并提到 while
/// 后面——否则内层 while 的 continue 会吃掉外层 for 的步进。
/// 入口处的 <c>goto L</c> 抄进 while，不绑脚本、类型名或版本。
///
/// 体里已经是循环、并且还有跳回本头的 <c>goto L</c>（内层 do-while
/// 先收掉之后，外层 <c>while (parsing)</c> 仍是标签回边）时，那些
/// goto 改成 continue，收成 <c>while (true)</c>。体里的 continue/break
/// 属于外层循环，不能包进来。
/// </summary>
public sealed class StructuredSelfGotoWhilePass : IControlFlowRewrite
{
    // Large lowered foreach/while bodies routinely exceed the old 96-statement
    // guard (especially after helper and bounds-check folding).  The header-cycle
    // rewrite below remains conservative: labels, switches, try/finally, foreign
    // gotos and unconditional bodies are still rejected.  Raising only this
    // structural budget lets those proven single-header loops become a normal
    // while instead of leaking hundreds of ``goto B…`` statements.
    private const int MaximumHeaderCycleStatements = 512;

    public StructuredStatement.Block Rewrite(
        StructuredStatement.Block body,
        StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        // A fallback body for an irreducible CFG is deliberately represented
        // with labels.  Reinterpreting one of its dispatcher cycles as
        // while(true) would erase a distinct entry edge and change control
        // flow; leave that form to the explicit-goto emitter.  Reducible
        // graphs (including large lowered iterator loops) remain eligible for
        // the structural recovery below.
        if (context.OriginalIrreducible)
        {
            return body;
        }
        return Recover(RewriteNested(body));
    }

    private static StructuredStatement.Block RewriteNested(StructuredStatement.Block block) =>
        StructuredStatementFactory.Block(block.Statements.Select(RewriteNested));

    private static StructuredStatement RewriteNested(StructuredStatement statement) =>
        statement switch
        {
            StructuredStatement.Block inner => RewriteNested(inner),
            StructuredStatement.If conditional => conditional with
            {
                Then = RewriteNested(conditional.Then),
                Else = conditional.Else is null ? null : RewriteNested(conditional.Else)
            },
            StructuredStatement.While loop => loop with { Body = RewriteNested(loop.Body) },
            StructuredStatement.DoWhile loop => loop with { Body = RewriteNested(loop.Body) },
            StructuredStatement.For loop => loop with { Body = RewriteNested(loop.Body) },
            StructuredStatement.ForEach loop => loop with { Body = RewriteNested(loop.Body) },
            StructuredStatement.Using resource => resource with { Body = RewriteNested(resource.Body) },
            StructuredStatement.Switch selection => selection with
            {
                Cases = selection.Cases
                    .Select(item => item with { Body = RewriteNested(item.Body) })
                    .ToImmutableArray(),
                Default = RewriteNested(selection.Default)
            },
            StructuredStatement.Try guarded => guarded with
            {
                Body = RewriteNested(guarded.Body),
                Handler = RewriteNested(guarded.Handler)
            },
            _ => statement
        };

    private static StructuredStatement.Block Recover(StructuredStatement.Block body) =>
        Recover(body, followed: false);

    private static StructuredStatement.Block Recover(
        StructuredStatement.Block body,
        bool followed)
    {
        var statements = body.Statements.ToList();
        RecoverList(statements, followed);
        return StructuredStatementFactory.Block(statements);
    }

    private static void RecoverList(List<StructuredStatement> statements, bool followed)
    {
        // **先在原始语句表上算一次"出口在区域外"的标签**：后面每一轮恢复都会把
        // goto/标签消化掉（实测第一轮之后区域里只剩两条语义语句），到那时再判就晚了。
        // 判据：该标签到它的回边之间**只有内部跳转、没有任何指向区域外的转移**，
        // 说明这个循环的出口留在了区域外面（实测形态：`B4: if (cond) goto B25 else goto B19;
        // B19: num = 0; goto B24; B24: body; goto B37; B37: num++; goto B24;`）
        // ⇒ 收成 `while (true)` 会让"每轮重判条件"消失。判据纯结构性，任意 Unity 版本一致。
        var unclosed = UnclosedHeaders(statements);
        if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_STRUCTURE") == "1" && unclosed.Count > 0)
        {
            Console.Error.WriteLine(
                $"[selfgoto-unclosed] {string.Join(",", unclosed)} (共 {statements.Count} 条语句)");
        }
        var rounds = 0;
        var limit = Math.Max(8, statements.Count + 4);
        while (TryRecoverOnce(statements, followed, unclosed))
        {
            if (++rounds >= limit)
            {
                break;
            }
        }

        for (var index = 0; index < statements.Count; index++)
        {
            // 表内最后一个语句的"后面"= 这张表自己的后面。
            statements[index] = RecoverNested(statements[index], followed || index < statements.Count - 1);
        }
    }

    private static StructuredStatement RecoverNested(
        StructuredStatement statement,
        bool followed) =>
        statement switch
        {
            StructuredStatement.Block inner => Recover(inner, followed),
            StructuredStatement.If conditional => conditional with
            {
                Then = Recover(conditional.Then, followed),
                Else = conditional.Else is null ? null : Recover(conditional.Else, followed)
            },
            StructuredStatement.While loop => loop with { Body = Recover(loop.Body, false) },
            StructuredStatement.DoWhile loop => loop with { Body = Recover(loop.Body, false) },
            StructuredStatement.For loop => loop with { Body = Recover(loop.Body, false) },
            StructuredStatement.ForEach loop => loop with { Body = Recover(loop.Body, false) },
            StructuredStatement.Using resource => resource with { Body = Recover(resource.Body, followed) },
            StructuredStatement.Switch selection => selection with
            {
                Cases = selection.Cases
                    .Select(item => item with { Body = Recover(item.Body, followed) })
                    .ToImmutableArray(),
                Default = Recover(selection.Default, followed)
            },
            StructuredStatement.Try guarded => guarded with
            {
                Body = Recover(guarded.Body, followed),
                Handler = Recover(guarded.Handler, followed)
            },
            _ => statement
        };

    private static bool TryRecoverOnce(
        List<StructuredStatement> statements,
        bool followed,
        HashSet<string> unclosed)
    {
        for (var labelIndex = 0; labelIndex < statements.Count; labelIndex++)
        {
            if (statements[labelIndex] is not StructuredStatement.Label header)
            {
                continue;
            }

            // Natural-loop reduction can leave the latch entirely inside the
            // final conditional (the common `if (work) continue;` shape), so
            // there is no top-level `goto B…` for TryFindBackEdge to see.  A
            // failed MoveNext guard is a stronger, compiler-independent proof
            // of a foreach/while header: it exits the method, while the body
            // must end in a transfer back to the same header.  Recover that
            // shape before falling back to labels; foreign transfers and
            // nested control constructs remain rejected by the same safety
            // predicate used by the ordinary header-cycle path.
            if (!TryFindBackEdge(statements, labelIndex, header.Name, out var gotoIndex))
            {
                // A lowered counted/while loop often has no top-level goto:
                // the latch is the final conditional arm (`if (c) goto L`)
                // and the statements after that arm are the loop's exit
                // continuation.  This is the shape emitted for both Unity's
                // random-pick loops and iterator state machines.  Recover it
                // only when there is a concrete continuation after the last
                // header edge; without one, changing a terminal cycle into a
                // `while (true)` could turn an intentional fall-through into
                // a silent endless loop.
                if (TryBuildNestedHeaderCycle(
                        statements,
                        labelIndex,
                        header.Name,
                        header.Evidence,
                        out var nestedEnd,
                        out var nestedReplacement))
                {
                    var hasExternalEntry = statements
                        .Take(labelIndex)
                        .Concat(statements.Skip(nestedEnd))
                        .Any(statement => ContainsGoto(statement, header.Name));
                    statements.RemoveRange(labelIndex, nestedEnd - labelIndex);
                    if (hasExternalEntry)
                    {
                        statements.Insert(labelIndex, header);
                        labelIndex++;
                    }

                    statements.InsertRange(labelIndex, nestedReplacement);
                    return true;
                }

                if (TryBuildGuardedHeaderCycle(
                        statements,
                        labelIndex,
                        header.Name,
                        header.Evidence,
                        out var guardedEnd,
                        out var guardedReplacement))
                {
                    var guardedKeepAtLabel = !OnlyReachedByGoto(statements, labelIndex);
                    for (var index = 0; index < statements.Count; index++)
                    {
                        if (index >= labelIndex && index < guardedEnd)
                        {
                            continue;
                        }

                        statements[index] = ExpandGotos(
                            statements[index],
                            header.Name,
                            guardedReplacement);
                    }

                    statements.RemoveRange(labelIndex, guardedEnd - labelIndex);
                    if (guardedKeepAtLabel)
                    {
                        statements.InsertRange(labelIndex, guardedReplacement);
                    }

                    return true;
                }

                continue;
            }

            var body = statements
                .Skip(labelIndex + 1)
                .Take(gotoIndex - labelIndex - 1)
                .ToList();
            if (!TryBuildWhile(body, header.Evidence, out var replacement)
                && !TryBuildHeaderCycle(body, header.Name, header.Evidence, out replacement))
            {
                continue;
            }

            // **安全闸（语义正确性优先于形状）**：恢复出来的循环必须真能出去。
            // 自回边恢复成 `while (true)` 时，循环的出口判定有可能在兜底结构化里
            // 被提到了标签**外面**（实测的形态：`if (len >= 1) { …; num++; goto L; }`
            // 收成 `if (len >= 1) { while (true) { …; } }`），而这里只看"标签 + 回边"，
            // 于是产物变成**永不退出**的循环——那是错的代码。
            // 判据：恢复出的 `while (true)` 体里**没有任何离开循环的手段**（break / goto /
            // return / throw）⇒ 放弃这次恢复，保留 `label`/`goto`（形状差但语义对）。
            //
            // 为什么不再要求"后面还有语句"：goto 形态里**回边指向哪个标签**才是"每轮重判条件"
            // 的载体——`L24: if (cond) goto L37; else goto L25;  L37: …; goto L24;` 收成
            // `L37: …; goto L37` 这种 `while (true)` 时，回边到 L24 的语义就丢了，
            // 产物变成"只判首轮"。上面那条 is-unclosed 判据看不到这一步（体里确实没有出口），
            // 所以这里**只要体里没有出口就拒绝恢复**：源码级 `while (true)` 一定有出口
            // （break / return / throw / goto），真·无出口循环（`while(true) { yield … }`）
            // 退回 label + goto 只是难看，**语义是对的**。
            // 只看结构与出口存在性，与脚本、类型名、Unity 版本无关。
            if (replacement.Length == 1
                && replacement[0] is StructuredStatement.While
                {
                    Condition: SemanticExpression.Constant
                } recoveredLoop
                && !HasExit(recoveredLoop)
                && (unclosed.Contains(header.Name)
                    || HasEnteringConditionPair(statements, labelIndex, header.Name)
                    || MovesOnlyWithinRegion(body, header.Name)
                    || TraceRegion(body, header.Name)))
            {
                continue;
            }

            for (var index = 0; index < statements.Count; index++)
            {
                if (index >= labelIndex && index <= gotoIndex)
                {
                    continue;
                }

                statements[index] = ExpandGotos(statements[index], header.Name, replacement);
            }

            var keepAtLabel = !OnlyReachedByGoto(statements, labelIndex);
            statements.RemoveRange(labelIndex, gotoIndex - labelIndex + 1);
            if (keepAtLabel)
            {
                statements.InsertRange(labelIndex, replacement);
            }

            return true;
        }

        return false;
    }

    /// <summary>
    /// Recover a header whose back-edge is nested in the final conditional and
    /// whose continuation follows that conditional:
    /// <c>L: body; if (keepGoing) goto L; exit;</c>.
    ///
    /// The ordinary header-cycle path intentionally requires a top-level
    /// back-edge so it cannot accidentally consume the code after a loop.  In
    /// this variant the boundary is explicit: the last statement containing a
    /// jump to <paramref name="header"/> is the latch, and at least one
    /// non-label statement follows it.  Replacing the nested edges with
    /// <c>continue</c> and adding a conservative <c>break</c> for the
    /// fall-through path preserves the original CFG without guessing a loop
    /// condition.  The guard is purely structural and therefore applies to
    /// all Unity IL2CPP versions.
    /// </summary>
    private static bool TryBuildNestedHeaderCycle(
        IReadOnlyList<StructuredStatement> statements,
        int labelIndex,
        string header,
        EvidenceSet evidence,
        out int end,
        out ImmutableArray<StructuredStatement> replacement)
    {
        end = labelIndex;
        replacement = [];
        var boundary = statements.Count;
        for (var index = labelIndex + 1; index < statements.Count; index++)
        {
            if (statements[index] is StructuredStatement.Label)
            {
                boundary = index;
                break;
            }
        }

        var lastBackEdge = -1;
        for (var index = labelIndex + 1; index < boundary; index++)
        {
            if (ContainsGoto(statements[index], header))
            {
                lastBackEdge = index;
            }
        }

        // No continuation means this could be a deliberate terminal cycle;
        // leave it to the existing conservative paths.
        if (lastBackEdge < labelIndex + 1 || lastBackEdge >= boundary - 1)
        {
            return false;
        }

        var region = statements
            .Skip(labelIndex + 1)
            .Take(lastBackEdge - labelIndex)
            .ToList();
        if (region.Count is 0 or > MaximumHeaderCycleStatements
            || region.Any(statement => RejectsHeaderCycle(statement, header))
            || !region.Any(statement => TargetsHeader(statement, header)))
        {
            return false;
        }

        var rewritten = region
            .Select(statement => RewriteHeaderGoto(statement, header))
            .ToList();
        var loopBody = StructuredStatementFactory.Block(rewritten);
        if (!StructuredContinuation.AlwaysTransfers(loopBody))
        {
            rewritten.Add(new StructuredStatement.Break(evidence));
            loopBody = StructuredStatementFactory.Block(rewritten);
        }

        end = lastBackEdge + 1;
        replacement =
        [
            WhileTrue(loopBody, evidence)
        ];
        return true;
    }

    /// <summary>
    /// Recovers a loop whose back edges are nested in the final conditional:
    /// <c>L: if (!MoveNext()) return; body; if (c) goto L;</c>.  The old
    /// top-level-only scan missed this very common enumerator lowering and
    /// left a bare label in otherwise valid C#.
    /// </summary>
    private static bool TryBuildGuardedHeaderCycle(
        IReadOnlyList<StructuredStatement> statements,
        int labelIndex,
        string header,
        EvidenceSet evidence,
        out int end,
        out ImmutableArray<StructuredStatement> replacement)
    {
        end = labelIndex;
        replacement = [];
        if (labelIndex + 2 >= statements.Count
            || statements[labelIndex + 1] is not StructuredStatement.If
            {
                Else: null,
                Then: var guardExit
            } guard
            || !IsMethodExit(guardExit))
        {
            return false;
        }

        end = statements
            .Select((statement, index) => (statement, index))
            .Skip(labelIndex + 1)
            .FirstOrDefault(item => item.statement is StructuredStatement.Label)
            .index;
        if (end == 0)
        {
            end = statements.Count;
        }

        var body = statements
            .Skip(labelIndex + 2)
            .Take(end - labelIndex - 2)
            .ToList();
        if (body.Count is 0 or > MaximumHeaderCycleStatements
            || !body.Any(statement => TargetsHeader(statement, header))
            || !TargetsHeader(body[^1], header)
            || body.Any(statement => RejectsHeaderCycle(statement, header)))
        {
            return false;
        }

        var rewritten = body
            .Select(statement => RewriteHeaderGoto(statement, header))
            .ToList();
        replacement =
        [
            new StructuredStatement.While(
                StructuredStatementFactory.Negate(guard.Condition),
                StructuredStatementFactory.Block(rewritten),
                evidence.Union(guard.Evidence))
        ];
        return true;
    }

    /// <summary>Guard arm must leave the method, not merely jump to another label.</summary>
    private static bool IsMethodExit(StructuredStatement statement) =>
        statement switch
        {
            StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Return or SemanticStatement.Throw
            } => true,
            StructuredStatement.Block block =>
                block.Statements.Length > 0
                && block.Statements.All(IsMethodExitOrPure)
                && IsMethodExit(block.Statements[^1]),
            _ => false
        };

    private static bool IsMethodExitOrPure(StructuredStatement statement) =>
        (statement is StructuredStatement.Semantic semantic
            && semantic.Statement is not SemanticStatement.Branch
            && semantic.Statement is not SemanticStatement.ConditionalBranch)
            || IsMethodExit(statement);

    /// <summary>循环体里有没有"离开循环"的手段（break / goto / return / throw）。</summary>
    private static bool HasExit(StructuredStatement statement) =>
        statement switch
        {
            StructuredStatement.Break or StructuredStatement.Goto => true,
            StructuredStatement.Semantic semantic
                when semantic.Statement is SemanticStatement.Return or SemanticStatement.Throw => true,
            StructuredStatement.Block block => block.Statements.Any(HasExit),
            StructuredStatement.If conditional =>
                HasExit(conditional.Then)
                || (conditional.Else is { } otherwise && HasExit(otherwise)),
            StructuredStatement.While loop => HasExit(loop.Body),
            StructuredStatement.DoWhile loop => HasExit(loop.Body),
            StructuredStatement.For loop => HasExit(loop.Body),
            StructuredStatement.ForEach loop => HasExit(loop.Body),
            StructuredStatement.Using resource => HasExit(resource.Body),
            StructuredStatement.Switch selection =>
                selection.Cases.Any(item => HasExit(item.Body))
                || (selection.Default is { } fallback && HasExit(fallback)),
            StructuredStatement.Try guarded => HasExit(guarded.Body) || HasExit(guarded.Handler),
            _ => false
        };

    /// <summary>
    /// 本区域的入口是否来自一个**条件块**（它体内有 `goto 本区域`，另一臂去别处）。
    ///
    /// 是的话，这个循环的"每轮重判条件"就落在那块上：收成 `while (true)` 会把重判丢掉，
    /// 语义从"每轮判条件"退化成"只判首轮"。判据只看标签/条件/目标，纯结构性，
    /// 与脚本、类型名、Unity 版本无关。
    /// </summary>
    private static bool HasEnteringConditionPair(
        IReadOnlyList<StructuredStatement> statements,
        int labelIndex,
        string header)
    {
        // 标签前 8 条内找条件块：它必须带 goto header。
        for (var index = Math.Max(0, labelIndex - 8); index < labelIndex; index++)
        {
            if (statements[index] is StructuredStatement.Label
                {
                    Name: var conditionLabel
                }
                && index + 1 < labelIndex
                && statements[index + 1] is StructuredStatement.If conditional
                && (ContainsGoto(conditional.Then, header)
                    || (conditional.Else is { } otherwise && ContainsGoto(otherwise, header))))
            {
                _ = conditionLabel;
                return true;
            }
        }

        return false;
    }

    /// <summary>
    /// 区域里**只有内部跳转、没有任何离开区域的手段**（没有指向区域外标签的 goto，
    /// 也没有 break/return/throw）——但确实有 goto。
    ///
    /// 这是"循环出口判定被留在外面"的形态：实测 `B4: if (len &lt; 1) goto B25 else goto B19;
    /// B19: num = 0; goto B24; B24: body; goto B37; B37: num++; goto B24;`——B24..B37 这一段
    /// 内部怎么跳都在段里，出口（B25）只在段外那个条件块上；收成 `while (true)` 就让
    /// "每轮重判条件"消失了。真正的 `while (true) { a(); b(); }`（无 goto）不受影响。
    /// 判据只看标签/跳转目标，与脚本、类型名、Unity 版本无关。
    /// </summary>
    private static bool MovesOnlyWithinRegion(
        IReadOnlyList<StructuredStatement> region,
        string header)
    {
        var labels = new HashSet<string>(StringComparer.Ordinal);
        foreach (var statement in region)
        {
            CollectLabels(statement, labels);
        }

        var moves = false;
        foreach (var statement in region)
        {
            if (HasExternalTransfer(statement, labels))
            {
                return false;
            }

            if (ContainsGotoAnywhere(statement))
            {
                moves = true;
            }
        }

        _ = header;
        return moves;
    }

    private static void CollectLabels(StructuredStatement statement, HashSet<string> labels)
    {
        switch (statement)
        {
            case StructuredStatement.Label label:
                labels.Add(label.Name);
                break;
            case StructuredStatement.Block block:
                foreach (var item in block.Statements)
                {
                    CollectLabels(item, labels);
                }

                break;
            case StructuredStatement.If conditional:
                CollectLabels(conditional.Then, labels);
                if (conditional.Else is { } otherwise)
                {
                    CollectLabels(otherwise, labels);
                }

                break;
            case StructuredStatement.While loop:
                CollectLabels(loop.Body, labels);
                break;
            case StructuredStatement.DoWhile loop:
                CollectLabels(loop.Body, labels);
                break;
            case StructuredStatement.For loop:
                CollectLabels(loop.Body, labels);
                break;
            case StructuredStatement.Try guarded:
                CollectLabels(guarded.Body, labels);
                CollectLabels(guarded.Handler, labels);
                break;
        }
    }

    private static bool ContainsGotoAnywhere(StructuredStatement statement) =>
        statement switch
        {
            StructuredStatement.Goto => true,
            StructuredStatement.Block block => block.Statements.Any(ContainsGotoAnywhere),
            StructuredStatement.If conditional =>
                ContainsGotoAnywhere(conditional.Then)
                || (conditional.Else is { } otherwise && ContainsGotoAnywhere(otherwise)),
            StructuredStatement.While loop => ContainsGotoAnywhere(loop.Body),
            StructuredStatement.DoWhile loop => ContainsGotoAnywhere(loop.Body),
            StructuredStatement.For loop => ContainsGotoAnywhere(loop.Body),
            StructuredStatement.Try guarded =>
                ContainsGotoAnywhere(guarded.Body) || ContainsGotoAnywhere(guarded.Handler),
            _ => false
        };

    /// <summary>区域里有没有"离开区域"的手段：指向区域外标签的 goto / break / return / throw。</summary>
    private static bool HasExternalTransfer(
        StructuredStatement statement,
        HashSet<string> regionLabels) =>
        statement switch
        {
            StructuredStatement.Goto jump => !regionLabels.Contains(jump.TargetLabel),
            StructuredStatement.Break => true,
            StructuredStatement.Semantic semantic
                when semantic.Statement is SemanticStatement.Return or SemanticStatement.Throw => true,
            StructuredStatement.Block block =>
                block.Statements.Any(item => HasExternalTransfer(item, regionLabels)),
            StructuredStatement.If conditional =>
                HasExternalTransfer(conditional.Then, regionLabels)
                || (conditional.Else is { } otherwise
                    && HasExternalTransfer(otherwise, regionLabels)),
            StructuredStatement.While loop => HasExternalTransfer(loop.Body, regionLabels),
            StructuredStatement.DoWhile loop => HasExternalTransfer(loop.Body, regionLabels),
            StructuredStatement.For loop => HasExternalTransfer(loop.Body, regionLabels),
            StructuredStatement.Try guarded =>
                HasExternalTransfer(guarded.Body, regionLabels)
                || HasExternalTransfer(guarded.Handler, regionLabels),
            _ => false
        };

    /// <summary>诊断：打印被恢复的区域（标签与跳跃目标），看"外部转移"到底是哪一条。</summary>
    private static bool TraceRegion(
        IReadOnlyList<StructuredStatement> region,
        string header)
    {
        if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_STRUCTURE") != "1")
        {
            return false;
        }

        var labels = new HashSet<string>(StringComparer.Ordinal);
        foreach (var statement in region)
        {
            CollectLabels(statement, labels);
        }

        Console.Error.WriteLine(
            $"[selfgoto-region] header={header} count={region.Count} labels=[{string.Join(",", labels)}]");
        for (var index = 0; index < region.Count; index++)
        {
            var text = region[index] switch
            {
                StructuredStatement.Label label => $"Label {label.Name}",
                StructuredStatement.Goto jump => $"Goto {jump.TargetLabel}"
                    + (labels.Contains(jump.TargetLabel) ? "(内部)" : "(外部!)"),
                StructuredStatement.Semantic => "Semantic",
                var other => other.GetType().Name
            };
            Console.Error.WriteLine($"    [{index}] {text}");
        }

        return false;
    }

    /// <summary>诊断（IL2CPP_TRACE_STRUCTURE=1）：打印标签前 10 条语句的形状。</summary>
    private static bool TracePair(
        IReadOnlyList<StructuredStatement> statements,
        int labelIndex,
        string header)
    {
        if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_STRUCTURE") != "1")
        {
            return false;
        }

        Console.Error.WriteLine($"[selfgoto-pair] header={header} labelIndex={labelIndex}/{statements.Count}");
        for (var index = Math.Max(0, labelIndex - 10); index < labelIndex; index++)
        {
            var text = statements[index] switch
            {
                StructuredStatement.Label label => $"Label {label.Name}",
                StructuredStatement.If conditional =>
                    $"If({DescribeScalar(conditional.Condition)} …goto:{DescribeGotos(conditional)})",
                StructuredStatement.Goto jump => $"Goto {jump.TargetLabel}",
                StructuredStatement.Semantic semantic => "Semantic",
                var other => other.GetType().Name
            };
            Console.Error.WriteLine($"    [{index}] {text}");
        }

        return false;
    }

    private static string DescribeScalar(SemanticExpression expression) =>
        expression is SemanticExpression.Binary binary ? $"{binary.Operator}" : expression.GetType().Name;

    private static string DescribeGotos(StructuredStatement.If conditional) =>
        $"{DescribeGotos(conditional.Then)}/{DescribeGotos(conditional.Else)}";

    private static string DescribeGotos(StructuredStatement statement) =>
        statement switch
        {
            StructuredStatement.Goto jump => jump.TargetLabel,
            StructuredStatement.Block block => string.Join(",", block.Statements.Select(DescribeGotos)),
            StructuredStatement.If conditional => $"{DescribeGotos(conditional.Then)}|{DescribeGotos(conditional.Else)}",
            _ => "-"
        };

    private static bool ContainsGoto(StructuredStatement statement, string target) =>
        statement switch
        {
            StructuredStatement.Goto jump => jump.TargetLabel == target,
            StructuredStatement.Block block => block.Statements.Any(item => ContainsGoto(item, target)),
            StructuredStatement.If conditional =>
                ContainsGoto(conditional.Then, target)
                || (conditional.Else is { } otherwise && ContainsGoto(otherwise, target)),
            _ => false
        };

    /// <summary>
    /// 在**原始**语句表上找出"循环出口留在区域外"的标签：从标签到它的回边之间，
    /// 只有内部跳转、没有任何指向区域外的转移（也没 break/return/throw）。
    /// </summary>
    private static HashSet<string> UnclosedHeaders(IReadOnlyList<StructuredStatement> statements)
    {
        var result = new HashSet<string>(StringComparer.Ordinal);
        for (var labelIndex = 0; labelIndex < statements.Count; labelIndex++)
        {
            if (statements[labelIndex] is not StructuredStatement.Label header
                || !TryFindBackEdge(statements, labelIndex, header.Name, out var gotoIndex))
            {
                continue;
            }

            var body = statements
                .Skip(labelIndex + 1)
                .Take(gotoIndex - labelIndex - 1)
                .ToList();
            var labels = new HashSet<string>(StringComparer.Ordinal);
            foreach (var statement in body)
            {
                CollectLabels(statement, labels);
            }

            var moves = false;
            var escapes = false;
            foreach (var statement in body)
            {
                if (HasExternalTransfer(statement, labels))
                {
                    escapes = true;
                    break;
                }

                if (ContainsGotoAnywhere(statement))
                {
                    moves = true;
                }
            }

            // 内部有跳转、却一步都出不去：出口在区域外，不能收成 while (true)。
            if (moves && !escapes)
            {
                result.Add(header.Name);
            }
        }

        return result;
    }

    private static bool TryFindBackEdge(
        IReadOnlyList<StructuredStatement> statements,
        int labelIndex,
        string header,
        out int gotoIndex)
    {
        gotoIndex = -1;
        for (var index = labelIndex + 1; index < statements.Count; index++)
        {
            if (statements[index] is StructuredStatement.Label)
            {
                return false;
            }

            if (statements[index] is StructuredStatement.Goto jump
                && jump.TargetLabel == header)
            {
                gotoIndex = index;
                return index > labelIndex + 1;
            }
        }

        return false;
    }

    private static bool TryBuildWhile(
        IReadOnlyList<StructuredStatement> body,
        EvidenceSet evidence,
        out ImmutableArray<StructuredStatement> replacement)
    {
        replacement = [];
        if (body.Count is 0 or > 24 || body.Any(ContainsDisallowed))
        {
            return false;
        }

        var tails = new List<ImmutableArray<StructuredStatement>>();
        if (!TryCollectContinueTails(body, tails))
        {
            return false;
        }

        if (tails.Count == 0)
        {
            replacement = [WhileTrue(StructuredStatementFactory.Block(body), evidence)];
            return true;
        }

        var shared = tails[0];
        if (shared.Length is 0 or > 16
            || tails.Any(tail => !SameTail(tail, shared)))
        {
            return false;
        }

        var rewritten = body.ToList();
        if (!TryReplaceContinueTails(rewritten, shared, evidence)
            || CountBreaks(rewritten) < tails.Count)
        {
            return false;
        }

        var loop = StructuredStatementFactory.Block(rewritten);
        if (StructuredContinuation.AlwaysTransfers(loop))
        {
            return false;
        }

        replacement =
        [
            WhileTrue(loop, evidence),
            .. shared
        ];
        return true;
    }

    private static bool TryCollectContinueTails(
        IReadOnlyList<StructuredStatement> statements,
        List<ImmutableArray<StructuredStatement>> tails)
    {
        for (var index = 0; index < statements.Count; index++)
        {
            var statement = statements[index];
            if (StructuredContinuation.IsInvisible(statement))
            {
                continue;
            }

            if (statement is StructuredStatement.Continue)
            {
                tails.Add(statements.Take(index + 1).ToImmutableArray());
                return true;
            }

            if (statement is StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Return or SemanticStatement.Throw
                })
            {
                return true;
            }

            if (statement is StructuredStatement.If conditional)
            {
                if (!TryCollectContinueTails(conditional.Then.Statements, tails)
                    || conditional.Else is { } otherwise
                    && !TryCollectContinueTails(otherwise.Statements, tails))
                {
                    return false;
                }

                if (StructuredContinuation.AlwaysTransfers(conditional))
                {
                    return true;
                }

                continue;
            }

            if (statement is StructuredStatement.Block inner)
            {
                if (!TryCollectContinueTails(inner.Statements, tails))
                {
                    return false;
                }

                if (StructuredContinuation.AlwaysTransfers(inner))
                {
                    return true;
                }
            }
        }

        return true;
    }

    private static bool TryReplaceContinueTails(
        List<StructuredStatement> statements,
        ImmutableArray<StructuredStatement> tail,
        EvidenceSet evidence)
    {
        var changed = false;
        for (var index = 0; index < statements.Count; index++)
        {
            switch (statements[index])
            {
                case StructuredStatement.If conditional:
                {
                    var then = conditional.Then.Statements.ToList();
                    var thenChanged = TryReplaceContinueTails(then, tail, evidence);
                    StructuredStatement.Block? otherwise = conditional.Else;
                    var elseChanged = false;
                    if (conditional.Else is { } elseBlock)
                    {
                        var elseStatements = elseBlock.Statements.ToList();
                        elseChanged = TryReplaceContinueTails(elseStatements, tail, evidence);
                        otherwise = StructuredStatementFactory.Block(elseStatements);
                    }

                    if (thenChanged || elseChanged)
                    {
                        statements[index] = conditional with
                        {
                            Then = StructuredStatementFactory.Block(then),
                            Else = otherwise
                        };
                        changed = true;
                    }

                    break;
                }
                case StructuredStatement.Block inner:
                {
                    var nested = inner.Statements.ToList();
                    if (TryReplaceContinueTails(nested, tail, evidence))
                    {
                        statements[index] = StructuredStatementFactory.Block(nested);
                        changed = true;
                    }

                    break;
                }
            }
        }

        if (statements.Count >= tail.Length
            && StructuredEquality.IsSuffix(tail, statements))
        {
            statements.RemoveRange(statements.Count - tail.Length, tail.Length);
            statements.Add(new StructuredStatement.Break(evidence));
            return true;
        }

        return changed;
    }

    private static StructuredStatement ExpandGotos(
        StructuredStatement statement,
        string header,
        ImmutableArray<StructuredStatement> replacement) =>
        statement switch
        {
            StructuredStatement.Goto jump when jump.TargetLabel == header =>
                replacement.Length == 1
                    ? replacement[0]
                    : StructuredStatementFactory.Block(replacement),
            StructuredStatement.Block inner =>
                StructuredStatementFactory.Block(
                    inner.Statements.Select(item => ExpandGotos(item, header, replacement))),
            StructuredStatement.If conditional => conditional with
            {
                Then = ExpandBlock(conditional.Then, header, replacement),
                Else = conditional.Else is { } otherwise
                    ? ExpandBlock(otherwise, header, replacement)
                    : null
            },
            StructuredStatement.While loop =>
                loop with
                {
                    Body = ExpandBlock(loop.Body, header, replacement)
                },
            StructuredStatement.DoWhile loop =>
                loop with
                {
                    Body = ExpandBlock(loop.Body, header, replacement)
                },
            StructuredStatement.For loop =>
                loop with
                {
                    Body = ExpandBlock(loop.Body, header, replacement)
                },
            StructuredStatement.ForEach loop =>
                loop with
                {
                    Body = ExpandBlock(loop.Body, header, replacement)
                },
            StructuredStatement.Using resource =>
                resource with
                {
                    Body = ExpandBlock(resource.Body, header, replacement)
                },
            StructuredStatement.Switch selection => selection with
            {
                Cases = selection.Cases
                    .Select(item => item with
                    {
                        Body = ExpandBlock(item.Body, header, replacement)
                    })
                    .ToImmutableArray(),
                Default = ExpandBlock(selection.Default, header, replacement)
            },
            StructuredStatement.Try guarded => guarded with
            {
                Body = ExpandBlock(guarded.Body, header, replacement),
                Handler = ExpandBlock(guarded.Handler, header, replacement)
            },
            _ => statement
        };

    private static StructuredStatement.Block ExpandBlock(
        StructuredStatement.Block block,
        string header,
        ImmutableArray<StructuredStatement> replacement) =>
        StructuredStatementFactory.Block(
            block.Statements.Select(item => ExpandGotos(item, header, replacement)));

    private static bool OnlyReachedByGoto(
        IReadOnlyList<StructuredStatement> statements,
        int labelIndex)
    {
        for (var previous = labelIndex - 1; previous >= 0; previous--)
        {
            if (statements[previous] is StructuredStatement.Label
                || StructuredContinuation.IsInvisible(statements[previous]))
            {
                continue;
            }

            return StructuredContinuation.AlwaysTransfers(statements[previous]);
        }

        return false;
    }

    private static bool ContainsDisallowed(StructuredStatement statement) =>
        statement switch
        {
            StructuredStatement.Label
                or StructuredStatement.Goto
                or StructuredStatement.Switch
                or StructuredStatement.For
                or StructuredStatement.While
                or StructuredStatement.DoWhile
                or StructuredStatement.ForEach
                or StructuredStatement.Using
                or StructuredStatement.Try => true,
            StructuredStatement.If conditional =>
                ContainsDisallowed(conditional.Then)
                || conditional.Else is { } otherwise && ContainsDisallowed(otherwise),
            StructuredStatement.Block block => block.Statements.Any(ContainsDisallowed),
            _ => false
        };

    private static bool SameTail(
        ImmutableArray<StructuredStatement> left,
        ImmutableArray<StructuredStatement> right)
    {
        if (left.Length != right.Length)
        {
            return false;
        }

        for (var index = 0; index < left.Length; index++)
        {
            if (!StructuredEquality.SameStatement(left[index], right[index]))
            {
                return false;
            }
        }

        return true;
    }

    private static int CountBreaks(IEnumerable<StructuredStatement> statements) =>
        statements.Sum(CountBreaks);

    private static int CountBreaks(StructuredStatement statement) =>
        statement switch
        {
            StructuredStatement.Break => 1,
            StructuredStatement.If conditional =>
                CountBreaks(conditional.Then)
                + (conditional.Else is { } otherwise ? CountBreaks(otherwise) : 0),
            StructuredStatement.Block block => CountBreaks(block.Statements),
            _ => 0
        };

    /// <summary>
    /// 列表级 <c>goto L</c> 已经是回边。体里还可以有跳回 L 的 goto，
    /// 以及已经收好的内层循环。那些 goto 变成 continue。
    /// 体里若有属于外层的 continue/break、别的标签或跳走的 goto，不包。
    /// </summary>
    private static bool TryBuildHeaderCycle(
        IReadOnlyList<StructuredStatement> body,
        string header,
        EvidenceSet evidence,
        out ImmutableArray<StructuredStatement> replacement)
    {
        replacement = [];
        if (body.Count is 0 or > MaximumHeaderCycleStatements)
        {
            return false;
        }

        var hasHeaderGoto = body.Any(statement => TargetsHeader(statement, header));
        var hasNestedLoop = body.Any(IsNestedLoop);
        if (!hasHeaderGoto && !hasNestedLoop && body.Count <= 24)
        {
            return false;
        }

        if (body.Any(statement => RejectsHeaderCycle(statement, header)))
        {
            return false;
        }

        if (!hasHeaderGoto
            && StructuredContinuation.AlwaysTransfers(StructuredStatementFactory.Block(body)))
        {
            return false;
        }

        var rewritten = body
            .Select(statement => RewriteHeaderGoto(statement, header))
            .ToList();
        replacement = [WhileTrue(StructuredStatementFactory.Block(rewritten), evidence)];
        return true;
    }

    private static bool IsNestedLoop(StructuredStatement statement) =>
        statement switch
        {
            StructuredStatement.While
                or StructuredStatement.DoWhile
                or StructuredStatement.For => true,
            StructuredStatement.Block block => block.Statements.Any(IsNestedLoop),
            StructuredStatement.If conditional =>
                IsNestedLoop(conditional.Then)
                || conditional.Else is { } otherwise && IsNestedLoop(otherwise),
            _ => false
        };

    private static bool TargetsHeader(StructuredStatement statement, string header)
    {
        var targets = new HashSet<string>(StringComparer.Ordinal);
        CollectTargets(statement, targets);
        return targets.Contains(header);
    }

    private static bool RejectsHeaderCycle(StructuredStatement statement, string header) =>
        statement switch
        {
            StructuredStatement.Label
                or StructuredStatement.Switch
                or StructuredStatement.Try
                or StructuredStatement.Using
                or StructuredStatement.ForEach
                or StructuredStatement.Break
                or StructuredStatement.Continue => true,
            StructuredStatement.Goto jump => jump.TargetLabel != header,
            StructuredStatement.While
                or StructuredStatement.DoWhile
                or StructuredStatement.For => TargetsHeader(statement, header),
            StructuredStatement.If conditional =>
                RejectsHeaderCycle(conditional.Then, header)
                || conditional.Else is { } otherwise && RejectsHeaderCycle(otherwise, header),
            StructuredStatement.Block block =>
                block.Statements.Any(item => RejectsHeaderCycle(item, header)),
            _ => false
        };

    private static StructuredStatement RewriteHeaderGoto(
        StructuredStatement statement,
        string header) =>
        statement switch
        {
            StructuredStatement.Goto jump when jump.TargetLabel == header =>
                new StructuredStatement.Continue(jump.Evidence),
            StructuredStatement.If conditional => conditional with
            {
                Then = RewriteHeaderBlock(conditional.Then, header),
                Else = conditional.Else is { } otherwise
                    ? RewriteHeaderBlock(otherwise, header)
                    : null
            },
            StructuredStatement.Block block => RewriteHeaderBlock(block, header),
            _ => statement
        };

    private static StructuredStatement.Block RewriteHeaderBlock(
        StructuredStatement.Block block,
        string header) =>
        StructuredStatementFactory.Block(
            block.Statements.Select(item => RewriteHeaderGoto(item, header)));

    private static void CollectTargets(StructuredStatement statement, ISet<string> targets)
    {
        switch (statement)
        {
            case StructuredStatement.Goto jump:
                targets.Add(jump.TargetLabel);
                break;
            case StructuredStatement.Block block:
                foreach (var item in block.Statements)
                {
                    CollectTargets(item, targets);
                }

                break;
            case StructuredStatement.If conditional:
                CollectTargets(conditional.Then, targets);
                if (conditional.Else is { } otherwise)
                {
                    CollectTargets(otherwise, targets);
                }

                break;
            case StructuredStatement.While loop:
                CollectTargets(loop.Body, targets);
                break;
            case StructuredStatement.DoWhile loop:
                CollectTargets(loop.Body, targets);
                break;
            case StructuredStatement.For loop:
                CollectTargets(loop.Body, targets);
                break;
        }
    }

    private static StructuredStatement.While WhileTrue(
        StructuredStatement.Block body,
        EvidenceSet evidence) =>
        new(
            new SemanticExpression.Constant(
                true,
                new TypeConstraint.Integer(1, Signedness.Unsigned, evidence),
                evidence),
            body,
            evidence);
}
