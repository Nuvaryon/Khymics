using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 归约失败后的 counted for：<c>L: 体; i = i+1 / t+1; if (i &lt; n) goto L</c>。
/// il2cpp（2020–6000）把源码 <c>for (i = 0; i &lt; Length; i++)</c> 编成入口
/// 守卫 + 体末步进 + 回边；切边超时或循环里夹 try 时整方法摊成 goto。
/// 按标签图收回 for，不绑脚本、类型名或 Unity 版本。
///
/// switch 臂常被铺在 latch 后面、甚至包住循环的 if 后面。那些尾巴只跳回
/// 步进标签，一并收进循环体，<c>goto latch</c> 改成 continue。
/// 循环出口 <c>return</c> 有时夹在 latch 和这些臂之间；出口必须留在 for
/// 外面，否则 SharedGotoTail 会把 return 后的 goto 当死代码抄走再删标签体。
/// 后面紧挨的独立循环不能算同一圈：它们自己也是闭集，吞进去会无限套 for。
/// 步进和回边 if 之间如果还有循环体（先 <c>i++</c> 再写 <c>a[i]</c>），
/// 不能收成头测试的 for，否则第一圈用的是步进前的值。那种按
/// <c>do { … } while (cond)</c> 收回，条件和体的顺序跟 ARM64 回边一致，
/// 不绑脚本或 Unity 版本。
/// </summary>
public sealed class StructuredGotoLatchLoopPass : IControlFlowRewrite
{
    public StructuredStatement.Block Rewrite(
        StructuredStatement.Block body,
        StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        var run = new StructuredGotoLatchLoopPass { readLocals = ReadLocals(body) };
        return run.Recover(RewriteNested(body));
    }

    /// <summary>本方法体里被读过的局部（不算整句赋值的目标）。</summary>
    private HashSet<int>? readLocals;

    private static HashSet<int> ReadLocals(StructuredStatement.Block body)
    {
        var mentioned = new Dictionary<int, int>();
        CountMentions(body, mentioned);
        return [.. mentioned.Keys];
    }

    // 局部作为右值 / 条件 / 下标等被读的次数；整句赋值的局部目标不算读（for 的步进目标保守地算）。
    private static void CountMentions(StructuredStatement statement, Dictionary<int, int> mentioned)
    {
        if (statement is StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Assign { Target: SemanticExpression.Local } assign
            })
        {
            CountReads(assign.Value, mentioned);
            return;
        }

        if (statement is StructuredStatement.Semantic other)
        {
            foreach (var node in SemanticExpressionWalk.All(other.Statement))
            {
                if (node is SemanticExpression.Local local)
                {
                    mentioned[local.Id] = mentioned.GetValueOrDefault(local.Id) + 1;
                }
            }

            return;
        }

        var shallow = statement switch
        {
            StructuredStatement.If conditional => [conditional.Condition],
            StructuredStatement.While loop => [loop.Condition],
            StructuredStatement.DoWhile loop => [loop.Condition],
            StructuredStatement.For loop => new[] { loop.Initializer.Value, loop.Condition, loop.Iterator.Value, loop.Initializer.Target, loop.Iterator.Target },
            StructuredStatement.ForEach loop => loop.Item is { } item ? [loop.Collection, item] : [loop.Collection],
            StructuredStatement.Using resource => [resource.Initializer, resource.Resource],
            StructuredStatement.Switch selection => [selection.Selector, .. selection.Cases.SelectMany(item => item.Matches)],
            StructuredStatement.Try { Exception: { } exception } => [exception],
            _ => Array.Empty<SemanticExpression>()
        };
        foreach (var expression in shallow)
        {
            CountReads(expression, mentioned);
        }

        foreach (var (child, _) in JumpScope.Children(statement, default))
        {
            foreach (var item in child.Statements)
            {
                CountMentions(item, mentioned);
            }
        }
    }

    private static void CountReads(SemanticExpression expression, Dictionary<int, int> mentioned)
    {
        foreach (var node in SemanticExpressionWalk.All(expression))
        {
            if (node is SemanticExpression.Local local)
            {
                mentioned[local.Id] = mentioned.GetValueOrDefault(local.Id) + 1;
            }
        }
    }

    /// <summary>
    /// 回边 if 里 goto 头之前的语句都是「目标局部在整个方法里没人读」的局部 / 常量拷贝：
    /// 收成 for 时自然回边上丢掉它们、continue 处提前执行它们都看不出差别。
    /// </summary>
    private bool DeadBackEdgeCopies(ImmutableArray<StructuredStatement> copies) =>
        copies.All(copy => copy is StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local target,
                    Value: SemanticExpression.Local or SemanticExpression.Constant
                }
            }
            && readLocals is { } read
            && !read.Contains(target.Id));

    private static StructuredStatement.Block RewriteNested(StructuredStatement.Block block) =>
        StructuredBlocks.Flatten(
            StructuredStatementFactory.Block(block.Statements.Select(RewriteNested)));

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

    private StructuredStatement.Block Recover(StructuredStatement.Block body) =>
        Recover(body, CountGotos(body));

    private StructuredStatement.Block Recover(
        StructuredStatement.Block body,
        IReadOnlyDictionary<string, int> uses)
    {
        var statements = body.Statements.ToList();
        RecoverList(statements, uses);
        return StructuredStatementFactory.Block(statements);
    }

    private void RecoverList(
        List<StructuredStatement> statements,
        IReadOnlyDictionary<string, int> uses)
    {
        var rounds = 0;
        var limit = Math.Max(8, statements.Count + 4);
        while (TryRecoverOnce(statements, uses))
        {
            if (++rounds >= limit)
            {
                break;
            }

            uses = CountGotos(StructuredStatementFactory.Block(statements));
        }

        for (var index = 0; index < statements.Count; index++)
        {
            statements[index] = RecoverNested(statements[index], uses);
        }
    }

    private StructuredStatement RecoverNested(
        StructuredStatement statement,
        IReadOnlyDictionary<string, int> uses) =>
        statement switch
        {
            StructuredStatement.Block inner => Recover(inner, uses),
            StructuredStatement.If conditional => conditional with
            {
                Then = Recover(conditional.Then, uses),
                Else = conditional.Else is null ? null : Recover(conditional.Else, uses)
            },
            StructuredStatement.While loop => loop with { Body = Recover(loop.Body, uses) },
            StructuredStatement.DoWhile loop => loop with { Body = Recover(loop.Body, uses) },
            StructuredStatement.For loop => loop with { Body = Recover(loop.Body, uses) },
            StructuredStatement.ForEach loop => loop with { Body = Recover(loop.Body, uses) },
            StructuredStatement.Using resource => resource with { Body = Recover(resource.Body, uses) },
            StructuredStatement.Switch selection => selection with
            {
                Cases = selection.Cases
                    .Select(item => item with { Body = Recover(item.Body, uses) })
                    .ToImmutableArray(),
                Default = Recover(selection.Default, uses)
            },
            StructuredStatement.Try guarded => guarded with
            {
                Body = Recover(guarded.Body, uses),
                Handler = Recover(guarded.Handler, uses)
            },
            _ => statement
        };

    private bool TryRecoverOnce(
        List<StructuredStatement> statements,
        IReadOnlyDictionary<string, int> uses)
    {
        if (TryRecoverInList(statements, uses, extraTails: []))
        {
            return true;
        }

        for (var index = 0; index < statements.Count; index++)
        {
            var tails = SiblingTails(statements, index + 1);
            if (tails.Count == 0 || !DetachableTails(statements, index + 1, tails))
            {
                continue;
            }

            if (statements[index] is StructuredStatement.If conditional
                && TryRecoverInContainer(conditional.Then, tails, uses, out var thenBody, out var consumed))
            {
                statements[index] = conditional with { Then = thenBody };
                statements.RemoveRange(index + 1 + LeadingTransfers(statements, index + 1), consumed);
                return true;
            }

            if (statements[index] is StructuredStatement.If { Else: { } otherwise } both
                && TryRecoverInContainer(otherwise, tails, uses, out var elseBody, out consumed))
            {
                statements[index] = both with { Else = elseBody };
                statements.RemoveRange(index + 1 + LeadingTransfers(statements, index + 1), consumed);
                return true;
            }

            if (statements[index] is StructuredStatement.Try guarded
                && TryRecoverInContainer(guarded.Body, tails, uses, out var tryBody, out consumed))
            {
                statements[index] = guarded with { Body = tryBody };
                statements.RemoveRange(index + 1 + LeadingTransfers(statements, index + 1), consumed);
                return true;
            }
        }

        return false;
    }

    private bool TryRecoverInContainer(
        StructuredStatement.Block container,
        IReadOnlyList<StructuredStatement> tails,
        IReadOnlyDictionary<string, int> uses,
        out StructuredStatement.Block recovered,
        out int consumed)
    {
        var statements = container.Statements.ToList();
        statements.AddRange(tails);
        if (!TryRecoverInList(statements, uses, tails))
        {
            recovered = container;
            consumed = 0;
            return false;
        }

        recovered = StructuredStatementFactory.Block(statements);
        consumed = tails.Count;
        return true;
    }

    /// <summary>
    /// 兄弟尾巴搬进容器（if 臂 / try 体）之后，容器正常走完、尾巴自己落出去的去向都变了：
    /// 只有尾巴只能由 goto 进来（容器本身必走跳转，或两者之间隔着必走的跳转）、尾巴最后一句也必走跳转时才能搬。
    /// 否则 if 的假路径 / 循环出口会漏掉本该落进的尾巴，尾巴落出去也会接上那几句跳转。
    /// </summary>
    private static bool DetachableTails(
        IReadOnlyList<StructuredStatement> statements,
        int start,
        IReadOnlyList<StructuredStatement> tails)
    {
        if (LeadingTransfers(statements, start) == 0
            && !StructuredContinuation.AlwaysTransfers(statements[start - 1]))
        {
            return false;
        }

        var last = tails[^1];
        return StructuredContinuation.AlwaysTransfers(last)
            || last is StructuredStatement.Semantic semantic && SyntheticNoreturn.IsTerminator(semantic.Statement);
    }

    private static int LeadingTransfers(IReadOnlyList<StructuredStatement> statements, int start)
    {
        var count = 0;
        while (start + count < statements.Count
            && statements[start + count] is not StructuredStatement.Label
            && StructuredContinuation.AlwaysTransfers(statements[start + count]))
        {
            count++;
        }

        return count;
    }

    private static List<StructuredStatement> SiblingTails(
        IReadOnlyList<StructuredStatement> statements,
        int start)
    {
        var index = start + LeadingTransfers(statements, start);
        return index >= statements.Count ? [] : statements.Skip(index).ToList();
    }

    private bool TryRecoverInList(
        List<StructuredStatement> statements,
        IReadOnlyDictionary<string, int> uses,
        IReadOnlyList<StructuredStatement> extraTails)
    {
        for (var headerIndex = 0; headerIndex < statements.Count; headerIndex++)
        {
            if (statements[headerIndex] is not StructuredStatement.Label header
                || !TryFindLatch(statements, headerIndex, header.Name, out var latch)
                || !TryEmitLoop(
                    statements,
                    headerIndex,
                    header,
                    latch,
                    uses,
                    extraTails,
                    out var count,
                    out var emitted))
            {
                continue;
            }

            statements.RemoveRange(headerIndex, count);
            statements.InsertRange(headerIndex, emitted);
            return true;
        }

        return false;
    }

    private sealed record Latch(
        int IfIndex,
        int RangeStart,
        int StepIndex,
        string? Label,
        SemanticStatement.Assign Step,
        SemanticExpression.Local Iterator,
        SemanticExpression Condition,
        ImmutableArray<StructuredStatement> BackEdgeCopies,
        EvidenceSet Evidence);

    private static bool TryFindLatch(
        IReadOnlyList<StructuredStatement> statements,
        int headerIndex,
        string header,
        out Latch latch)
    {
        latch = null!;
        Latch? found = null;
        for (var index = headerIndex + 1; index < statements.Count; index++)
        {
            if (statements[index] is not StructuredStatement.If guard
                || TrailingGoto(guard.Then) is not { } skip
                || skip.Label != header
                || !TryStepBefore(
                    statements,
                    index,
                    header,
                    guard.Condition,
                    out var stepIndex,
                    out var step,
                    out var iterator))
            {
                continue;
            }

            var rangeStart = stepIndex;
            string? label = null;
            if (stepIndex > 0 && statements[stepIndex - 1] is StructuredStatement.Label named)
            {
                label = named.Name;
                rangeStart = stepIndex - 1;
            }

            found = new Latch(
                index,
                rangeStart,
                stepIndex,
                label,
                step,
                iterator,
                guard.Condition,
                skip.Prefix.Statements,
                guard.Evidence.Union(step.Evidence));
        }

        if (found is null)
        {
            return false;
        }

        latch = found;
        return true;
    }

    private bool TryEmitLoop(
        IReadOnlyList<StructuredStatement> statements,
        int headerIndex,
        StructuredStatement.Label header,
        Latch latch,
        IReadOnlyDictionary<string, int> uses,
        IReadOnlyList<StructuredStatement> extraTails,
        out int count,
        out List<StructuredStatement> emitted)
    {
        count = 0;
        emitted = [];
        if (HasRealGap(statements, latch))
        {
            return TryEmitGapDoWhile(
                statements,
                headerIndex,
                header,
                latch,
                uses,
                extraTails,
                out count,
                out emitted);
        }

        var body = statements
            .Skip(headerIndex + 1)
            .Take(latch.RangeStart - headerIndex - 1)
            .ToList();
        var post = statements.Skip(latch.IfIndex + 1).ToList();
        var cluster = new HashSet<string>(StringComparer.Ordinal) { header.Name };
        if (latch.Label is { })
        {
            cluster.Add(latch.Label);
        }

        // 只认循环体里已经发出的标签。把整个方法的标签都算进圈，
        // 尾巴里跳到尚未发出的块时 TailsBelongToLoop 会整段拒绝，
        // 已发出的 switch 臂也被扔到 for 外面。
        AddLabels(body, cluster);
        var preHeader = new HashSet<string>(StringComparer.Ordinal);
        AddLabels(statements.Take(headerIndex), preHeader);
        var (tails, remainder) = SplitLoopTails(post, cluster, preHeader);
        if (!LatchUsesCovered(latch.Label, body, tails, uses)
            || RemainderStealsSiblingTails(remainder, extraTails))
        {
            return false;
        }

        // 体里属于外层循环 / switch 的 break / continue 包进新 for 就改跳 for 了。
        // 内层循环里的 goto latch 改成 continue 会绑到内层循环；那种情况都不收。
        // 回边 if 里 goto 头之前的语句（外层头抄过来的内层计数器复位之类）在 for 的自然回边上
        // 没处放，收成 for 就丢了；除非它们是没人读的死拷贝，否则不收。
        var loopBody = StructuredStatementFactory.Block([.. body, .. tails]);
        if (!DeadBackEdgeCopies(latch.BackEdgeCopies)
            || FreeJumps.Of(loopBody).Any
            || latch.Label is { } latchLabel
                && JumpScope.GotoSites(loopBody, JumpScope.Root(loopBody), latchLabel)
                    .Any(site => !ReferenceEquals(site.Loop, loopBody)))
        {
            return false;
        }

        var rewritten = RewriteLatchContinues(
            loopBody,
            latch.Label,
            latch.BackEdgeCopies,
            latch.Evidence);
        var initializer = FindInitializer(statements, headerIndex, header.Name, latch.Iterator);
        StructuredStatement loop = new StructuredStatement.For(
            initializer,
            latch.Condition,
            latch.Step,
            rewritten,
            header.Evidence.Union(latch.Evidence));
        var exit = LatchExit(statements[latch.IfIndex]);
        emitted = [header, loop, .. exit, .. remainder];
        count = statements.Count - headerIndex;
        _ = extraTails;
        return true;
    }

    private static bool LatchUsesCovered(
        string? latchLabel,
        IReadOnlyList<StructuredStatement> body,
        IReadOnlyList<StructuredStatement> tails,
        IReadOnlyDictionary<string, int> uses)
    {
        if (latchLabel is null)
        {
            return true;
        }

        var owned = CountGotos(StructuredStatementFactory.Block([.. body, .. tails]));
        var local = owned.GetValueOrDefault(latchLabel);
        var global = uses.GetValueOrDefault(latchLabel);
        return local == global;
    }

    private static (List<StructuredStatement> Tails, List<StructuredStatement> Remainder) SplitLoopTails(
        IReadOnlyList<StructuredStatement> post,
        IReadOnlySet<string> cluster,
        IReadOnlySet<string> preHeader)
    {
        var index = 0;
        while (index < post.Count && IsLoopExit(post[index], preHeader))
        {
            index++;
        }

        var remainder = post.Take(index).ToList();
        var candidate = post.Skip(index).ToList();
        if (candidate.Count == 0 || !TailsBelongToLoop(candidate, cluster, preHeader))
        {
            remainder.AddRange(candidate);
            return ([], remainder);
        }

        var (tails, exits) = PeelEmbeddedExits(candidate, preHeader);
        remainder.AddRange(exits);
        return (tails, remainder);
    }

    /// <summary>
    /// clang / il2cpp（2020–6000）常把剩余 case 铺在「for 走完后的 return」
    /// 后面，再 <c>goto latch</c> 跳回步进。整段都算同一圈，但顶层
    /// <c>return</c>/<c>throw</c> 以及只跳到头标签之前的收尾 if 是循环出口，
    /// 不能跟臂一起塞进 for。
    /// </summary>
    private static (List<StructuredStatement> Tails, List<StructuredStatement> Exits) PeelEmbeddedExits(
        IReadOnlyList<StructuredStatement> candidate,
        IReadOnlySet<string> preHeader)
    {
        var tails = new List<StructuredStatement>();
        var exits = new List<StructuredStatement>();
        var setup = new List<StructuredStatement>();
        foreach (var statement in candidate)
        {
            if (IsLoopExit(statement, preHeader))
            {
                exits.AddRange(setup);
                setup.Clear();
                exits.Add(statement);
                continue;
            }

            if (statement is StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign
                }
                && setup.TrueForAll(item => item is StructuredStatement.Semantic))
            {
                setup.Add(statement);
                continue;
            }

            tails.AddRange(setup);
            setup.Clear();
            tails.Add(statement);
        }

        tails.AddRange(setup);
        return (tails, exits);
    }

    /// <summary>
    /// 回边 if 后面立刻跟着的 return / throw / 跳到头标签之前的汇合，
    /// 是循环出口，不是铺在后面的 switch 臂。
    /// 无标签的 <c>if (c != '}') goto B55</c> 仍是循环体，B55 在头标签之后。
    /// </summary>
    private static bool IsLoopExit(StructuredStatement statement, IReadOnlySet<string> preHeader)
    {
        switch (statement)
        {
            case StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Return or SemanticStatement.Throw
            }:
                return true;
            case StructuredStatement.Goto jump:
                return preHeader.Contains(jump.TargetLabel);
            case StructuredStatement.If conditional:
                var targets = new HashSet<string>(StringComparer.Ordinal);
                CollectGotoTargets(conditional, targets);
                return targets.Count > 0 && targets.IsSubsetOf(preHeader);
            default:
                return false;
        }
    }

    private static bool TailsBelongToLoop(
        IReadOnlyList<StructuredStatement> tails,
        IReadOnlySet<string> cluster,
        IReadOnlySet<string> preHeader)
    {
        var targets = new HashSet<string>(StringComparer.Ordinal);
        CollectGotoTargets(StructuredStatementFactory.Block(tails), targets);
        if (targets.Count == 0)
        {
            return false;
        }

        // 臂与臂之间互跳时目标标签在尾巴里，不在 header/latch。
        // 出口跳到头标签之前的 throw/return 汇合也算同一圈。
        var owned = new HashSet<string>(cluster, StringComparer.Ordinal);
        owned.UnionWith(preHeader);
        AddLabels(tails, owned);
        if (!targets.IsSubsetOf(owned))
        {
            return false;
        }

        // 后面紧挨的独立 counted for / while(true) 自己也是闭集。
        // 只因为标签定义在尾巴里就算同一圈，第一层 for 会把整段方法
        // 吞进去再套一层，RecoverList 无限嵌套（几百字节的方法也能
        // 把进程吃到几十 GB）。必须至少有一条边回到已经发出的循环核
        // （头 / latch / 体）。Parse 那种铺在 latch 后的 switch 臂会
        // goto latch，仍然算同一圈。
        return targets.Overlaps(cluster);
    }

    private static StructuredStatement.Block RewriteLatchContinues(
        StructuredStatement.Block body,
        string? latchLabel,
        ImmutableArray<StructuredStatement> copies,
        EvidenceSet evidence)
    {
        if (latchLabel is null)
        {
            return body;
        }

        var replacement = StructuredStatementFactory.Block(
            [.. copies, new StructuredStatement.Continue(evidence)]);
        return ReplaceGoto(body, latchLabel, replacement);
    }

    /// <summary>
    /// 步进紧挨回边时仍是 counted for。中间夹着直语句时，最近的、
    /// 条件里用到的 <c>i+1</c> / <c>i-n</c> 才是这一圈的步进。
    /// 不跨标签、循环和跳回本头的 goto，避免把上一圈的 <c>i++</c> 认进来。
    /// </summary>
    private static bool TryStepBefore(
        IReadOnlyList<StructuredStatement> statements,
        int ifIndex,
        string header,
        SemanticExpression condition,
        out int stepIndex,
        out SemanticStatement.Assign step,
        out SemanticExpression.Local iterator)
    {
        stepIndex = -1;
        step = null!;
        iterator = null!;
        var index = SkipCopies(statements, ifIndex - 1);
        if (TryReadStep(statements, index, condition, out stepIndex, out step, out iterator))
        {
            return true;
        }

        var skipped = 0;
        while (index >= 0 && skipped < 32)
        {
            if (!IsGapStatement(statements[index], header))
            {
                return false;
            }

            if (!IsBoundReload(statements[index]) && !IsPhiCopy(statements[index]))
            {
                skipped++;
            }

            index = SkipCopies(statements, index - 1);
            if (TryReadStep(statements, index, condition, out stepIndex, out step, out iterator))
            {
                return true;
            }
        }

        return false;
    }

    private static int SkipCopies(IReadOnlyList<StructuredStatement> statements, int index)
    {
        while (index >= 0 && (IsBoundReload(statements[index]) || IsPhiCopy(statements[index])))
        {
            index--;
        }

        return index;
    }

    private static bool TryReadStep(
        IReadOnlyList<StructuredStatement> statements,
        int index,
        SemanticExpression condition,
        out int stepIndex,
        out SemanticStatement.Assign step,
        out SemanticExpression.Local iterator)
    {
        stepIndex = -1;
        step = null!;
        iterator = null!;
        if (index < 0
            || statements[index] is not StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local local
                } assign
            }
            || !IsStep(assign, local.Id)
            || !UsesLocal(condition, local.Id))
        {
            return false;
        }

        stepIndex = index;
        step = assign;
        iterator = local;
        return true;
    }

    private static bool HasRealGap(IReadOnlyList<StructuredStatement> statements, Latch latch)
    {
        for (var index = latch.StepIndex + 1; index < latch.IfIndex; index++)
        {
            if (!IsBoundReload(statements[index]) && !IsPhiCopy(statements[index]))
            {
                return true;
            }
        }

        return false;
    }

    /// <summary>
    /// <c>L: i++; 体; if (cond) goto L</c>。for 会在体之前测 cond，
    /// 这里 cond 在体和步进之后，收成 do-while。
    /// 回边后面还有跳回本圈的尾巴时不收，免得把下一段循环吞进来。
    /// 头标签在循环外还有别的 goto 时留下，那些边仍然落到这一圈。
    /// </summary>
    private static bool TryEmitGapDoWhile(
        IReadOnlyList<StructuredStatement> statements,
        int headerIndex,
        StructuredStatement.Label header,
        Latch latch,
        IReadOnlyDictionary<string, int> uses,
        IReadOnlyList<StructuredStatement> extraTails,
        out int count,
        out List<StructuredStatement> emitted)
    {
        count = 0;
        emitted = [];
        if (latch.Label is { } latchLabel && latchLabel != header.Name)
        {
            return false;
        }

        var body = statements
            .Skip(headerIndex + 1)
            .Take(latch.IfIndex - headerIndex - 1)
            .ToList();
        var post = statements.Skip(latch.IfIndex + 1).ToList();
        var cluster = new HashSet<string>(StringComparer.Ordinal) { header.Name };
        AddLabels(body, cluster);
        var preHeader = new HashSet<string>(StringComparer.Ordinal);
        AddLabels(statements.Take(headerIndex), preHeader);
        var (tails, remainder) = SplitLoopTails(post, cluster, preHeader);
        if (tails.Count != 0
            || RemainderStealsSiblingTails(remainder, extraTails)
            || FreeJumps.Of(body).Any)
        {
            return false;
        }

        if (latch.BackEdgeCopies.Length > 0)
        {
            body.Add(new StructuredStatement.If(
                latch.Condition,
                StructuredStatementFactory.Block(latch.BackEdgeCopies),
                null,
                latch.Evidence));
        }

        var loop = new StructuredStatement.DoWhile(
            StructuredStatementFactory.Block(body),
            latch.Condition,
            header.Evidence.Union(latch.Evidence));
        var exit = LatchExit(statements[latch.IfIndex]);
        var listed = CountGotos(StructuredStatementFactory.Block(statements));
        var known = Math.Max(
            listed.GetValueOrDefault(header.Name),
            uses.GetValueOrDefault(header.Name));
        emitted = known > 1
            ? [header, loop, .. exit, .. remainder]
            : [loop, .. exit, .. remainder];
        count = statements.Count - headerIndex;
        return true;
    }

    /// <summary>
    /// 容器恢复会把 if 后面的兄弟整段接进来。收成 do-while 之后这些兄弟
    /// 若还在 remainder 里，外层会把它们从原处删掉，独立的下一段就被吞进
    /// 当前分支。那种留给原列表上的下一轮。
    /// </summary>
    private static bool RemainderStealsSiblingTails(
        IReadOnlyList<StructuredStatement> remainder,
        IReadOnlyList<StructuredStatement> extraTails) =>
        extraTails.Count > 0
        && remainder.Any(statement =>
            extraTails.Any(tail => ReferenceEquals(statement, tail)));

    private static bool IsGapStatement(StructuredStatement statement, string header)
    {
        if (statement is not (
            StructuredStatement.Semantic
            or StructuredStatement.If
            or StructuredStatement.Block))
        {
            return false;
        }

        return !ContainsGoto(statement, header) && !ContainsOuterTransfer(statement);
    }

    private static bool ContainsGoto(StructuredStatement statement, string label)
    {
        var targets = new HashSet<string>(StringComparer.Ordinal);
        CollectGotoTargets(statement, targets);
        return targets.Contains(label);
    }

    private static bool ContainsOuterTransfer(StructuredStatement statement) =>
        statement switch
        {
            StructuredStatement.Break or StructuredStatement.Continue => true,
            StructuredStatement.If conditional =>
                ContainsOuterTransfer(conditional.Then)
                || conditional.Else is { } otherwise && ContainsOuterTransfer(otherwise),
            StructuredStatement.Block block => block.Statements.Any(ContainsOuterTransfer),
            _ => false
        };

    private static bool IsBoundReload(StructuredStatement statement) =>
        statement is StructuredStatement.Semantic
        {
            Statement: SemanticStatement.Assign { Value: var value }
        }
        && IsPureBound(value);

    private static bool IsPhiCopy(StructuredStatement statement) =>
        statement is StructuredStatement.Semantic
        {
            Statement: SemanticStatement.Assign
            {
                Target: SemanticExpression.Local,
                Value: var value
            }
        }
        && Peel(value) is SemanticExpression.Local;

    private static bool IsPureBound(SemanticExpression expression)
    {
        expression = Peel(expression);
        if (expression is SemanticExpression.Call call
            && IsLengthOrCountName(call.DisplayName)
            && call.Arguments.Length <= 1
            && (call.Receiver is null || IsPureBoundOperand(call.Receiver))
            && call.Arguments.All(IsPureBoundOperand))
        {
            return true;
        }

        return expression is SemanticExpression.Field
            {
                Key.Name: "Length" or "Count" or "_size" or "m_stringLength"
            } field
            && (field.Receiver is null || IsPureBoundOperand(field.Receiver));
    }

    private static bool IsPureBoundOperand(SemanticExpression expression)
    {
        expression = Peel(expression);
        return expression is SemanticExpression.Local
            or SemanticExpression.Parameter
            or SemanticExpression.Field
            || IsPureBound(expression);
    }

    private static bool IsLengthOrCountName(string name) =>
        name is "get_Count" or "get_Length" or "Count" or "Length"
        || name.EndsWith("get_Length", StringComparison.Ordinal)
        || name.EndsWith("get_Count", StringComparison.Ordinal);

    private static IReadOnlyList<StructuredStatement> LatchExit(StructuredStatement statement) =>
        statement is StructuredStatement.If { Else: { } otherwise }
            ? otherwise.Statements
            : [];

    private static bool IsStep(SemanticStatement.Assign assign, int localId)
    {
        if (Peel(assign.Value) is not SemanticExpression.Binary { Operator: "+" or "-" or "add" or "sub" } binary)
        {
            return false;
        }

        var left = Peel(binary.Left);
        var right = Peel(binary.Right);
        if (binary.Operator is "-" or "sub")
        {
            return left is SemanticExpression.Local minuend
                && minuend.Id == localId
                && right is SemanticExpression.Constant;
        }

        return left is SemanticExpression.Local && IsOne(right)
            || right is SemanticExpression.Local && IsOne(left);
    }

    private static bool IsOne(SemanticExpression expression) =>
        SemanticConstants.TryInt64(Peel(expression), out var value) && value == 1;

    private static SemanticExpression Peel(SemanticExpression expression)
    {
        while (expression is SemanticExpression.Unary unary)
        {
            expression = unary.Operand;
        }

        return expression;
    }

    private static SemanticStatement.Assign FindInitializer(
        IReadOnlyList<StructuredStatement> statements,
        int headerIndex,
        string header,
        SemanticExpression.Local iterator)
    {
        for (var index = headerIndex - 1; index >= 0; index--)
        {
            if (TryAssignTo(statements[index], iterator.Id, out var assign))
            {
                return assign;
            }

            if (statements[index] is StructuredStatement.If { Then: var then }
                && ContainsGoto(then, header)
                && TryAssignTo(then, iterator.Id, out assign))
            {
                return assign;
            }

            if (statements[index] is StructuredStatement.Label)
            {
                break;
            }
        }

        return new SemanticStatement.Assign(iterator, iterator, iterator.Evidence);
    }

    private static bool TryAssignTo(
        StructuredStatement statement,
        int localId,
        out SemanticStatement.Assign assign)
    {
        assign = null!;
        switch (statement)
        {
            case StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local target
                } found
            } when target.Id == localId:
                assign = found;
                return true;
            case StructuredStatement.Block block:
                for (var index = block.Statements.Length - 1; index >= 0; index--)
                {
                    if (TryAssignTo(block.Statements[index], localId, out assign))
                    {
                        return true;
                    }
                }

                return false;
            case StructuredStatement.If conditional:
                return TryAssignTo(conditional.Then, localId, out assign)
                    || conditional.Else is { } otherwise
                    && TryAssignTo(otherwise, localId, out assign);
            default:
                return false;
        }
    }

    private static bool TryAssignTo(
        StructuredStatement.Block block,
        int localId,
        out SemanticStatement.Assign assign) =>
        TryAssignTo((StructuredStatement)block, localId, out assign);

    private static (StructuredStatement.Block Prefix, string Label)? TrailingGoto(
        StructuredStatement.Block block)
    {
        var visible = new List<StructuredStatement>();
        foreach (var statement in StructuredBlocks.Flatten(block).Statements)
        {
            if (StructuredContinuation.IsInvisible(statement))
            {
                continue;
            }

            visible.Add(statement);
        }

        if (visible.Count == 0 || visible[^1] is not StructuredStatement.Goto jump)
        {
            return null;
        }

        visible.RemoveAt(visible.Count - 1);
        return (StructuredStatementFactory.Block(visible), jump.TargetLabel);
    }

    private static bool UsesLocal(SemanticExpression expression, int localId) =>
        expression switch
        {
            SemanticExpression.Local local => local.Id == localId,
            SemanticExpression.Binary binary =>
                UsesLocal(binary.Left, localId) || UsesLocal(binary.Right, localId),
            SemanticExpression.Unary unary => UsesLocal(unary.Operand, localId),
            SemanticExpression.Field { Receiver: { } receiver } => UsesLocal(receiver, localId),
            SemanticExpression.ArrayElement element =>
                UsesLocal(element.Array, localId) || UsesLocal(element.Index, localId) || element.Second is { } trailing && UsesLocal(trailing, localId),
            SemanticExpression.Call call =>
                (call.Receiver is { } target && UsesLocal(target, localId))
                || call.Arguments.Any(argument => UsesLocal(argument, localId)),
            SemanticExpression.RuntimeIntrinsic intrinsic =>
                intrinsic.Arguments.Any(argument => UsesLocal(argument, localId)),
            _ => false
        };

    private static bool ContainsGoto(StructuredStatement.Block block, string label)
    {
        var targets = new HashSet<string>(StringComparer.Ordinal);
        CollectGotoTargets(block, targets);
        return targets.Contains(label);
    }

    private static Dictionary<string, int> CountGotos(StructuredStatement statement)
    {
        var counts = new Dictionary<string, int>(StringComparer.Ordinal);
        foreach (var target in EnumerateGotos(statement))
        {
            counts[target] = counts.GetValueOrDefault(target) + 1;
        }

        return counts;
    }

    private static IEnumerable<string> EnumerateGotos(StructuredStatement statement)
    {
        switch (statement)
        {
            case StructuredStatement.Goto jump:
                yield return jump.TargetLabel;
                break;
            case StructuredStatement.Block block:
                foreach (var target in block.Statements.SelectMany(EnumerateGotos))
                {
                    yield return target;
                }

                break;
            case StructuredStatement.If conditional:
                foreach (var target in EnumerateGotos(conditional.Then))
                {
                    yield return target;
                }

                if (conditional.Else is { } otherwise)
                {
                    foreach (var target in EnumerateGotos(otherwise))
                    {
                        yield return target;
                    }
                }

                break;
            case StructuredStatement.While loop:
                foreach (var target in EnumerateGotos(loop.Body))
                {
                    yield return target;
                }

                break;
            case StructuredStatement.DoWhile loop:
                foreach (var target in EnumerateGotos(loop.Body))
                {
                    yield return target;
                }

                break;
            case StructuredStatement.For loop:
                foreach (var target in EnumerateGotos(loop.Body))
                {
                    yield return target;
                }

                break;
            case StructuredStatement.ForEach loop:
                foreach (var target in EnumerateGotos(loop.Body))
                {
                    yield return target;
                }

                break;
            case StructuredStatement.Using resource:
                foreach (var target in EnumerateGotos(resource.Body))
                {
                    yield return target;
                }

                break;
            case StructuredStatement.Switch selection:
                foreach (var target in selection.Cases.SelectMany(item => EnumerateGotos(item.Body)))
                {
                    yield return target;
                }

                foreach (var target in EnumerateGotos(selection.Default))
                {
                    yield return target;
                }

                break;
            case StructuredStatement.Try guarded:
                foreach (var target in EnumerateGotos(guarded.Body))
                {
                    yield return target;
                }

                foreach (var target in EnumerateGotos(guarded.Handler))
                {
                    yield return target;
                }

                break;
        }
    }

    private static void AddLabels(IEnumerable<StructuredStatement> statements, ISet<string> labels)
    {
        foreach (var statement in statements)
        {
            switch (statement)
            {
                case StructuredStatement.Label label:
                    labels.Add(label.Name);
                    break;
                case StructuredStatement.Block block:
                    AddLabels(block.Statements, labels);
                    break;
                case StructuredStatement.If conditional:
                    AddLabels(conditional.Then.Statements, labels);
                    if (conditional.Else is { } otherwise)
                    {
                        AddLabels(otherwise.Statements, labels);
                    }

                    break;
                case StructuredStatement.Switch selection:
                    foreach (var item in selection.Cases)
                    {
                        AddLabels(item.Body.Statements, labels);
                    }

                    AddLabels(selection.Default.Statements, labels);
                    break;
                case StructuredStatement.Try guarded:
                    AddLabels(guarded.Body.Statements, labels);
                    AddLabels(guarded.Handler.Statements, labels);
                    break;
                case StructuredStatement.While loop:
                    AddLabels(loop.Body.Statements, labels);
                    break;
                case StructuredStatement.DoWhile loop:
                    AddLabels(loop.Body.Statements, labels);
                    break;
                case StructuredStatement.For loop:
                    AddLabels(loop.Body.Statements, labels);
                    break;
                case StructuredStatement.ForEach loop:
                    AddLabels(loop.Body.Statements, labels);
                    break;
                case StructuredStatement.Using resource:
                    AddLabels(resource.Body.Statements, labels);
                    break;
            }
        }
    }

    private static void CollectGotoTargets(StructuredStatement statement, ISet<string> targets)
    {
        foreach (var target in EnumerateGotos(statement))
        {
            targets.Add(target);
        }
    }

    private static StructuredStatement.Block ReplaceGoto(
        StructuredStatement.Block block,
        string target,
        StructuredStatement.Block replacement)
    {
        var output = new List<StructuredStatement>();
        foreach (var statement in block.Statements)
        {
            if (statement is StructuredStatement.Goto jump && jump.TargetLabel == target)
            {
                output.AddRange(replacement.Statements);
                continue;
            }

            output.Add(ReplaceGotoNested(statement, target, replacement));
        }

        return StructuredStatementFactory.Block(output);
    }

    private static StructuredStatement ReplaceGotoNested(
        StructuredStatement statement,
        string target,
        StructuredStatement.Block replacement) =>
        statement switch
        {
            StructuredStatement.Block block => ReplaceGoto(block, target, replacement),
            StructuredStatement.If conditional => conditional with
            {
                Then = ReplaceGoto(conditional.Then, target, replacement),
                Else = conditional.Else is { } otherwise
                    ? ReplaceGoto(otherwise, target, replacement)
                    : null
            },
            StructuredStatement.While loop =>
                loop with { Body = ReplaceGoto(loop.Body, target, replacement) },
            StructuredStatement.DoWhile loop =>
                loop with { Body = ReplaceGoto(loop.Body, target, replacement) },
            StructuredStatement.For loop =>
                loop with { Body = ReplaceGoto(loop.Body, target, replacement) },
            StructuredStatement.ForEach loop =>
                loop with { Body = ReplaceGoto(loop.Body, target, replacement) },
            StructuredStatement.Using resource =>
                resource with { Body = ReplaceGoto(resource.Body, target, replacement) },
            StructuredStatement.Switch inner => inner with
            {
                Cases =
                [
                    .. inner.Cases.Select(item => item with
                    {
                        Body = ReplaceGoto(item.Body, target, replacement)
                    })
                ],
                Default = ReplaceGoto(inner.Default, target, replacement)
            },
            StructuredStatement.Try guarded => guarded with
            {
                Body = ReplaceGoto(guarded.Body, target, replacement),
                Handler = ReplaceGoto(guarded.Handler, target, replacement)
            },
            _ => statement
        };
}
