using System.Collections.Immutable;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 把只被同一张 switch 引用的标签体收进 case。
///
/// 归约失败退回显式控制流时，jump table 先发成 <c>case N: goto BN;</c>，
/// 真正的臂在后面单独一块标签里。源码形状是 C# 的多标签 case：
/// <c>case 0: case 1: 体</c>，不是每人一条 goto。
///
/// 只在「所有 <c>goto L</c> 都来自这张 switch 的 case/default」时才收。
/// 循环 miss、switch 之后的共享收尾仍留在原处——那些标签还有表外入口。
/// 体若落到下一个标签，补 <c>goto</c> 保住贯穿；同一轮不收那个标签，
/// 下一轮再看——避免先删标签、case 里还留着悬空 goto。
/// 所有 goto 都在这张表里的标签（包括 <c>if (c) goto L</c>）也会被收进对应 case。
///
/// 判据只看 goto 次数和是否落在同一 switch 里，跟 Unity / metadata / 脚本无关。
/// </summary>
public sealed class SwitchArmInliningPass : IControlFlowRewrite
{
    public StructuredStatement.Block Rewrite(
        StructuredStatement.Block body,
        StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        var budget = StructuredDuplicationBudget.For(context, body);
        var current = StructuredBlocks.Flatten(body);
        for (var step = 0; step < 8; step++)
        {
            var counts = new Dictionary<string, int>(StringComparer.Ordinal);
            CollectGotoCounts(current, counts);
            var labels = new Dictionary<string, LabelSite>(StringComparer.Ordinal);
            CollectLabels(
                current,
                labels,
                topLevel: true,
                returnsVoid: StructuredStatementFactory.IsVoid(context.Semantic.ReturnType));
            var inlined = new HashSet<string>(StringComparer.Ordinal);
            var rewritten = RewriteBlock(current, counts, labels, inlined, budget);
            rewritten = InlineUniqueGotos(rewritten, counts, labels, inlined, budget);
            if (inlined.Count == 0)
            {
                return rewritten;
            }

            var leftover = new Dictionary<string, int>(StringComparer.Ordinal);
            CollectGotoCounts(rewritten, leftover);
            inlined.RemoveWhere(leftover.ContainsKey);
            if (inlined.Count == 0)
            {
                return rewritten;
            }

            current = DropInlinedRanges(rewritten, inlined);
        }

        return current;
    }

    /// <param name="InSwitchCase">标签所在的块就是某个 case / default 的体：掉出块尾等于 <c>break</c>。</param>
    /// <param name="TopLevel">标签在方法体最外层：掉出块尾等于方法结束（<c>return</c>）。别处掉出块尾的去向不明，不能内联。</param>
    /// <param name="ReturnsVoid">方法返回 void：最外层掉出块尾才能写成不带值的 <c>return;</c>。</param>
    private readonly record struct LabelSite(
        StructuredStatement.Block Parent,
        int Index,
        bool InSwitchCase = false,
        bool TopLevel = false,
        bool ReturnsVoid = false);

    private static void CollectGotoCounts(
        StructuredStatement statement,
        IDictionary<string, int> counts)
    {
        if (statement is StructuredStatement.Goto jump)
        {
            counts[jump.TargetLabel] = counts.TryGetValue(jump.TargetLabel, out var seen)
                ? seen + 1
                : 1;
            return;
        }

        if (statement is StructuredStatement.Block block)
        {
            foreach (var child in block.Statements)
            {
                CollectGotoCounts(child, counts);
            }

            return;
        }

        foreach (var child in StructuredBlocks.Children(statement))
        {
            CollectGotoCounts(child, counts);
        }
    }

    private static void CollectLabels(
        StructuredStatement.Block block,
        IDictionary<string, LabelSite> labels,
        bool inSwitchCase = false,
        bool topLevel = false,
        bool returnsVoid = false)
    {
        for (var index = 0; index < block.Statements.Length; index++)
        {
            if (block.Statements[index] is StructuredStatement.Label label)
            {
                labels[label.Name] = new LabelSite(block, index, inSwitchCase, topLevel, returnsVoid);
            }

            CollectLabelsNested(block.Statements[index], labels);
        }
    }

    private static void CollectLabelsNested(
        StructuredStatement statement,
        IDictionary<string, LabelSite> labels)
    {
        if (statement is StructuredStatement.Switch selection)
        {
            foreach (var item in selection.Cases)
            {
                CollectLabels(item.Body, labels, inSwitchCase: true);
            }

            CollectLabels(selection.Default, labels, inSwitchCase: true);
            return;
        }

        foreach (var child in StructuredBlocks.Children(statement))
        {
            CollectLabels(child, labels);
        }
    }

    private static StructuredStatement.Block RewriteBlock(
        StructuredStatement.Block block,
        IReadOnlyDictionary<string, int> counts,
        IReadOnlyDictionary<string, LabelSite> labels,
        HashSet<string> inlined,
        StructuredDuplicationBudget? budget)
    {
        var statements = StructuredBlocks.Flatten(block).Statements;
        var output = new List<StructuredStatement>(statements.Length);
        var scope = new BlockJumpScope(statements);
        for (var index = 0; index < statements.Length; index++)
        {
            var look = StructuredContinuation.NextVisible(statements, index);
            var upcoming = look < statements.Length
                ? statements[look]
                : null;
            var join = upcoming is StructuredStatement.Label next ? next.Name : null;
            var trampoline = upcoming is StructuredStatement.Goto jump
                ? jump.TargetLabel
                : null;
            var rewritten = RewriteStatement(
                statements[index],
                counts,
                labels,
                inlined,
                budget,
                join,
                trampoline,
                scope);
            if (rewritten is StructuredStatement.Switch
                && trampoline is { } target
                && inlined.Contains(target)
                && labels.TryGetValue(target, out var site)
                && TrampolineExit(site) is { } exit
                && scope.SameAsBlock(target, FreeJumps.Of(exit)))
            {
                output.Add(rewritten);
                output.Add(exit);
                index++;
                continue;
            }

            output.Add(rewritten);
        }

        return StructuredStatementFactory.Block(output);
    }

    private static StructuredStatement RewriteStatement(
        StructuredStatement statement,
        IReadOnlyDictionary<string, int> counts,
        IReadOnlyDictionary<string, LabelSite> labels,
        HashSet<string> inlined,
        StructuredDuplicationBudget? budget,
        string? joinLabel,
        string? trampoline = null,
        BlockJumpScope? container = null)
    {
        return statement switch
        {
            StructuredStatement.Block block =>
                RewriteBlock(block, counts, labels, inlined, budget),
            StructuredStatement.If conditional => conditional with
            {
                Then = RewriteBlock(conditional.Then, counts, labels, inlined, budget),
                Else = conditional.Else is { } otherwise
                    ? RewriteBlock(otherwise, counts, labels, inlined, budget)
                    : null
            },
            StructuredStatement.While loop =>
                loop with { Body = RewriteBlock(loop.Body, counts, labels, inlined, budget) },
            StructuredStatement.DoWhile loop =>
                loop with { Body = RewriteBlock(loop.Body, counts, labels, inlined, budget) },
            StructuredStatement.For loop =>
                loop with { Body = RewriteBlock(loop.Body, counts, labels, inlined, budget) },
            StructuredStatement.ForEach loop =>
                loop with { Body = RewriteBlock(loop.Body, counts, labels, inlined, budget) },
            StructuredStatement.Using resource =>
                resource with { Body = RewriteBlock(resource.Body, counts, labels, inlined, budget) },
            StructuredStatement.Switch selection => InlineSwitch(
                selection,
                counts,
                labels,
                inlined,
                budget,
                joinLabel,
                trampoline,
                container ?? new BlockJumpScope([selection])),
            StructuredStatement.Try guarded => guarded with
            {
                Body = RewriteBlock(guarded.Body, counts, labels, inlined, budget),
                Handler = RewriteBlock(guarded.Handler, counts, labels, inlined, budget),
                Catches = guarded.Catches.IsDefaultOrEmpty
                    ? guarded.Catches
                    : [.. guarded.Catches.Select(clause => clause with { Body = RewriteBlock(clause.Body, counts, labels, inlined, budget) })],
                Finally = guarded.Finally is { } finallyBlock ? RewriteBlock(finallyBlock, counts, labels, inlined, budget) : null
            },
            _ => statement
        };
    }

    private static StructuredStatement.Switch InlineSwitch(
        StructuredStatement.Switch selection,
        IReadOnlyDictionary<string, int> counts,
        IReadOnlyDictionary<string, LabelSite> labels,
        HashSet<string> inlined,
        StructuredDuplicationBudget? budget,
        string? joinLabel,
        string? trampoline,
        BlockJumpScope container)
    {
        var cases = selection.Cases
            .Select(item => item with
            {
                Body = RewriteBlock(item.Body, counts, labels, inlined, budget)
            })
            .ToList();
        var defaultBody = RewriteBlock(selection.Default, counts, labels, inlined, budget);
        var blocked = new HashSet<string>(StringComparer.Ordinal);
        var arms = new CaseJumpScope(selection, container);
        MergeExclusiveGotoGroups(
            cases,
            ref defaultBody,
            counts,
            labels,
            inlined,
            joinLabel,
            trampoline,
            blocked,
            arms);
        InlineSwitchPrivateGotos(
            cases,
            ref defaultBody,
            counts,
            labels,
            inlined,
            budget,
            joinLabel,
            trampoline,
            blocked,
            arms);
        return selection with
        {
            Cases = [.. cases],
            Default = defaultBody
        };
    }

    private static void MergeExclusiveGotoGroups(
        List<StructuredStatement.SwitchCase> cases,
        ref StructuredStatement.Block defaultBody,
        IReadOnlyDictionary<string, int> counts,
        IReadOnlyDictionary<string, LabelSite> labels,
        HashSet<string> inlined,
        string? joinLabel,
        string? trampoline,
        HashSet<string> blocked,
        CaseJumpScope arms)
    {
        var groups = new Dictionary<string, List<int>>(StringComparer.Ordinal);
        for (var index = 0; index < cases.Count; index++)
        {
            if (TrySoleGoto(cases[index].Body, out var target))
            {
                if (!groups.TryGetValue(target, out var members))
                {
                    members = [];
                    groups[target] = members;
                }

                members.Add(index);
            }
        }

        var defaultGoto = TrySoleGoto(defaultBody, out var defaultTarget)
            ? defaultTarget
            : null;
        if (defaultGoto is { } onlyDefault && !groups.ContainsKey(onlyDefault))
        {
            groups[onlyDefault] = [];
        }

        var remove = new HashSet<int>();
        foreach (var (target, members) in groups)
        {
            var defaultExtra = defaultGoto == target ? 1 : 0;
            var extra = defaultExtra + (trampoline == target ? 1 : 0);
            if (blocked.Contains(target)
                || members.Count + extra == 0
                || !counts.TryGetValue(target, out var refs)
                || refs != members.Count + extra)
            {
                continue;
            }

            if (IsSwitchJoin(target, joinLabel, defaultGoto, defaultBody, trampoline)
                || IsAfterSwitchJoin(
                    target,
                    joinLabel,
                    defaultGoto,
                    defaultBody,
                    trampoline,
                    labels))
            {
                if (IsSwitchJoin(target, joinLabel, defaultGoto, defaultBody, trampoline))
                {
                    GroupCases(cases, members, defaultExtra == 1, ref defaultBody, remove);
                }

                continue;
            }

            if (!labels.TryGetValue(target, out var site)
                || IsOrphanedSwitchTail(site))
            {
                continue;
            }

            var taken = TakeUntilLabel(site.Parent, site.Index + 1);
            if (!PreserveFallthrough(taken, site)
                || taken.Count == 0
                || ContainsGotoTo(taken, target)
                || !arms.LabelMatchesCase(target, FreeJumps.Of(taken)))
            {
                continue;
            }

            if (taken[^1] is StructuredStatement.Goto next)
            {
                blocked.Add(next.TargetLabel);
            }

            inlined.Add(target);
            var body = StructuredStatementFactory.Block(taken);
            if (members.Count == 0)
            {
                defaultBody = body;
                continue;
            }

            GroupCases(cases, members, defaultExtra == 1, ref defaultBody, remove, body);
        }

        if (remove.Count == 0)
        {
            return;
        }

        for (var index = cases.Count - 1; index >= 0; index--)
        {
            if (remove.Contains(index))
            {
                cases.RemoveAt(index);
            }
        }
    }

    /// <summary>
    /// 标签的所有 goto 都在这张 switch 里（包括 case 体中间的 <c>if (c) goto L</c>）
    /// 时，把 L 的体复制进每一处 goto。只跑一条 case，求值次数不变；
    /// 贯穿到下一个标签的 goto 本轮不收，留给下一轮，避免先删标签再留下悬空跳转。
    /// </summary>
    private static void InlineSwitchPrivateGotos(
        List<StructuredStatement.SwitchCase> cases,
        ref StructuredStatement.Block defaultBody,
        IReadOnlyDictionary<string, int> counts,
        IReadOnlyDictionary<string, LabelSite> labels,
        HashSet<string> inlined,
        StructuredDuplicationBudget? budget,
        string? joinLabel,
        string? trampoline,
        HashSet<string> blocked,
        CaseJumpScope arms)
    {
        for (var step = 0; step < 8; step++)
        {
            var inside = new Dictionary<string, int>(StringComparer.Ordinal);
            foreach (var item in cases)
            {
                CollectGotoCounts(item.Body, inside);
            }

            CollectGotoCounts(defaultBody, inside);
            if (trampoline is { } pad)
            {
                inside[pad] = inside.TryGetValue(pad, out var seen) ? seen + 1 : 1;
            }
            var defaultGoto = TrySoleGoto(defaultBody, out var defaultTarget)
                ? defaultTarget
                : null;
            var progressed = false;
            foreach (var (target, local) in inside)
            {
                if (inlined.Contains(target)
                    || blocked.Contains(target)
                    || IsSwitchJoin(target, joinLabel, defaultGoto, defaultBody, trampoline)
                    || IsAfterSwitchJoin(
                        target,
                        joinLabel,
                        defaultGoto,
                        defaultBody,
                        trampoline,
                        labels)
                    || !counts.TryGetValue(target, out var global)
                    || local != global
                    || !labels.TryGetValue(target, out var site)
                    || IsOrphanedSwitchTail(site))
                {
                    continue;
                }

                var taken = TakeUntilLabel(site.Parent, site.Index + 1);
                FreeJumps free = default;
                if (!PreserveFallthrough(taken, site)
                    || taken.Count == 0
                    || ContainsGotoTo(taken, target)
                    || !arms.LabelMatchesCase(target, free = FreeJumps.Of(taken)))
                {
                    continue;
                }

                // 每处 goto 抄一份、原处随后删掉：净增长超出本方法的累计额度就留着 goto。
                var size = taken.Sum(StructuredDuplicationBudget.Count);
                if (budget is not null && !budget.TrySpend((local - 1) * size - local - 1))
                {
                    continue;
                }

                if (taken[^1] is StructuredStatement.Goto next)
                {
                    blocked.Add(next.TargetLabel);
                }

                // break / continue 只在 case 顶层（不在内层循环 / switch / finally 里）才跟标签处同义；
                // 别处的 goto 留着，标签随之保留。
                var replacement = StructuredStatementFactory.Block(taken);
                for (var index = 0; index < cases.Count; index++)
                {
                    cases[index] = cases[index] with
                    {
                        Body = ReplaceGoto(cases[index].Body, target, replacement, free)
                    };
                }

                defaultBody = ReplaceGoto(defaultBody, target, replacement, free);
                inlined.Add(target);
                progressed = true;
                break;
            }

            if (!progressed)
            {
                return;
            }
        }
    }

    /// <summary>
    /// 把 <c>goto target</c> 换成 <paramref name="replacement"/>。替换体里的自由 break / continue
    /// 只在 goto 跟 <paramref name="block"/> 顶层同属一层时才换，否则留着 goto。
    /// </summary>
    private static StructuredStatement.Block ReplaceGoto(
        StructuredStatement.Block block,
        string target,
        StructuredStatement.Block replacement,
        FreeJumps free)
    {
        var root = new object();
        return ReplaceGoto(block, target, replacement, free, JumpScope.Root(root), JumpScope.Root(root));
    }

    private static StructuredStatement.Block ReplaceGoto(
        StructuredStatement.Block block,
        string target,
        StructuredStatement.Block replacement,
        FreeJumps free,
        JumpScope origin,
        JumpScope scope)
    {
        var output = new List<StructuredStatement>();
        foreach (var statement in block.Statements)
        {
            if (statement is StructuredStatement.Goto jump && jump.TargetLabel == target)
            {
                if (free.SameMeaning(origin, scope))
                {
                    output.AddRange(replacement.Statements);
                }
                else
                {
                    output.Add(statement);
                }

                continue;
            }

            output.Add(statement is StructuredStatement.Block nested
                ? ReplaceGoto(nested, target, replacement, free, origin, scope)
                : StructuredRewrite.MapChildren(
                    statement,
                    scope,
                    (child, inner) => ReplaceGoto(child, target, replacement, free, origin, inner)));
        }

        return StructuredStatementFactory.Block(output);
    }

    /// <summary>一个块里各标签处的 break / continue 归属（相对块本身），用到时才算。</summary>
    private sealed class BlockJumpScope(IReadOnlyList<StructuredStatement> statements)
    {
        private readonly object marker = new();
        private Dictionary<string, JumpScope>? labels;

        /// <summary>原在标签处、带这些自由跳转的代码搬到块顶层（比如紧跟 switch 的位置）仍同义。</summary>
        public bool SameAsBlock(string label, FreeJumps free) =>
            !free.Any
            || Labels().TryGetValue(label, out var origin) && free.SameMeaning(origin, JumpScope.Root(marker));

        private Dictionary<string, JumpScope> Labels() =>
            labels ??= JumpScope.Labels(StructuredStatementFactory.Block(statements), JumpScope.Root(marker));
    }

    /// <summary>
    /// switch 各臂顶层的 break / continue 归属：break 绑这张 switch，continue 绑 switch 所在块的循环。
    /// 标签处必须是同一个归属，标签体（含 PreserveFallthrough 补的 break）才能整段搬进 case。
    /// </summary>
    private sealed class CaseJumpScope(StructuredStatement.Switch selection, BlockJumpScope container)
    {
        private readonly object marker = new();
        private Dictionary<string, JumpScope>? labels;

        public bool LabelMatchesCase(string label, FreeJumps free)
        {
            if (!free.Any)
            {
                return true;
            }

            // break 只能来自这张 switch 自己的臂顶层；continue 还可以来自 switch 所在块（同一层循环）。
            if (Labels().TryGetValue(label, out var origin))
            {
                return free.SameMeaning(origin, JumpScope.Root(marker));
            }

            return !free.Break && container.SameAsBlock(label, free);
        }

        private Dictionary<string, JumpScope> Labels()
        {
            if (labels is null)
            {
                labels = new Dictionary<string, JumpScope>(StringComparer.Ordinal);
                foreach (var arm in selection.Cases.Select(item => item.Body).Append(selection.Default))
                {
                    foreach (var (name, scope) in JumpScope.Labels(arm, JumpScope.Root(marker)))
                    {
                        labels.TryAdd(name, scope);
                    }
                }
            }

            return labels;
        }
    }

    /// <summary>
    /// 方法里只有一处 <c>goto L</c> 的标签：体复制到那一处。
    /// 这是表私有内联的退化——不要求 goto 在 switch 里。
    /// 紧跟 switch 的标签不收，避免把汇合收尾抄进唯一的 miss/default。
    /// </summary>
    private static StructuredStatement.Block InlineUniqueGotos(
        StructuredStatement.Block body,
        IReadOnlyDictionary<string, int> counts,
        IReadOnlyDictionary<string, LabelSite> labels,
        HashSet<string> inlined,
        StructuredDuplicationBudget? budget)
    {
        foreach (var (target, refs) in counts)
        {
            if (refs != 1
                || inlined.Contains(target)
                || !labels.TryGetValue(target, out var site)
                || IsLabelAfterSwitch(site)
                || IsAfterASwitchJoin(site)
                || IsOrphanedSwitchTail(site))
            {
                continue;
            }

            var taken = TakeUntilLabel(site.Parent, site.Index + 1);
            // 循环自己的出口不抄——除非标签体只是一句不会抛的 return：那句 goto 就是这句 return，换过去一句都不多，
            // 后面认「入口已测的 do-while」/ for 的几趟要的正是循环里的 `if (i <= 0) return;`（g2 CoinsScreen.StepGemParticles：
            // 循环裹在两层守卫里，出口留成 goto 之后倒着数的 for 收不回来，成了 `while (true) { …; if (index <= 0) break; count = index; }`）。
            if (IsLoopExit(site, target) && !IsTrivialReturn(taken))
            {
                continue;
            }

            if (!PreserveFallthrough(taken, site)
                || taken.Count == 0
                || ContainsGotoTo(taken, target)
                || !SameJumpsAtUniqueGoto(body, target, FreeJumps.Of(taken))
                || StructuredTryScope.CopyEntersTry(body, target, taken))
            {
                continue;
            }

            // 前一句会落进标签时原处删不掉（见 DropInlinedRanges），这是一份净增的拷贝，
            // 要占本方法的累计抄写额度。
            var kept = !PreviousTransfers([.. site.Parent.Statements.Take(site.Index)]);
            if (kept
                && budget is not null
                && !budget.TrySpend(taken.Sum(StructuredDuplicationBudget.Count) - 1))
            {
                continue;
            }

            inlined.Add(target);
            return ReplaceGoto(body, target, StructuredStatementFactory.Block(taken), new FreeJumps(false, false));
        }

        return body;
    }

    /// <summary>标签体只有一句 return，返回的是空、局部、形参或常数：照抄一份不多一句、也不会抛。</summary>
    private static bool IsTrivialReturn(List<StructuredStatement> taken) =>
        taken is
        [
            StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Return
                {
                    Value: null or SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Constant
                }
            }
        ];

    /// <summary>标签体里的自由 break / continue 搬到唯一那处 goto 仍落到同一个循环 / switch（同一棵树里比）。</summary>
    private static bool SameJumpsAtUniqueGoto(StructuredStatement.Block body, string target, FreeJumps free)
    {
        if (!free.Any)
        {
            return true;
        }

        var root = JumpScope.Root(null);
        return JumpScope.Labels(body, root).TryGetValue(target, out var origin)
            && JumpScope.GotoSites(body, root, target) is [var site]
            && free.SameMeaning(origin, site);
    }

    private static bool IsLabelAfterSwitch(LabelSite site)
    {
        var previous = StructuredContinuation.PreviousVisible(site.Parent.Statements, site.Index);
        return previous >= 0
            && site.Parent.Statements[previous] is StructuredStatement.Switch;
    }

    /// <summary>
    /// 标签紧跟在一个循环后面、goto 就在这个循环里：这处 goto 是循环出口（等同 break），标签体是循环后面的收尾，交给循环成形。
    /// 抄进循环里，收尾就成了循环里的一段 return，计数循环收不成 for（bdg BrickModel.RefreshBricks：前一句是只经 goto / return 离开的
    /// <c>while (true)</c>，标签只由 goto 到达，收尾被抄进了 <c>if (key == 3)</c> 里）。与 <see cref="IsLabelAfterSwitch"/> 同理。
    /// </summary>
    private static bool IsLoopExit(LabelSite site, string target)
    {
        var previous = StructuredContinuation.PreviousVisible(site.Parent.Statements, site.Index);
        return previous >= 0 && EndsInLoopLeavingTo(site.Parent.Statements[previous], target, 0);
    }

    /// <summary>
    /// 这一句的末尾是一个里面有 <c>goto L</c> 的循环：循环本身，或者 if 的某一臂 / 块的最后一句是这样的——循环出了那一臂就到 if 后面，
    /// 落到的还是 L（g3 MenuShop.RefreshShop：守卫 <c>if (n &gt;= 1) { …; while (true) { …; goto B55 } } B55:</c>，
    /// 循环裹在守卫里，标签前一句是那个 if。只认「前一句就是循环」时整个方法余下的八百句被抄进了循环体，计数循环收不成 for）。
    /// </summary>
    private static bool EndsInLoopLeavingTo(StructuredStatement statement, string target, int depth) =>
        depth < 8
        && statement switch
        {
            StructuredStatement.While or StructuredStatement.DoWhile or StructuredStatement.For or StructuredStatement.ForEach =>
                ContainsGotoTo([statement], target),
            StructuredStatement.If conditional =>
                EndsInLoopLeavingTo(conditional.Then, target, depth + 1)
                || conditional.Else is { } otherwise && EndsInLoopLeavingTo(otherwise, target, depth + 1),
            StructuredStatement.Block block =>
                StructuredContinuation.PreviousVisible(block.Statements, block.Statements.Length) is >= 0 and var last
                && EndsInLoopLeavingTo(block.Statements[last], target, depth + 1),
            _ => false
        };

    private static StructuredStatement? TrampolineExit(LabelSite site)
    {
        var taken = TakeUntilLabel(site.Parent, site.Index + 1);
        return PreserveFallthrough(taken, site) && taken.Count > 0 && IsJump(taken[^1]) ? taken[^1] : null;
    }

    /// <summary>
    /// 汇合后面的中途标签是同一份共享收尾的第二入口。表私有次数会变成
    /// 「所有 goto 都在 switch 里」，但不能整段抄进去——源码只有一份尾巴。
    /// </summary>
    private static bool IsAfterSwitchJoin(
        string target,
        string? joinLabel,
        string? defaultGoto,
        StructuredStatement.Block defaultBody,
        string? trampoline,
        IReadOnlyDictionary<string, LabelSite> labels) =>
        joinLabel is not null
        && IsSwitchJoin(joinLabel, joinLabel, defaultGoto, defaultBody, trampoline)
        && labels.TryGetValue(target, out var site)
        && labels.TryGetValue(joinLabel, out var join)
        && IsFallthroughFromJoin(join, site);

    private static bool IsAfterASwitchJoin(LabelSite site)
    {
        var statements = site.Parent.Statements;
        var lastSwitch = -1;
        var firstLabel = -1;
        for (var index = 0; index < site.Index; index++)
        {
            var statement = statements[index];
            if (StructuredContinuation.IsInvisible(statement))
            {
                continue;
            }

            if (statement is StructuredStatement.Switch)
            {
                lastSwitch = index;
                firstLabel = -1;
                continue;
            }

            if (lastSwitch >= 0
                && statement is StructuredStatement.Label
                && firstLabel < 0)
            {
                firstLabel = index;
            }
        }

        return firstLabel >= 0
            && firstLabel < site.Index
            && IsFallthroughFromJoin(new LabelSite(site.Parent, firstLabel), site);
    }

    /// <summary>
    /// 汇合标签被清掉之后，switch 和中途标签之间还留着未加标签的收尾。
    /// 那个中途标签看起来像「表后第一枚标签」，其实是第二入口，不能抄进 case。
    /// </summary>
    private static bool IsOrphanedSwitchTail(LabelSite site)
    {
        var statements = site.Parent.Statements;
        var sawBody = false;
        for (var index = site.Index - 1; index >= 0; index--)
        {
            var statement = statements[index];
            if (StructuredContinuation.IsInvisible(statement))
            {
                continue;
            }

            if (statement is StructuredStatement.Label)
            {
                return false;
            }

            if (statement is StructuredStatement.Switch)
            {
                return sawBody;
            }

            if (statement is StructuredStatement.If
                or StructuredStatement.Try
                or StructuredStatement.Goto
                or StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Return or SemanticStatement.Throw
                })
            {
                sawBody = true;
            }
        }

        return false;
    }

    /// <summary>
    /// 汇合标签落到 L 之间没有必走的跳转时，L 是同一份收尾的中途入口。
    /// 汇合自己 <c>return</c> 之后的私有出口不是收尾，仍可内联。
    /// </summary>
    private static bool IsFallthroughFromJoin(LabelSite join, LabelSite target)
    {
        if (!ReferenceEquals(join.Parent, target.Parent) || target.Index <= join.Index)
        {
            return false;
        }

        var statements = join.Parent.Statements;
        for (var index = join.Index + 1; index < target.Index; index++)
        {
            var statement = statements[index];
            if (statement is StructuredStatement.Label
                || StructuredContinuation.IsInvisible(statement))
            {
                continue;
            }

            if (IsJump(statement)
                || statement is StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Return or SemanticStatement.Throw
                })
            {
                return false;
            }
        }

        return true;
    }

    /// <summary>
    /// 下一句标签，或下一句 <c>goto L</c> 且 default 也落到 L，才是汇合。
    /// 空 default 顺序落入、以及 JoinBreak 已经写成的 <c>break</c> 同样算。
    /// 下一句只是某条 case 体（default 另有出口）时照常内联。
    /// 合成 noreturn 终结符发射层不写，认下一句时跳过。
    /// </summary>
    private static bool IsSwitchJoin(
        string target,
        string? joinLabel,
        string? defaultGoto,
        StructuredStatement.Block defaultBody,
        string? trampoline = null) =>
        (target == joinLabel || target == trampoline)
        && ReachesJoin(defaultBody, target);

    private static bool ReachesJoin(StructuredStatement.Block body, string join) =>
        body.Statements.Length == 0
        || body.Statements[^1] is StructuredStatement.Break
        || body.Statements[^1] is StructuredStatement.Goto jump
            && jump.TargetLabel == join;

    private static void GroupCases(
        List<StructuredStatement.SwitchCase> cases,
        List<int> members,
        bool includesDefault,
        ref StructuredStatement.Block defaultBody,
        HashSet<int> remove,
        StructuredStatement.Block? body = null)
    {
        if (members.Count == 0)
        {
            return;
        }

        var matches = members
            .SelectMany(index => cases[index].Matches)
            .ToImmutableArray();
        var evidence = members.Aggregate(
            cases[members[0]].Evidence,
            (current, index) => current.Union(cases[index].Evidence));
        cases[members[0]] = new StructuredStatement.SwitchCase(
            matches,
            body ?? cases[members[0]].Body,
            evidence,
            includesDefault || members.Any(index => cases[index].IncludesDefault));
        if (includesDefault && body is not null)
        {
            defaultBody = StructuredStatementFactory.Block([]);
        }

        for (var index = 1; index < members.Count; index++)
        {
            remove.Add(members[index]);
        }
    }

    private static bool TrySoleGoto(StructuredStatement.Block body, out string target)
    {
        if (body.Statements is [StructuredStatement.Goto jump])
        {
            target = jump.TargetLabel;
            return true;
        }

        target = "";
        return false;
    }

    /// <summary>
    /// 标签体搬走之后要保住它原来掉出块尾的去向：紧跟的标签补 goto；case 体的块尾是 break；方法体最外层的块尾是方法结束。
    /// 别处（if 臂、循环体）的块尾去向不在这里的视野内，返回 false 表示不能内联——硬补 break 会落在没有 switch 的地方。
    /// 方法结束只在 void 方法里写成 <c>return;</c>：非 void 方法里不带值的 return 是 CS0126，写成显式抛出。
    /// </summary>
    private static bool PreserveFallthrough(
        List<StructuredStatement> taken,
        LabelSite site)
    {
        if (taken.Count > 0 && IsJump(taken[^1]))
        {
            return true;
        }

        var next = site.Index + 1 + taken.Count;
        if (next < site.Parent.Statements.Length
            && site.Parent.Statements[next] is StructuredStatement.Label label)
        {
            taken.Add(new StructuredStatement.Goto(label.Name, label.Evidence));
            return true;
        }

        if (site.InSwitchCase)
        {
            taken.Add(new StructuredStatement.Break(site.Parent.Evidence));
            return true;
        }

        if (site.TopLevel && next >= site.Parent.Statements.Length)
        {
            // 尾句看似走不完（各段都 goto 的 switch）也照补：后面的 JoinBreak 会把段里的 goto 改成
            // break，那时块尾就真能走到了。
            // 非 void 方法的每条路都以 return 值 / throw 收尾，走到这里说明这条路早先已经丢了去向。
            // 同 FallbackStructurer 对缺终结符的块：显式抛出，不编不带值的 return。
            taken.Add(site.ReturnsVoid
                ? new StructuredStatement.Semantic(
                    new SemanticStatement.Return(null, site.Parent.Evidence),
                    site.Parent.Evidence)
                : StructuredStatementFactory.Failure(
                    $"{((StructuredStatement.Label)site.Parent.Statements[site.Index]).Name} 的体落出非 void 方法末尾",
                    site.Parent.Evidence));
            return true;
        }

        return false;
    }

    private static bool IsJump(StructuredStatement statement) =>
        statement switch
        {
            StructuredStatement.Break or StructuredStatement.Continue
                or StructuredStatement.Goto => true,
            StructuredStatement.Semantic { Statement: SemanticStatement.Return } => true,
            StructuredStatement.Semantic { Statement: SemanticStatement.Throw } => true,
            StructuredStatement.If { Else: { } otherwise } conditional =>
                conditional.Then.Statements.Length > 0
                && IsJump(conditional.Then.Statements[^1])
                && otherwise.Statements.Length > 0
                && IsJump(otherwise.Statements[^1]),
            _ => false
        };

    private static List<StructuredStatement> TakeUntilLabel(
        StructuredStatement.Block parent,
        int start)
    {
        var taken = new List<StructuredStatement>();
        for (var index = start; index < parent.Statements.Length; index++)
        {
            if (parent.Statements[index] is StructuredStatement.Label)
            {
                break;
            }

            taken.Add(parent.Statements[index]);
        }

        return taken;
    }

    /// <summary>
    /// 标签体里（嵌在 if / switch 里）就有跳回它自己的 goto：那是回边，不是尾巴。
    /// 抄进去等于把环展开一圈——体自己套自己，每轮翻倍，而且抄本里的
    /// <c>goto L</c> 在标签删掉之后悬空。
    /// </summary>
    private static bool ContainsGotoTo(
        IEnumerable<StructuredStatement> statements,
        string target)
    {
        var counts = new Dictionary<string, int>(StringComparer.Ordinal);
        foreach (var statement in statements)
        {
            CollectGotoCounts(statement, counts);
        }

        return counts.ContainsKey(target);
    }

    /// <summary>
    /// 已内联的标签：前一条若已经跳走，体只由 goto 到达、已复制，整段可删；
    /// 前一条落入这里，则只摘标签、留下体——否则落入点会接到再后面的
    /// 标签上，共享收尾被拧成环。
    /// 体若以回跳到更前面的标签结尾，这段是后置的独立块，不是顺序续流，
    /// 整段仍删，避免落入后再跳回去成环。
    /// </summary>
    private static StructuredStatement.Block DropInlinedRanges(
        StructuredStatement.Block block,
        IReadOnlySet<string> inlined)
    {
        var output = new List<StructuredStatement>();
        var skipBody = false;
        for (var index = 0; index < block.Statements.Length; index++)
        {
            var statement = block.Statements[index];
            if (statement is StructuredStatement.Label label)
            {
                if (inlined.Contains(label.Name))
                {
                    // 前一句会落进标签时，原处那份照样有人走（标签之前的直落），只去掉标签、体留着。
                    if (!skipBody)
                    {
                        skipBody = PreviousTransfers(output);
                    }

                    continue;
                }

                skipBody = false;
            }
            else if (skipBody)
            {
                continue;
            }

            output.Add(DropInlinedNested(statement, inlined));
        }

        return StructuredStatementFactory.Block(output);
    }

    /// <summary>
    /// 标签前最近一句（跳过别的标签）落不出（<see cref="StructuredContinuation.CanCompleteNormally"/>）：标签只能由 goto 进来。
    /// 前面没有语句时标签在块首，块的入口（方法入口、if 臂、case、循环体）会落进来，不算。switch 的臂以 break 收尾是落到 switch 后面，
    /// 不算转移走；只经 return / goto 离开的 <c>while (true)</c> 算。
    /// </summary>
    private static bool PreviousTransfers(IReadOnlyList<StructuredStatement> output)
    {
        for (var index = output.Count - 1; index >= 0; index--)
        {
            if (output[index] is StructuredStatement.Label)
            {
                continue;
            }

            return !StructuredContinuation.CanCompleteNormally(output[index]);
        }

        return false;
    }

    private static StructuredStatement DropInlinedNested(
        StructuredStatement statement,
        IReadOnlySet<string> inlined) =>
        statement switch
        {
            StructuredStatement.Block block => DropInlinedRanges(block, inlined),
            StructuredStatement.If conditional => conditional with
            {
                Then = DropInlinedRanges(conditional.Then, inlined),
                Else = conditional.Else is { } otherwise
                    ? DropInlinedRanges(otherwise, inlined)
                    : null
            },
            StructuredStatement.While loop =>
                loop with { Body = DropInlinedRanges(loop.Body, inlined) },
            StructuredStatement.DoWhile loop =>
                loop with { Body = DropInlinedRanges(loop.Body, inlined) },
            StructuredStatement.For loop =>
                loop with { Body = DropInlinedRanges(loop.Body, inlined) },
            StructuredStatement.Switch selection => selection with
            {
                Cases =
                [
                    .. selection.Cases.Select(item => item with
                    {
                        Body = DropInlinedRanges(item.Body, inlined)
                    })
                ],
                Default = DropInlinedRanges(selection.Default, inlined)
            },
            StructuredStatement.Try guarded => guarded with
            {
                Body = DropInlinedRanges(guarded.Body, inlined),
                Handler = DropInlinedRanges(guarded.Handler, inlined)
            },
            _ => statement
        };
}
