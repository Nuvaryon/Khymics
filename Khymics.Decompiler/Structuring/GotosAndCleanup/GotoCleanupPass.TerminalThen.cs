using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Structuring;

public sealed partial class GotoCleanupPass
{
    /// <summary>
    /// <c>if (c) { S } T; L:</c>，S 的尾位置上有 <c>goto L</c>：c 为假时执行 T 再到 L；S 里跳 L 的那几条路
    /// 跳过 T；S 能落到底的那几条路先 T 再 L。等价写法是 <c>if (c) { S' } else { T }</c>：S' 里尾位置的
    /// <c>goto L</c> 改成正常落出（块尾删掉，switch 分支尾改 <c>break</c>），S 原本落到底的出口后面补一份 T。
    /// 支配树结构化常把 switch 放进 then、把另一臂接在 if 后面，每个 case 都 goto 汇合点。
    /// T 要抄进 S 的落底出口，只在 T 小、抄的份数少时做。
    /// </summary>
    private static (StructuredStatement Statement, int Consumed)? TerminalThenSkip(
        StructuredStatement.If guard,
        IReadOnlyList<StructuredStatement> statements,
        int index,
        IReadOnlySet<string>? followingLabels,
        StructuredDuplicationBudget? budget)
    {
        if (guard.Else is not null)
        {
            return null;
        }

        var labels = new HashSet<string>(StringComparer.Ordinal);
        CollectTailGotos(guard.Then, labels);
        foreach (var label in labels.Order(StringComparer.Ordinal))
        {
            // SkipRange 在本块剩下没有语句时给空：L 若正好是外层紧接着的标签，跳过的就是空段。
            var rest = SkipRange(statements, index, label, followingLabels)
                ?? (index + 1 >= statements.Count && followingLabels?.Contains(label) == true ? [] : null);
            if (rest is null
                || rest.Exists(item => item is StructuredStatement.Label)
                || rest.Exists(item => ContainsJumpOut(item)))
            {
                continue;
            }

            var push = new RestPush(label, rest);
            var then = (StructuredStatement.Block)push.Rewrite(guard.Then, completes: true);
            if (!push.Converted)
            {
                continue;
            }

            var restSize = rest.Sum(CountStatements);
            var growth = push.Copies * restSize;
            if (growth > Math.Max(restSize, 8) || (budget is not null && !budget.TrySpend(growth)))
            {
                continue;
            }

            return (
                new StructuredStatement.If(
                    guard.Condition,
                    then,
                    rest.Count == 0 ? null : StructuredStatementFactory.Block(rest),
                    guard.Evidence),
                rest.Count);
        }

        return null;
    }

    /// <summary>
    /// T 里有指向外围循环 / switch 的 <c>break</c>：抄进 switch 分支后它改指那个 switch，不收。
    /// （<c>continue</c> 不受 switch 影响；T 自己的循环、switch 里的 break 归它们自己。）
    /// </summary>
    private static bool ContainsJumpOut(StructuredStatement statement) =>
        statement switch
        {
            StructuredStatement.Break => true,
            StructuredStatement.Block block => block.Statements.Any(ContainsJumpOut),
            StructuredStatement.If conditional => ContainsJumpOut(conditional.Then)
                || (conditional.Else is { } otherwise && ContainsJumpOut(otherwise)),
            StructuredStatement.Using resource => ContainsJumpOut(resource.Body),
            StructuredStatement.Try guarded => StructuredBlocks.Children(guarded).Any(ContainsJumpOut),
            _ => false
        };

    /// <summary>尾位置（块尾、if 两臂尾、switch 分支尾）上的 goto 目标。</summary>
    private static void CollectTailGotos(StructuredStatement statement, ISet<string> labels)
    {
        switch (statement)
        {
            case StructuredStatement.Goto jump:
                labels.Add(jump.TargetLabel);
                break;
            case StructuredStatement.Block block when LastVisible(block) is { } last:
                CollectTailGotos(last, labels);
                break;
            case StructuredStatement.If conditional:
                CollectTailGotos(conditional.Then, labels);
                if (conditional.Else is { } otherwise)
                {
                    CollectTailGotos(otherwise, labels);
                }

                break;
            case StructuredStatement.Switch selection:
                foreach (var item in selection.Cases)
                {
                    CollectTailGotos(item.Body, labels);
                }

                CollectTailGotos(selection.Default, labels);
                break;
        }
    }

    /// <summary>
    /// 把 S 改写成 S'：尾位置上的 <c>goto L</c> 正常落出；S 原本正常落出（接着执行 T）的地方补上 T。
    /// 只走尾位置（块尾、if 两臂、switch 各分支）；循环、try 等别的语句在尾位置且能落到底时，后面补 T。
    /// </summary>
    private sealed class RestPush(string label, IReadOnlyList<StructuredStatement> rest)
    {
        public bool Converted { get; private set; }

        public int Copies { get; private set; }

        /// <param name="completes">这个位置正常落出之后是否到达 S 的末尾（于是接着执行 T）。</param>
        public StructuredStatement Rewrite(StructuredStatement statement, bool completes)
        {
            switch (statement)
            {
                case StructuredStatement.Goto jump when jump.TargetLabel == label:
                    Converted = true;
                    return StructuredStatementFactory.Block([]);
                case StructuredStatement.Block block:
                {
                    var at = LastVisibleIndex(block);
                    if (at < 0)
                    {
                        return completes ? WithRest(block) : block;
                    }

                    var items = block.Statements.ToArray();
                    items[at] = Rewrite(items[at], completes);
                    return StructuredStatementFactory.Block(items);
                }

                case StructuredStatement.If conditional:
                    return new StructuredStatement.If(
                        conditional.Condition,
                        (StructuredStatement.Block)Rewrite(conditional.Then, completes),
                        conditional.Else is { } otherwise
                            ? (StructuredStatement.Block)Rewrite(otherwise, completes)
                            : completes && rest.Count > 0 ? Copy() : null,
                        conditional.Evidence);
                case StructuredStatement.Switch selection:
                {
                    // 若任何 case 分支的 break 位于 try/using 内部，不能把 rest 搬入 try/using 内部（改变清理顺序与异常捕获）。
                    if (rest.Count > 0 && (selection.Cases.Any(item => HasBreakInsideTryOrUsing(item.Body))
                        || HasBreakInsideTryOrUsing(selection.Default)))
                    {
                        return statement;
                    }

                    var cases = selection.Cases
                        .Select(item => item with { Body = Case(item.Body) })
                        .ToArray();
                    // 没有 default（且没有显式 case 附带 IncludesDefault）：一个 case 都不中时 switch 落到底，那条路也要先执行 T。
                    var fallback = selection.Default.Statements.IsEmpty && !selection.Cases.Any(item => item.IncludesDefault)
                        ? (rest.Count > 0 ? StructuredStatementFactory.Block([.. Copy().Statements, new StructuredStatement.Break(selection.Evidence)]) : selection.Default)
                        : Case(selection.Default);
                    return selection with { Cases = [.. cases], Default = fallback };
                }

                default:
                    return completes && StructuredContinuation.CanCompleteNormally(statement)
                        ? StructuredStatementFactory.Block([statement, .. Copy().Statements])
                        : statement;
            }
        }

        /// <summary>
        /// switch 分支：先在跳出这个 switch 的每个原有 <c>break</c> 之前补 T（break 之后就是 S 的末尾），
        /// 再把尾位置上的 <c>goto L</c> 改成 <c>break</c>（跳过 T，直接到 L）；改完还能落到底的补 T 和 <c>break</c>。
        /// </summary>
        private StructuredStatement.Block Case(StructuredStatement.Block body)
        {
            var rewritten = (StructuredStatement.Block)CaseTail(BeforeBreaks(body));
            return StructuredContinuation.CanCompleteNormally(rewritten)
                ? StructuredStatementFactory.Block([.. rewritten.Statements, .. (rest.Count > 0 ? Copy().Statements : []), new StructuredStatement.Break(body.Evidence)])
                : rewritten;
        }

        private StructuredStatement CaseTail(StructuredStatement statement)
        {
            switch (statement)
            {
                case StructuredStatement.Goto jump when jump.TargetLabel == label:
                    Converted = true;
                    return new StructuredStatement.Break(jump.Evidence);
                case StructuredStatement.Block block:
                {
                    var at = LastVisibleIndex(block);
                    if (at < 0)
                    {
                        return block;
                    }

                    var items = block.Statements.ToArray();
                    items[at] = CaseTail(items[at]);
                    return StructuredStatementFactory.Block(items);
                }

                case StructuredStatement.If conditional:
                    return conditional with
                    {
                        Then = (StructuredStatement.Block)CaseTail(conditional.Then),
                        Else = conditional.Else is { } otherwise ? (StructuredStatement.Block)CaseTail(otherwise) : null
                    };
                default:
                    return statement;
            }
        }

        private static bool HasBreakInsideTryOrUsing(StructuredStatement statement, bool inTryOrUsing = false) =>
            statement switch
            {
                StructuredStatement.Break => inTryOrUsing,
                StructuredStatement.Block block => block.Statements.Any(item => HasBreakInsideTryOrUsing(item, inTryOrUsing)),
                StructuredStatement.If conditional => HasBreakInsideTryOrUsing(conditional.Then, inTryOrUsing)
                    || (conditional.Else is { } otherwise && HasBreakInsideTryOrUsing(otherwise, inTryOrUsing)),
                StructuredStatement.Using resource => HasBreakInsideTryOrUsing(resource.Body, inTryOrUsing: true),
                StructuredStatement.Try guarded => StructuredBlocks.Children(guarded).Any(child => HasBreakInsideTryOrUsing(child, inTryOrUsing: true)),
                _ => false
            };

        /// <summary>跳出外围 switch 的 break 之前补 T（嵌套循环 / switch 里的 break 归它们自己）。</summary>
        private StructuredStatement.Block BeforeBreaks(StructuredStatement.Block block) =>
            StructuredStatementFactory.Block(block.Statements.Select(BeforeBreak));

        private StructuredStatement BeforeBreak(StructuredStatement statement) =>
            statement switch
            {
                StructuredStatement.Break when rest.Count > 0 =>
                    StructuredStatementFactory.Block([.. Copy().Statements, statement]),
                StructuredStatement.Block block => BeforeBreaks(block),
                StructuredStatement.If conditional => conditional with
                {
                    Then = BeforeBreaks(conditional.Then),
                    Else = conditional.Else is { } otherwise ? BeforeBreaks(otherwise) : null
                },
                StructuredStatement.Try guarded => guarded with
                {
                    Body = BeforeBreaks(guarded.Body),
                    Handler = guarded.IsFinally || guarded.IsFault ? guarded.Handler : BeforeBreaks(guarded.Handler),
                    Catches = guarded.Catches.IsDefaultOrEmpty
                        ? guarded.Catches
                        : [.. guarded.Catches.Select(clause => clause with { Body = BeforeBreaks(clause.Body) })]
                },
                _ => statement
            };

        private StructuredStatement.Block WithRest(StructuredStatement.Block block) =>
            rest.Count == 0 ? block : StructuredStatementFactory.Block([.. block.Statements, .. Copy().Statements]);

        private StructuredStatement.Block Copy()
        {
            if (rest.Count > 0)
            {
                Copies++;
            }

            return StructuredStatementFactory.Block(rest);
        }
    }

    private static StructuredStatement? LastVisible(StructuredStatement.Block block) =>
        LastVisibleIndex(block) is var at and >= 0 ? block.Statements[at] : null;

    private static int LastVisibleIndex(StructuredStatement.Block block)
    {
        for (var index = block.Statements.Length - 1; index >= 0; index--)
        {
            if (!StructuredContinuation.IsInvisible(block.Statements[index]))
            {
                return index;
            }
        }

        return -1;
    }
}
