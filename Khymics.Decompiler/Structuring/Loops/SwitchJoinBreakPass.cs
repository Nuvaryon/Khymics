using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 把「跳到 switch 后面那一个标签」收成 <c>break</c>。
///
/// 归约/内联之后，共享收尾常紧挨在 switch 后面：<c>case N: goto L; } L: 收尾</c>。
/// 归约器按区域包块，L 可能隔着一层裸 Block；先摊平再认下一句。
/// 源码里这就是 case 做完 <c>break</c>，落到 switch 后的语句。
/// <c>goto L</c> 与 <c>break</c> 在 L 是下一句时语义相同；其它地方跳到 L 的
/// goto 不动。循环和内层 switch 里的 goto 也不动——那里的 <c>break</c>
/// 会跳出内层，不是这张表。
///
/// 判据只看「下一句是不是这个落点」，跟 Unity / metadata / 脚本无关。
/// switch 和汇合标签之间若还夹着与 default 前缀相同的赋值，那是表后落入留下的
/// 一份拷贝——default 自己已经做了再跳汇合。删掉拷贝后 <c>break</c> 才落得对。
/// </summary>
public sealed class SwitchJoinBreakPass : IControlFlowRewrite
{
    public StructuredStatement.Block Rewrite(
        StructuredStatement.Block body,
        StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        return RewriteBlock(StructuredBlocks.Flatten(body), context);
    }

    private static StructuredStatement.Block RewriteBlock(
        StructuredStatement.Block block,
        StructuredResugaringContext context)
    {
        var statements = DropDefaultJoinPrefix(StructuredBlocks.Flatten(block).Statements);
        var output = new List<StructuredStatement>(statements.Count);
        for (var index = 0; index < statements.Count; index++)
        {
            var current = RewriteNested(statements[index], context);
            if (current is StructuredStatement.Switch selection)
            {
                var convertedToBreak = false;
                if ((NextJoinLabel(statements, index, selection)
                        ?? DuplicatedPrefixJoin(statements, index, selection)) is { } join)
                {
                    var replaced = ReplaceJoinGotos(
                        DropArmJoinSuffix(selection, statements, index, join),
                        join);
                    convertedToBreak = !ReferenceEquals(replaced, selection) && AnyArmBreaksOutOfSwitch(replaced);
                    selection = replaced;
                }

                output.Add(FoldTailSliceArms(selection, statements, index));
                if (convertedToBreak)
                {
                    while (index + 1 < statements.Count
                           && StructuredContinuation.IsInvisible(statements[index + 1])
                           && !StructuredContinuation.CanCompleteNormally(statements[index + 1]))
                    {
                        index++;
                    }
                }

                continue;
            }

            output.Add(current);
        }

        return StructuredStatementFactory.Block(output);
    }

    /// <summary>
    /// <c>default: 前缀; goto L; } 前缀; L:</c> 里，表后那份前缀只应由 default
    /// 走到。别的 case <c>break</c> 再跑一遍会改错 SSA 拷贝。
    /// </summary>
    private static IReadOnlyList<StructuredStatement> DropDefaultJoinPrefix(
        IReadOnlyList<StructuredStatement> statements)
    {
        var output = new List<StructuredStatement>(statements.Count);
        for (var index = 0; index < statements.Count; index++)
        {
            output.Add(statements[index]);
            if (statements[index] is StructuredStatement.Switch selection
                && TryDefaultJoinPrefixEnd(statements, index, selection, out var labelIndex))
            {
                index = labelIndex - 1;
            }
        }

        return output;
    }

    private static bool TryDefaultJoinPrefixEnd(
        IReadOnlyList<StructuredStatement> statements,
        int switchIndex,
        StructuredStatement.Switch selection,
        out int labelIndex)
    {
        labelIndex = -1;
        var between = new List<StructuredStatement>();
        for (var index = switchIndex + 1; index < statements.Count; index++)
        {
            var statement = statements[index];
            if (StructuredContinuation.IsInvisible(statement))
            {
                continue;
            }

            if (statement is StructuredStatement.Label)
            {
                labelIndex = index;
                break;
            }

            if (statement is StructuredStatement.Goto jump)
            {
                var after = StructuredContinuation.NextVisible(statements, index);
                if (after < statements.Count
                    && statements[after] is StructuredStatement.Label target
                    && target.Name == jump.TargetLabel)
                {
                    labelIndex = after;
                    break;
                }

                return false;
            }

            between.Add(statement);
        }

        if (labelIndex < 0
            || between.Count == 0
            || statements[labelIndex] is not StructuredStatement.Label join)
        {
            return false;
        }

        var defaultWork = WorkBeforeJoin(selection.Default, join.Name);
        return defaultWork.Count > 0
            && EndsAtJoin(selection.Default, join.Name)
            && !AnyArmBreaksOutOfSwitch(selection)
            && StructuredEquality.IsPrefix(between, defaultWork);
    }

    private static bool AnyArmBreaksOutOfSwitch(StructuredStatement.Switch selection)
    {
        if (BlockBreaksOutOfCurrentSwitch(selection.Default))
        {
            return true;
        }

        if (!selection.Cases.IsDefaultOrEmpty)
        {
            foreach (var item in selection.Cases)
            {
                if (BlockBreaksOutOfCurrentSwitch(item.Body))
                {
                    return true;
                }
            }
        }

        return false;
    }

    private static bool BlockBreaksOutOfCurrentSwitch(StructuredStatement statement) =>
        statement switch
        {
            StructuredStatement.Break => true,
            StructuredStatement.Block block => !block.Statements.IsDefaultOrEmpty
                && block.Statements.Any(BlockBreaksOutOfCurrentSwitch),
            StructuredStatement.If conditional => BlockBreaksOutOfCurrentSwitch(conditional.Then)
                || (conditional.Else is { } otherwise && BlockBreaksOutOfCurrentSwitch(otherwise)),
            StructuredStatement.Using scope => BlockBreaksOutOfCurrentSwitch(scope.Body),
            StructuredStatement.Try guarded => StructuredBlocks.Children(guarded).Any(BlockBreaksOutOfCurrentSwitch),
            // 内层循环与内层 switch 自己的 break 只跳出内层，不落到外层 switch 之后的 between。
            _ => false
        };

    private static List<StructuredStatement> WorkBeforeJoin(
        StructuredStatement.Block body,
        string join)
    {
        var work = new List<StructuredStatement>();
        foreach (var statement in StructuredBlocks.Flatten(body).Statements)
        {
            if (StructuredContinuation.IsInvisible(statement))
            {
                continue;
            }

            work.Add(statement);
        }

        if (work.Count > 0
            && (work[^1] is StructuredStatement.Goto jump && jump.TargetLabel == join
                || work[^1] is StructuredStatement.Break))
        {
            work.RemoveAt(work.Count - 1);
        }

        var gotoAt = work.FindIndex(item =>
            item is StructuredStatement.Goto jumpTo && jumpTo.TargetLabel == join);
        if (gotoAt >= 0)
        {
            work.RemoveRange(gotoAt, work.Count - gotoAt);
        }

        return work;
    }

    private static bool EndsAtJoin(StructuredStatement.Block body, string join)
    {
        var statements = StructuredBlocks.Flatten(body).Statements;
        for (var index = statements.Length - 1; index >= 0; index--)
        {
            var statement = statements[index];
            if (StructuredContinuation.IsInvisible(statement))
            {
                continue;
            }

            return statement is StructuredStatement.Goto jump
                    && jump.TargetLabel == join
                || statement is StructuredStatement.Break;
        }

        return false;
    }

    private static bool HasTopLevelGoto(StructuredStatement.Block body, string join) =>
        StructuredBlocks.Flatten(body).Statements.Any(statement =>
            statement is StructuredStatement.Goto jump && jump.TargetLabel == join);

    /// <summary>
    /// 表后第一枚真标签 L 若正是 switch 里的 <c>goto</c> 目标，L 就是汇合。
    /// 前面的 If/赋值是汇合前缀（恢复购买早退、SSA 拷贝），不是「有意跳过」。
    /// IL2CPP/clang 常把空 case 直接接到前缀之后；源码里那就是 <c>break</c>。
    /// 只认第一枚标签，避免把更后面的中途入口收成汇合。
    /// </summary>
    private static string? DuplicatedPrefixJoin(
        IReadOnlyList<StructuredStatement> statements,
        int switchIndex,
        StructuredStatement.Switch selection)
    {
        var between = new List<StructuredStatement>();
        for (var index = switchIndex + 1; index < statements.Count; index++)
        {
            var statement = statements[index];
            if (StructuredContinuation.IsInvisible(statement))
            {
                continue;
            }

            if (statement is StructuredStatement.Label label)
            {
                var after = StructuredContinuation.NextVisible(statements, index);
                if (after < statements.Count && statements[after] is StructuredStatement.Label)
                {
                    continue;
                }

                // `break` 落到前缀之后只有顺着前缀直落才到得了 L。前缀以 return / throw 收尾时
                // L 是别处（case 里的循环、独立的中途入口）挂在方法末尾的代码，不是这张表的汇合。
                return between.Count > 0
                    && FallsThroughToLabel(between)
                    && SwitchGoesTo(selection, label.Name)
                    && AllJoinGotosAreTopLevelTrailing(selection, label.Name)
                    && AllJoinGotosMatchFullBetween(selection, between, label.Name)
                    ? label.Name
                    : null;
            }

            if (statement is StructuredStatement.Goto jump)
            {
                var after = StructuredContinuation.NextVisible(statements, index);
                if (after < statements.Count
                    && statements[after] is StructuredStatement.Label target
                    && target.Name == jump.TargetLabel)
                {
                    return between.Count > 0
                        && SwitchGoesTo(selection, jump.TargetLabel)
                        && AllJoinGotosAreTopLevelTrailing(selection, jump.TargetLabel)
                        && AllJoinGotosMatchFullBetween(selection, between, jump.TargetLabel)
                        ? jump.TargetLabel
                        : null;
                }

                return null;
            }

            between.Add(statement);
        }

        return null;
    }

    private static bool FallsThroughToLabel(IReadOnlyList<StructuredStatement> between) =>
        between.Count == 0 || FallsThrough(between[^1]);

    /// <summary>这条语句执行完是否可能直落到下一句。</summary>
    private static bool FallsThrough(StructuredStatement statement) =>
        StructuredContinuation.CanCompleteNormally(statement);

    private static bool AllJoinGotosAreTopLevelTrailing(StructuredStatement.Switch selection, string join) =>
        ArmGotosAreTopLevelTrailing(selection.Default, join)
        && selection.Cases.All(item => ArmGotosAreTopLevelTrailing(item.Body, join));

    private static bool AllJoinGotosMatchFullBetween(
        StructuredStatement.Switch selection,
        IReadOnlyList<StructuredStatement> between,
        string join) =>
        ArmMatchesFullBetween(selection.Default, between, join)
        && selection.Cases.All(item => ArmMatchesFullBetween(item.Body, between, join));

    private static bool ArmMatchesFullBetween(
        StructuredStatement.Block body,
        IReadOnlyList<StructuredStatement> between,
        string join)
    {
        var flattened = StructuredBlocks.Flatten(body);
        if (!HasTopLevelGoto(flattened, join))
        {
            return true;
        }

        var work = WorkBeforeJoin(flattened, join);
        return StructuredEquality.CommonSuffixLength(work, between) == between.Count;
    }

    private static bool ArmGotosAreTopLevelTrailing(StructuredStatement.Block arm, string join)
    {
        var total = 0;
        WalkGotos(arm, jump =>
        {
            if (jump.TargetLabel == join)
            {
                total++;
            }
        });
        if (total == 0)
        {
            return true;
        }

        if (total > 1)
        {
            return false;
        }

        var flattened = StructuredBlocks.Flatten(arm).Statements;
        for (var index = flattened.Length - 1; index >= 0; index--)
        {
            var statement = flattened[index];
            if (StructuredContinuation.IsInvisible(statement))
            {
                continue;
            }

            return statement is StructuredStatement.Goto jump && jump.TargetLabel == join;
        }

        return false;
    }

    private static bool SwitchGoesTo(StructuredStatement.Switch selection, string join) =>
        EndsAtJoin(selection.Default, join)
        || selection.Cases.Any(item => EndsAtJoin(item.Body, join))
        || ContainsGoto(selection, join);

    private static bool ContainsGoto(StructuredStatement statement, string join) =>
        statement switch
        {
            StructuredStatement.Goto jump => jump.TargetLabel == join,
            StructuredStatement.Block block =>
                block.Statements.Any(item => ContainsGoto(item, join)),
            _ => StructuredBlocks.Children(statement).Any(child => ContainsGoto(child, join))
        };

    private static StructuredStatement.Switch DropArmJoinSuffix(
        StructuredStatement.Switch selection,
        IReadOnlyList<StructuredStatement> statements,
        int switchIndex,
        string join)
    {
        var between = VisibleBetween(statements, switchIndex, join);
        if (between.Count == 0)
        {
            return selection;
        }

        return selection with
        {
            Cases =
            [
                .. selection.Cases.Select(item => item with
                {
                    Body = DropMatchingSuffix(item.Body, between, join)
                })
            ],
            Default = DropMatchingSuffix(selection.Default, between, join)
        };
    }

    private static List<StructuredStatement> VisibleBetween(
        IReadOnlyList<StructuredStatement> statements,
        int switchIndex,
        string join)
    {
        var between = new List<StructuredStatement>();
        for (var index = switchIndex + 1; index < statements.Count; index++)
        {
            var statement = statements[index];
            if (StructuredContinuation.IsInvisible(statement))
            {
                continue;
            }

            if (statement is StructuredStatement.Label label && label.Name == join)
            {
                break;
            }

            if (statement is StructuredStatement.Goto jump && jump.TargetLabel == join)
            {
                break;
            }

            between.Add(statement);
        }

        return between;
    }

    private static StructuredStatement.Block DropMatchingSuffix(
        StructuredStatement.Block body,
        IReadOnlyList<StructuredStatement> between,
        string join)
    {
        var flattened = StructuredBlocks.Flatten(body);
        var work = WorkBeforeJoin(flattened, join);
        var drop = StructuredEquality.CommonSuffixLength(work, between);
        if (!HasTopLevelGoto(flattened, join) || drop != between.Count)
        {
            return body;
        }

        var statements = flattened.Statements;
        var cut = -1;
        for (var index = 0; index < statements.Length; index++)
        {
            if (statements[index] is StructuredStatement.Goto jump
                && jump.TargetLabel == join)
            {
                cut = index;
                break;
            }
        }

        if (cut < 0)
        {
            return body;
        }

        var before = new List<StructuredStatement>();
        var remaining = drop;
        for (var index = cut - 1; index >= 0; index--)
        {
            var statement = statements[index];
            if (StructuredContinuation.IsInvisible(statement))
            {
                before.Add(statement);
                continue;
            }

            if (remaining > 0)
            {
                remaining--;
                continue;
            }

            before.Add(statement);
        }

        before.Reverse();
        before.AddRange(statements.Skip(cut));
        return StructuredStatementFactory.Block(before);
    }

    /// <summary>
    /// 离开 switch 后马上执行的那条边。下一句标签总是汇合。
    /// 下一句 <c>goto L; L:</c> 是内联留下的跳板——<c>break</c> 落到它再进 L，
    /// 和 case 里的 <c>goto L</c> 相同；随后清理会把跳板删掉。
    /// 下一句单独一个 <c>goto L</c>、后面不是 <c>L:</c> 时，只有 default
    /// 也跳 L 才认，以免把某条 case 体当成汇合。
    /// </summary>
    private static string? NextJoinLabel(
        IReadOnlyList<StructuredStatement> statements,
        int index,
        StructuredStatement.Switch selection)
    {
        var next = StructuredContinuation.NextVisible(statements, index);
        if (next >= statements.Count)
        {
            return null;
        }

        if (statements[next] is StructuredStatement.Label label)
        {
            return label.Name;
        }

        if (statements[next] is not StructuredStatement.Goto jump)
        {
            return null;
        }

        var after = StructuredContinuation.NextVisible(statements, next);
        if (after < statements.Count
            && statements[after] is StructuredStatement.Label target
            && target.Name == jump.TargetLabel)
        {
            return jump.TargetLabel;
        }

        return EndsWithGoto(selection.Default, jump.TargetLabel)
            ? jump.TargetLabel
            : null;
    }

    private static bool EndsWithGoto(StructuredStatement.Block body, string label) =>
        body.Statements.Length > 0
        && body.Statements[^1] is StructuredStatement.Goto jump
        && jump.TargetLabel == label;

    private static StructuredStatement.Switch ReplaceJoinGotos(
        StructuredStatement.Switch selection,
        string join) =>
        selection with
        {
            Cases =
            [
                .. selection.Cases.Select(item => item with
                {
                    Body = ReplaceGotoWithBreak(item.Body, join)
                })
            ],
            Default = ReplaceGotoWithBreak(selection.Default, join)
        };

    private static StructuredStatement.Block ReplaceGotoWithBreak(
        StructuredStatement.Block block,
        string join)
    {
        var output = new List<StructuredStatement>(block.Statements.Length);
        foreach (var statement in block.Statements)
        {
            output.Add(ReplaceGotoWithBreakNested(statement, join));
        }

        return StructuredStatementFactory.Block(output);
    }

    private static StructuredStatement ReplaceGotoWithBreakNested(
        StructuredStatement statement,
        string join) =>
        statement switch
        {
            StructuredStatement.Goto jump when jump.TargetLabel == join =>
                new StructuredStatement.Break(jump.Evidence),
            StructuredStatement.Block block => ReplaceGotoWithBreak(block, join),
            StructuredStatement.If conditional => conditional with
            {
                Then = ReplaceGotoWithBreak(conditional.Then, join),
                Else = conditional.Else is { } otherwise
                    ? ReplaceGotoWithBreak(otherwise, join)
                    : null
            },
            StructuredStatement.Try guarded => guarded with
            {
                Body = ReplaceGotoWithBreak(guarded.Body, join),
                Handler = guarded.IsFinally ? guarded.Handler : ReplaceGotoWithBreak(guarded.Handler, join),
                Catches = guarded.Catches.IsDefaultOrEmpty
                    ? guarded.Catches
                    : [.. guarded.Catches.Select(clause => clause with { Body = ReplaceGotoWithBreak(clause.Body, join) })]
                // C# 禁止在 finally 内 break 跳出外层 switch，因此不改写 guarded.Finally。
            },
            StructuredStatement.Using resource => resource with
            {
                Body = ReplaceGotoWithBreak(resource.Body, join)
            },
            _ => statement
        };

    /// <summary>
    /// jump table 槽落到共享收尾中段时，clang 常把那一段收尾抄进 case。
    /// 整臂没有跳到表外的 goto，体又是收尾的切片（或互反 if、带
    /// <c>return</c> 的收尾拷贝），源码就是空 case + <c>break</c>。
    /// 单条赋值不算切片，避免把碰巧同形的真实 case 体收掉。
    /// </summary>
    private static StructuredStatement.Switch FoldTailSliceArms(
        StructuredStatement.Switch selection,
        IReadOnlyList<StructuredStatement> statements,
        int switchIndex)
    {
        var tail = new List<StructuredStatement>();
        var tailLabels = new HashSet<string>(StringComparer.Ordinal);
        for (var index = switchIndex + 1; index < statements.Count; index++)
        {
            if (statements[index] is StructuredStatement.Label label)
            {
                tailLabels.Add(label.Name);
            }

            if (!StructuredContinuation.IsInvisible(statements[index]))
            {
                tail.Add(statements[index]);
            }
        }

        if (tail.Count == 0)
        {
            return selection;
        }

        return selection with
        {
            Cases =
            [
                .. selection.Cases.Select(item => item with
                {
                    Body = FoldIfTailSlice(item.Body, tail, tailLabels)
                })
            ],
            Default = FoldIfTailSlice(selection.Default, tail, tailLabels)
        };
    }

    private static StructuredStatement.Block FoldIfTailSlice(
        StructuredStatement.Block body,
        IReadOnlyList<StructuredStatement> tail,
        IReadOnlySet<string> tailLabels)
    {
        if (HasForeignGoto(body, tailLabels))
        {
            return body;
        }

        var work = WorkWithoutTrailingTailGotos(body, tailLabels);
        var peeled = false;
        while (work.Count > 0)
        {
            if (TryInvertedIfGotoSlice(
                    StructuredStatementFactory.Block(work),
                    tail,
                    tailLabels,
                    out var prefix))
            {
                peeled = true;
                work = prefix.Count == 0 || StructuredEquality.ContainsSlice(prefix, tail)
                    ? []
                    : prefix;
                continue;
            }

            if (TryDropTailDiamondIf(work, tail, tailLabels, out work))
            {
                peeled = true;
                continue;
            }

            if (TryInvertedIfTerminalSlice(work, tail, out work))
            {
                peeled = true;
                continue;
            }

            if (TryFullTailCopyIf(work, tail, out work))
            {
                peeled = true;
                continue;
            }

            if (TryPeelTailSuffix(work, tail, out work))
            {
                peeled = true;
                continue;
            }

            if (IsTailSlice(work, tail)
                || peeled
                    && work.Count == 1
                    && StructuredEquality.ContainsSlice(work, tail))
            {
                return StructuredStatementFactory.Block(
                    [new StructuredStatement.Break(body.Evidence)]);
            }

            break;
        }

        if (work.Count == 0)
        {
            return peeled
                ? StructuredStatementFactory.Block(
                    [new StructuredStatement.Break(body.Evidence)])
                : body;
        }

        if (peeled)
        {
            work.Add(new StructuredStatement.Break(body.Evidence));
            return StructuredStatementFactory.Block(work);
        }

        return body;
    }

    /// <summary>
    /// 两条以上、一条 <c>If</c>、或一条调用/表达式：都够当「从收尾抄来的切片」。
    /// 单条赋值不算——SSA 拷贝太容易碰巧同形。
    /// </summary>
    private static bool IsTailSlice(
        IReadOnlyList<StructuredStatement> work,
        IReadOnlyList<StructuredStatement> tail) =>
        work.Count > 0
        && (work.Count >= 2
            || work[0] is StructuredStatement.If
            || work[0] is StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Expression
            })
        && StructuredEquality.ContainsSlice(work, tail);

    /// <summary>
    /// <c>if (c) { 收尾切片; goto L }</c> 是 jump table 把一段收尾抄进 case、
    /// 再跳回切片之后的汇合。源码就是 <c>break</c> 进整段收尾。
    /// </summary>
    private static bool TryDropTailDiamondIf(
        List<StructuredStatement> work,
        IReadOnlyList<StructuredStatement> tail,
        IReadOnlySet<string> tailLabels,
        out List<StructuredStatement> remaining)
    {
        remaining = work;
        if (work.Count == 0)
        {
            return false;
        }

        // 仅当该 if 位于 work 末尾（没有后续会被 `goto join` 绕过的语句）且条件无副作用/不抛异常时才可安全删去。
        var index = work.Count - 1;
        if (work[index] is not StructuredStatement.If { Else: null } guard
            || !IsPureAndNonThrowing(guard.Condition)
            || TrailingGotoTarget(guard.Then) is not { } join
            || !tailLabels.Contains(join))
        {
            return false;
        }

        var thenWork = WorkWithoutTrailingTailGotos(guard.Then, tailLabels);
        if (thenWork.Count == 0
            || thenWork.Count < 2 && thenWork[0] is not StructuredStatement.If
            || !StructuredEquality.ContainsSlice(thenWork, tail))
        {
            return false;
        }

        remaining = work.Take(index).ToList();
        return true;
    }

    private static bool IsPureAndNonThrowing(SemanticExpression expression) =>
        SemanticExpressionWalk.All(expression).All(node => node switch
        {
            SemanticExpression.Constant or SemanticExpression.Local or SemanticExpression.Parameter => true,
            SemanticExpression.Binary { Operator: not ("/" or "%" or "/u" or "%u" or "sdiv" or "udiv" or "srem" or "urem" or "div.un" or "rem.un") } => true,
            SemanticExpression.Unary
            {
                Operator: not ("++" or "--" or "post++" or "post--" or "pre_inc" or "post_inc" or "pre_dec" or "post_dec"
                    or "cast" or "checked_cast" or "unbox" or "unbox_any" or "box" or "*" or "deref" or "&" or "address_of" or "addressof" or "ref")
            } => true,
            SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.Parameter { Index: -1 } } => true,
            SemanticExpression.Field { IsStatic: false, Receiver: { Type: TypeConstraint.ManagedValue } } => true,
            SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect" or "Default" } => true,
            _ => false
        });

    private static string? TrailingGotoTarget(StructuredStatement.Block block)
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

        return visible.Count > 0 && visible[^1] is StructuredStatement.Goto jump
            ? jump.TargetLabel
            : null;
    }

    private static bool HasForeignGoto(
        StructuredStatement.Block body,
        IReadOnlySet<string> tailLabels)
    {
        var foreign = false;
        WalkGotos(body, jump =>
        {
            if (!tailLabels.Contains(jump.TargetLabel))
            {
                foreign = true;
            }
        });
        return foreign;
    }

    /// <summary>
    /// <c>if (c) { 收尾切片; return } 另一臂</c> 对表后
    /// <c>if (!c) { 另一臂 } 收尾切片; return</c>。
    /// 编译器把极性翻过来抄进 case；源码是 <c>break</c> 进整段收尾。
    /// </summary>
    private static bool TryInvertedIfTerminalSlice(
        List<StructuredStatement> work,
        IReadOnlyList<StructuredStatement> tail,
        out List<StructuredStatement> remaining)
    {
        remaining = work;
        for (var index = 0; index < work.Count; index++)
        {
            if (work[index] is not StructuredStatement.If { Else: null } guard)
            {
                continue;
            }

            var thenWork = WorkWithoutTrailingTailGotos(
                guard.Then,
                new HashSet<string>(StringComparer.Ordinal));
            if (!IsTailSlice(thenWork, tail))
            {
                continue;
            }

            var after = WorkWithoutTrailingTailGotos(
                StructuredStatementFactory.Block(work.Skip(index + 1).ToList()),
                new HashSet<string>(StringComparer.Ordinal));
            if (!HasInvertedIfFollowedBy(guard.Condition, after, thenWork, tail))
            {
                continue;
            }

            remaining = work.Take(index).ToList();
            return true;
        }

        return false;
    }

    /// <summary>
    /// <c>if (c) { 整段收尾 }</c> 且 if 之后再没有可见语句：两条极性都落到
    /// 同一份收尾（then 抄一遍，!c 落到表后）。源码就是 <c>break</c>。
    /// then 必须是整段表后，不能只是后缀——否则 c 为真时会多跑前缀。
    /// </summary>
    private static bool TryFullTailCopyIf(
        List<StructuredStatement> work,
        IReadOnlyList<StructuredStatement> tail,
        out List<StructuredStatement> remaining)
    {
        remaining = work;
        var visibleTail = VisibleStatements(tail);
        for (var index = 0; index < work.Count; index++)
        {
            if (work[index] is not StructuredStatement.If { Else: null } guard)
            {
                continue;
            }

            var after = WorkWithoutTrailingTailGotos(
                StructuredStatementFactory.Block(work.Skip(index + 1).ToList()),
                new HashSet<string>(StringComparer.Ordinal));
            if (after.Count > 0)
            {
                continue;
            }

            var thenWork = WorkWithoutTrailingTailGotos(
                guard.Then,
                new HashSet<string>(StringComparer.Ordinal));
            if (thenWork.Count != visibleTail.Count
                || !IsTailSlice(thenWork, tail)
                || !StructuredEquality.IsSuffix(thenWork, visibleTail))
            {
                continue;
            }

            remaining = work.Take(index).ToList();
            return true;
        }

        return false;
    }

    private static bool HasInvertedIfFollowedBy(
        SemanticExpression condition,
        IReadOnlyList<StructuredStatement> invertedThen,
        IReadOnlyList<StructuredStatement> following,
        IReadOnlyList<StructuredStatement> tail)
    {
        if (FindInvertedIfFollowedBy(
                condition,
                invertedThen,
                following,
                VisibleStatements(tail)))
        {
            return true;
        }

        foreach (var statement in tail)
        {
            if (statement is StructuredStatement.If nested
                && (HasInvertedIfFollowedBy(
                        condition,
                        invertedThen,
                        following,
                        nested.Then.Statements)
                    || nested.Else is { } otherwise
                        && HasInvertedIfFollowedBy(
                            condition,
                            invertedThen,
                            following,
                            otherwise.Statements)))
            {
                return true;
            }

            if (statement is StructuredStatement.Block block
                && HasInvertedIfFollowedBy(
                    condition,
                    invertedThen,
                    following,
                    block.Statements))
            {
                return true;
            }
        }

        return false;
    }

    private static bool FindInvertedIfFollowedBy(
        SemanticExpression condition,
        IReadOnlyList<StructuredStatement> invertedThen,
        IReadOnlyList<StructuredStatement> following,
        IReadOnlyList<StructuredStatement> visible)
    {
        for (var index = 0; index < visible.Count; index++)
        {
            if (visible[index] is not StructuredStatement.If { Else: null } inverted
                || !StructuredEquality.SameInverted(condition, inverted.Condition))
            {
                continue;
            }

            var then = WorkWithoutTrailingTailGotos(
                inverted.Then,
                new HashSet<string>(StringComparer.Ordinal));
            if (!InvertedThenMatches(invertedThen, then))
            {
                continue;
            }

            var rest = visible.Skip(index + 1).ToList();
            if (following.Count == 0
                || StructuredEquality.IsPrefix(following, rest)
                    && (following.Count == rest.Count
                        || AlwaysTransfersLast(following)))
            {
                return true;
            }
        }

        return false;
    }

    private static bool InvertedThenMatches(
        IReadOnlyList<StructuredStatement> copied,
        IReadOnlyList<StructuredStatement> then)
    {
        if (copied.Count == 0)
        {
            return true;
        }

        if (copied.Count == then.Count && StructuredEquality.IsPrefix(copied, then))
        {
            return true;
        }

        return copied.Count >= 2 && StructuredEquality.ContainsSlice(copied, then);
    }

    private static bool AlwaysTransfersLast(IReadOnlyList<StructuredStatement> statements) =>
        statements.Count > 0 && !StructuredContinuation.CanCompleteNormally(statements[^1]);

    private static List<StructuredStatement> VisibleStatements(
        IReadOnlyList<StructuredStatement> statements)
    {
        var visible = new List<StructuredStatement>();
        foreach (var statement in statements)
        {
            if (statement is StructuredStatement.Label
                || StructuredContinuation.IsInvisible(statement))
            {
                continue;
            }

            visible.Add(statement);
        }

        return visible;
    }

    /// <summary>
    /// 最长的真后缀是表后切片：前面是 case 独有工作，后面是抄来的收尾（常带
    /// <c>return</c>）。源码是独有工作 + <c>break</c>，收尾只留一份在表后。
    /// </summary>
    private static bool TryPeelTailSuffix(
        List<StructuredStatement> work,
        IReadOnlyList<StructuredStatement> tail,
        out List<StructuredStatement> remaining)
    {
        remaining = work;
        for (var start = 1; start < work.Count; start++)
        {
            var suffix = work.Skip(start).ToList();
            if (!IsTailSlice(suffix, tail))
            {
                continue;
            }

            remaining = work.Take(start).ToList();
            return true;
        }

        return false;
    }

    private static void WalkGotos(StructuredStatement statement, Action<StructuredStatement.Goto> visit)
    {
        switch (statement)
        {
            case StructuredStatement.Goto jump:
                visit(jump);
                return;
            case StructuredStatement.Block block:
                foreach (var child in block.Statements)
                {
                    WalkGotos(child, visit);
                }

                return;
            default:
                foreach (var child in StructuredBlocks.Children(statement))
                {
                    WalkGotos(child, visit);
                }

                return;
        }
    }

    private static List<StructuredStatement> WorkWithoutTrailingTailGotos(
        StructuredStatement.Block body,
        IReadOnlySet<string> tailLabels)
    {
        var work = new List<StructuredStatement>();
        foreach (var statement in StructuredBlocks.Flatten(body).Statements)
        {
            if (StructuredContinuation.IsInvisible(statement)
                || statement is StructuredStatement.Label)
            {
                continue;
            }

            work.Add(statement);
        }

        while (work.Count > 0
            && (work[^1] is StructuredStatement.Break
                || work[^1] is StructuredStatement.Goto jump
                    && tailLabels.Contains(jump.TargetLabel)))
        {
            work.RemoveAt(work.Count - 1);
        }

        return work;
    }

    private static bool TryInvertedIfGotoSlice(
        StructuredStatement.Block body,
        IReadOnlyList<StructuredStatement> tail,
        IReadOnlySet<string> tailLabels,
        out List<StructuredStatement> prefix)
    {
        prefix = [];
        var visible = new List<StructuredStatement>();
        foreach (var statement in StructuredBlocks.Flatten(body).Statements)
        {
            if (StructuredContinuation.IsInvisible(statement)
                || statement is StructuredStatement.Label)
            {
                continue;
            }

            visible.Add(statement);
        }

        for (var index = 0; index < visible.Count; index++)
        {
            if (visible[index] is not StructuredStatement.If { Else: null } guard
                || SoleGotoTarget(guard.Then) is not { } join
                || !tailLabels.Contains(join))
            {
                continue;
            }

            var suffix = visible.Skip(index + 1).ToList();
            if (suffix.Count == 0
                && visible.Count == 1)
            {
                continue;
            }

            // 前缀不必出现在表后 if 正前方：那是 case 自己的活，或更早一段收尾拷贝。
            // 只认互反 if + 后缀；前缀留给调用方决定是切片还是独有工作。
            if (HasInvertedIf([], guard.Condition, suffix, tail))
            {
                prefix = visible.Take(index).ToList();
                return true;
            }
        }

        return false;
    }

    private static string? SoleGotoTarget(StructuredStatement.Block block)
    {
        var statements = StructuredBlocks.Flatten(block).Statements;
        StructuredStatement.Goto? jump = null;
        foreach (var statement in statements)
        {
            if (StructuredContinuation.IsInvisible(statement))
            {
                continue;
            }

            if (statement is StructuredStatement.Goto found && jump is null)
            {
                jump = found;
                continue;
            }

            return null;
        }

        return jump?.TargetLabel;
    }

    private static bool HasInvertedIf(
        IReadOnlyList<StructuredStatement> prefix,
        SemanticExpression condition,
        IReadOnlyList<StructuredStatement> suffix,
        IReadOnlyList<StructuredStatement> tail)
    {
        var visible = new List<StructuredStatement>();
        foreach (var statement in tail)
        {
            if (statement is StructuredStatement.Label
                || StructuredContinuation.IsInvisible(statement))
            {
                continue;
            }

            visible.Add(statement);
        }

        if (FindInvertedIf(prefix, condition, suffix, visible))
        {
            return true;
        }

        foreach (var statement in tail)
        {
            if (statement is StructuredStatement.If nested
                && (HasInvertedIf(prefix, condition, suffix, nested.Then.Statements)
                    || nested.Else is { } otherwise
                        && HasInvertedIf(prefix, condition, suffix, otherwise.Statements)))
            {
                return true;
            }

            if (statement is StructuredStatement.Block block
                && HasInvertedIf(prefix, condition, suffix, block.Statements))
            {
                return true;
            }
        }

        return false;
    }

    private static bool FindInvertedIf(
        IReadOnlyList<StructuredStatement> prefix,
        SemanticExpression condition,
        IReadOnlyList<StructuredStatement> suffix,
        IReadOnlyList<StructuredStatement> visible)
    {
        for (var start = 0; start + prefix.Count < visible.Count; start++)
        {
            var matched = true;
            for (var index = 0; index < prefix.Count; index++)
            {
                if (!StructuredEquality.SameStatement(prefix[index], visible[start + index]))
                {
                    matched = false;
                    break;
                }
            }

            if (!matched
                || visible[start + prefix.Count] is not StructuredStatement.If
                {
                    Else: null
                } inverted
                || !StructuredEquality.SameInverted(condition, inverted.Condition))
            {
                continue;
            }

            var then = WorkWithoutTrailingTailGotos(
                inverted.Then,
                new HashSet<string>(StringComparer.Ordinal));
            if (suffix.Count == then.Count
                && (suffix.Count == 0 || StructuredEquality.IsPrefix(suffix, then)))
            {
                return true;
            }
        }

        return false;
    }

    private static StructuredStatement RewriteNested(
        StructuredStatement statement,
        StructuredResugaringContext context) =>
        StructuredRewrite.MapBlocks(statement, inner => RewriteBlock(inner, context));
}
