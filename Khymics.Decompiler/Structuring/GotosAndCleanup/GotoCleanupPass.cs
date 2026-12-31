using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 去掉「跳到下一句」的 goto 和没人跳的标签。
///
/// 结构化失败时回退出来的形态是一块一个标签、块末一条 goto，即使两块本来就是顺序执行：
/// <c>goto B2; B2: ;</c>。这在语义上等于什么都没写，却占掉回退方法里大半的行数，也让人看不出
/// 哪几段其实是一条直线。跳转目标紧跟在后面时删掉那条 goto，再删掉随之无人引用的标签，
/// 剩下的 goto 就都是真的控制流转移了。
///
/// 落在分支尾部的同类 goto 一并处理：<c>if (c) { goto A; } else { goto B; } B: ;</c>
/// 收成 <c>if (c) { goto A; }</c>。循环体与 switch 分支不动——那里的块尾跳转
/// 承担着 break/continue 的位置，形状不同，另有 pass 负责。
/// </summary>
public sealed partial class GotoCleanupPass(bool sharedTailsOnly = false) : IControlFlowRewrite
{
    public bool SharedTailsOnly { get; } = sharedTailsOnly;

    public StructuredStatement.Block Rewrite(
        StructuredStatement.Block body,
        StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        if (SharedTailsOnly)
        {
            return RewriteSharedTails(body, StructuredDuplicationBudget.For(context, body));
        }

        body = StructuredBlocks.Flatten(body);
        // 先删「跳到下一句」的 goto：那种中转点靠删 goto 就没了，抢先改跳终点反而会把
        // 本可删掉的一条 goto 变成真跳转。剩下的中转点才是从远处跳进来的，需要转发。
        var budget = StructuredDuplicationBudget.For(context, body);
        var cleaned = RecoverRetestLoops(DropSkipGotos(DropFallthroughGotos(body), budget));
        cleaned = RecoverRetestLoops(
            DropSkipGotos(DropFallthroughGotos(ShortCircuitForwarding(cleaned)), budget));
        cleaned = RecoverRetestLoops(
            DropSkipGotos(DropFallthroughGotos(ExpandDispatchLabels(cleaned)), budget));
        cleaned = RecoverRetestLoops(
            DropSkipGotos(DropFallthroughGotos(InlineSharedGotoTails(cleaned, budget)), budget));
        cleaned = DropUnreachable(cleaned);
        var referenced = new HashSet<string>();
        CollectTargets(cleaned, referenced);
        return DropUnusedLabels(cleaned, referenced);
    }

    /// <summary>
    /// 只抄共享尾巴 / 空标签别名，不动 skip-goto 反转。latch-for 之后再跑
    /// 完整 <see cref="Rewrite"/> 会把 <c>if (c) goto case</c> 收成 else，毁掉
    /// 刚收好的 counted for。
    /// </summary>
    public static StructuredStatement.Block RewriteSharedTails(StructuredStatement.Block body) =>
        RewriteSharedTails(body, budget: null);

    /// <param name="budget">本方法的累计抄写额度；为空时不限（单测直接调用）。</param>
    internal static StructuredStatement.Block RewriteSharedTails(
        StructuredStatement.Block body,
        StructuredDuplicationBudget? budget)
    {
        ArgumentNullException.ThrowIfNull(body);
        body = StructuredBlocks.Flatten(body);
        var cleaned = AliasStackedLabels(body);
        for (var pass = 0; pass < 8; pass++)
        {
            var inlined = InlineContinueTails(cleaned, budget);
            if (ReferenceEquals(inlined, cleaned))
            {
                break;
            }

            cleaned = AliasStackedLabels(StructuredBlocks.Flatten(inlined));
        }

        cleaned = DropUnreachable(cleaned);
        var referenced = new HashSet<string>();
        CollectTargets(cleaned, referenced);
        return DropUnusedLabels(cleaned, referenced);
    }

    private static StructuredStatement.Block AliasStackedLabels(StructuredStatement.Block block)
    {
        var aliases = new Dictionary<string, string>(StringComparer.Ordinal);
        CollectStackedAliases(block, aliases);
        return aliases.Count == 0 ? block : RedirectGotos(block, aliases);
    }

    private static void CollectStackedAliases(
        StructuredStatement.Block block,
        IDictionary<string, string> aliases)
    {
        for (var index = 0; index < block.Statements.Length; index++)
        {
            if (block.Statements[index] is not StructuredStatement.Label label)
            {
                continue;
            }

            var next = StructuredContinuation.NextVisible(block.Statements, index);
            if (next < block.Statements.Length
                && block.Statements[next] is StructuredStatement.Label alias
                && label.Name != alias.Name)
            {
                aliases[label.Name] = alias.Name;
            }
        }

        foreach (var statement in block.Statements)
        {
            foreach (var nested in StructuredBlocks.Children(statement))
            {
                CollectStackedAliases(nested, aliases);
            }
        }
    }

    /// <param name="Scope">标签处 break / continue 的归属：抄到 goto 处时自由跳转得落到同一个结构。</param>
    private sealed record ContinueTail(
        ImmutableArray<StructuredStatement> Body,
        StructuredStatement Exit,
        bool RemoveLabel,
        JumpScope Scope)
    {
        public FreeJumps Free { get; } = FreeJumps.Of([.. Body, Exit]);
    }

    private static StructuredStatement.Block InlineContinueTails(
        StructuredStatement.Block block,
        StructuredDuplicationBudget? budget)
    {
        var incoming = new Dictionary<string, int>(StringComparer.Ordinal);
        CountGotos(block, incoming);
        var tails = new Dictionary<string, ContinueTail>(StringComparer.Ordinal);
        CollectContinueTails(block, incoming, tails);
        // 抄进 try 体里会改变哪个 catch 接住异常的尾巴不抄（见 StructuredTryScope）。
        foreach (var name in tails.Keys.ToArray())
        {
            if (StructuredTryScope.CopyEntersTry(block, name, [.. tails[name].Body, tails[name].Exit]))
            {
                tails.Remove(name);
            }
        }

        if (tails.Count == 0)
        {
            return block;
        }

        return WithinCumulativeBudget(
            block,
            tails,
            incoming,
            tail => tail.Body.Sum(StructuredDuplicationBudget.Count) + StructuredDuplicationBudget.Count(tail.Exit),
            tail => tail.RemoveLabel,
            budget,
            selected => ExpandContinueTailsOnce(block, selected));
    }

    private static StructuredStatement.Block ExpandContinueTailsOnce(
        StructuredStatement.Block block,
        Dictionary<string, ContinueTail> tails)
    {
        var expanded = ExpandContinueTails(block, tails);
        var remaining = new Dictionary<string, int>(StringComparer.Ordinal);
        CountGotos(expanded, remaining);
        var removable = new Dictionary<string, ContinueTail>(StringComparer.Ordinal);
        foreach (var (name, tail) in tails)
        {
            removable[name] = tail with
            {
                RemoveLabel = tail.RemoveLabel && remaining.GetValueOrDefault(name) == 0
            };
        }

        return RemoveContinueTails(expanded, removable, remaining);
    }

    private static void CollectContinueTails(
        StructuredStatement.Block block,
        IReadOnlyDictionary<string, int> incoming,
        Dictionary<string, ContinueTail> tails,
        bool insideLoop = false,
        JumpScope scope = default)
    {
        var statements = block.Statements;
        for (var index = 0; index < statements.Length; index++)
        {
            if (statements[index] is not StructuredStatement.Label label
                || !incoming.TryGetValue(label.Name, out var count)
                || count < 1
                || !TryParseContinueTail(statements, index, incoming, insideLoop, out var body, out var exit)
                || tails.ContainsKey(label.Name))
            {
                continue;
            }

            tails[label.Name] = new ContinueTail(
                body,
                exit,
                OnlyReachedByGoto(statements, index),
                scope);
        }

        foreach (var statement in statements)
        {
            var nestedLoop = insideLoop
                || statement is StructuredStatement.For
                    or StructuredStatement.While
                    or StructuredStatement.DoWhile
                    or StructuredStatement.ForEach;
            foreach (var (nested, inner) in JumpScope.Children(statement, scope))
            {
                CollectContinueTails(nested, incoming, tails, nestedLoop, inner);
            }
        }
    }

    /// <summary>
    /// 只收以 <c>continue/return/throw</c> 结尾的共享尾巴。绝不以 <c>goto</c>
    /// 当出口，否则循环头 <c>B20: …; if (i&lt;n) goto B20</c> 会被抄进每个入口，
    /// counted for 拆掉。
    ///
    /// 字符 / 枚举 switch 的 case 尾巴经常带 <c>if</c>（关括号、逃逸、空 token），
    /// 后面再落到另一枚同样以 continue 收尾的标签。这两种都是源码里的
    /// <c>break</c> / 共享收尾，不是循环 latch。
    ///
    /// 逃逸字符 / 枚举的二分残留会把「每臂都 continue/return/throw」的
    /// <c>switch</c> 单独铺在标签后。那种 switch 本身就是出口，整表收进
    /// 每个入口；带循环或 goto 的 switch / try / for 仍不收。
    ///
    /// 下一块若本身是别人的 <c>goto</c> 汇合（incoming≥1），不是这条尾巴的
    /// 顺序延续。clang 常把「QuoteMode 下 Append 再回 latch」和「关括号 Pop」
    /// 相邻排，CFG 上前者跳步进、并不落入后者；误接会把整段二分叶子吞进
    /// 尾巴，超限后连 Append 自己也抄不进去。循环里这种汇合当作
    /// <c>continue</c> 收口。
    /// 尾巴里若还有回到本标签的 goto，那是 while(true) 头，不能当共享收尾。
    /// </summary>
    private static bool TryParseContinueTail(
        ImmutableArray<StructuredStatement> statements,
        int labelIndex,
        IReadOnlyDictionary<string, int> incoming,
        bool insideLoop,
        out ImmutableArray<StructuredStatement> body,
        out StructuredStatement exit)
    {
        body = [];
        exit = null!;
        if (statements[labelIndex] is not StructuredStatement.Label header)
        {
            return false;
        }

        var collected = ImmutableArray.CreateBuilder<StructuredStatement>();
        for (var index = labelIndex + 1; index < statements.Length; index++)
        {
            var statement = statements[index];
            if (statement is StructuredStatement.Label next)
            {
                var join = incoming.GetValueOrDefault(next.Name) >= 1;
                // 仅当该汇合标签本身就位于循环块最末尾（或其后紧接无条件 continue），直落进 next 才等价于 continue；
                // 若 next 之后仍有循环体语句，写成 continue 会静默跳过标签后的整段循环体！
                var nextIsLatchEnd = index == statements.Length - 1
                    || (index + 1 < statements.Length && statements[index + 1] is StructuredStatement.Continue);
                if (join
                    && insideLoop
                    && nextIsLatchEnd
                    && collected.Count > 0
                    && collected.All(item => item is StructuredStatement.Semantic))
                {
                    body = collected.ToImmutable();
                    exit = new StructuredStatement.Continue(collected[^1].Evidence);
                    return true;
                }

                if (!TryParseContinueTail(
                        statements,
                        index,
                        incoming,
                        insideLoop,
                        out var inner,
                        out var innerExit)
                    || collected.Count + inner.Length > 16
                    || inner.Any(item => ContainsGotoTo(item, header.Name)))
                {
                    return false;
                }

                collected.AddRange(inner);
                body = collected.ToImmutable();
                exit = innerExit;
                return true;
            }

            if (statement is StructuredStatement.Continue
                || statement is StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Return or SemanticStatement.Throw
                }
                || IsTerminatingSwitchTail(statement))
            {
                if (collected.Count > 16
                    || collected.Any(item => ContainsGotoTo(item, header.Name)))
                {
                    return false;
                }

                body = collected.ToImmutable();
                exit = statement;
                return true;
            }

            if (statement is StructuredStatement.Semantic
                || IsGuardedContinueTailStatement(statement))
            {
                if (collected.Count >= 16 || ContainsGotoTo(statement, header.Name))
                {
                    return false;
                }

                collected.Add(statement);
                continue;
            }

            return false;
        }

        return false;
    }

    /// <summary>
    /// 尾巴里的 <c>if</c> / 块可以带内部 <c>goto</c>（抄进去之后下一轮再展开），
    /// 但不能把整个 for / try 当尾巴搬走，也不能带回到本标签的回边——
    /// 那是 <c>while (true)</c> 头，抄进去会按 2^n 膨胀。
    /// 全臂都已终结的 switch 走 <see cref="IsTerminatingSwitchTail"/>，
    /// 当出口而不是中间句。
    /// </summary>
    private static bool IsGuardedContinueTailStatement(StructuredStatement statement) =>
        statement is StructuredStatement.If or StructuredStatement.Block
        && !ContainsLoopLike(statement);

    /// <summary>
    /// 每条臂都以 <c>continue/return/throw</c> 收尾的 switch 就是共享尾巴的
    /// 出口。il2cpp（2020–6000）把源码 <c>switch (c)</c> 编成二分树，落在
    /// 区间里的那几臂常被单独铺成一张表，再 <c>goto</c> 过去。
    /// 臂里再套循环 / <c>goto</c> 的不收，避免把真循环抄散。
    /// </summary>
    private static bool IsTerminatingSwitchTail(StructuredStatement statement) =>
        statement is StructuredStatement.Switch selection
        && selection.Cases.Length is > 0 and <= 64
        && selection.Cases.All(item => IsTerminatingContinueArm(item.Body))
        && IsTerminatingContinueArm(selection.Default);

    private static bool IsTerminatingContinueArm(StructuredStatement.Block block) =>
        !block.Statements.Any(ContainsLoopLike)
        && !ContainsGoto(block)
        && EndsWithContinueLike(block);

    private static bool EndsWithContinueLike(StructuredStatement statement) =>
        statement switch
        {
            StructuredStatement.Continue => true,
            StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Return or SemanticStatement.Throw
            } => true,
            StructuredStatement.Block block => EndsWithContinueLikeBlock(block),
            StructuredStatement.If { Else: { } otherwise } conditional =>
                EndsWithContinueLike(conditional.Then)
                && EndsWithContinueLike(otherwise),
            _ => false
        };

    private static bool EndsWithContinueLikeBlock(StructuredStatement.Block block)
    {
        for (var index = block.Statements.Length - 1; index >= 0; index--)
        {
            if (StructuredContinuation.IsInvisible(block.Statements[index]))
            {
                continue;
            }

            return EndsWithContinueLike(block.Statements[index]);
        }

        return false;
    }

    private static bool ContainsGoto(StructuredStatement statement) =>
        statement switch
        {
            StructuredStatement.Goto => true,
            StructuredStatement.If conditional =>
                ContainsGoto(conditional.Then)
                || conditional.Else is { } otherwise && ContainsGoto(otherwise),
            StructuredStatement.Block block => block.Statements.Any(ContainsGoto),
            StructuredStatement.Switch selection =>
                selection.Cases.Any(item => ContainsGoto(item.Body))
                || ContainsGoto(selection.Default),
            StructuredStatement.For loop => ContainsGoto(loop.Body),
            StructuredStatement.While loop => ContainsGoto(loop.Body),
            StructuredStatement.DoWhile loop => ContainsGoto(loop.Body),
            StructuredStatement.ForEach loop => ContainsGoto(loop.Body),
            StructuredStatement.Using resource => ContainsGoto(resource.Body),
            StructuredStatement.Try guarded =>
                StructuredBlocks.Children(guarded).Any(ContainsGoto),
            _ => false
        };

    private static bool ContainsLoopLike(StructuredStatement statement) =>
        statement switch
        {
            StructuredStatement.For
                or StructuredStatement.While
                or StructuredStatement.DoWhile
                or StructuredStatement.ForEach
                or StructuredStatement.Switch
                or StructuredStatement.Try
                or StructuredStatement.Using => true,
            StructuredStatement.If conditional =>
                ContainsLoopLike(conditional.Then)
                || conditional.Else is { } otherwise && ContainsLoopLike(otherwise),
            StructuredStatement.Block block => block.Statements.Any(ContainsLoopLike),
            _ => false
        };

    /// <summary>
    /// 每处 <c>goto L</c> 换成尾巴的一份拷贝。尾巴里的 break / continue 原本绑标签处的循环 / switch；
    /// goto 落在另一层（内层循环、switch、finally）时拷过去会改绑，那处留着 goto，标签也就留着。
    /// </summary>
    private static StructuredStatement.Block ExpandContinueTails(
        StructuredStatement.Block block,
        IReadOnlyDictionary<string, ContinueTail> tails,
        JumpScope scope = default) =>
        StructuredStatementFactory.Block(
            block.Statements.Select(statement => ExpandContinueTailsIn(statement, tails, scope)));

    private static StructuredStatement ExpandContinueTailsIn(
        StructuredStatement statement,
        IReadOnlyDictionary<string, ContinueTail> tails,
        JumpScope scope)
    {
        if (statement is StructuredStatement.Goto jump)
        {
            return tails.TryGetValue(jump.TargetLabel, out var tail) && tail.Free.SameMeaning(tail.Scope, scope)
                ? StructuredStatementFactory.Block([.. tail.Body, tail.Exit])
                : statement;
        }

        return statement is StructuredStatement.Block inner
            ? ExpandContinueTails(inner, tails, scope)
            : StructuredRewrite.MapChildren(statement, scope, (child, childScope) => ExpandContinueTails(child, tails, childScope));
    }

    private static StructuredStatement.Block RemoveContinueTails(
        StructuredStatement.Block block,
        IReadOnlyDictionary<string, ContinueTail> tails,
        IReadOnlyDictionary<string, int> remaining)
    {
        var output = new List<StructuredStatement>(block.Statements.Length);
        StructuredStatement? skipUntil = null;
        foreach (var statement in block.Statements)
        {
            if (skipUntil is { })
            {
                // 外层尾巴把中间标签的体抄进了自己，但中间标签仍有独立
                // goto。跳过区间不能把那枚标签抹掉，否则留下悬空 goto。
                if (statement is StructuredStatement.Label inner
                    && remaining.GetValueOrDefault(inner.Name) > 0)
                {
                    skipUntil = null;
                }
                else
                {
                    if (ReferenceEquals(statement, skipUntil)
                        || statement is StructuredStatement.Continue
                        || statement is StructuredStatement.Switch
                        || statement is StructuredStatement.Semantic
                        {
                            Statement: SemanticStatement.Return or SemanticStatement.Throw
                        })
                    {
                        skipUntil = null;
                    }

                    continue;
                }
            }

            if (statement is StructuredStatement.Label label
                && tails.TryGetValue(label.Name, out var tail)
                && tail.RemoveLabel)
            {
                skipUntil = tail.Exit;
                continue;
            }

            output.Add(RemoveContinueTailsIn(statement, tails, remaining));
        }

        return StructuredStatementFactory.Block(output);
    }

    private static StructuredStatement RemoveContinueTailsIn(
        StructuredStatement statement,
        IReadOnlyDictionary<string, ContinueTail> tails,
        IReadOnlyDictionary<string, int> remaining) =>
        StructuredRewrite.MapBlocks(statement, inner => RemoveContinueTails(inner, tails, remaining));

    /// <summary>
    /// 转发折叠：<c>goto L</c> 而 <c>L</c> 处只有一条 <c>goto M</c> 时，直接跳到 <c>M</c>。
    ///
    /// 归约失败退回显式控制流后，每个基本块都带标签、块末都有 goto，其中很多块本身
    /// 是空的——编译器发的空跳板、被折掉载荷的边块。<c>B80: ; goto B46;</c> 这种
    /// 中转点在真实产物里能占到标签总数的三分之一，每一个都让读者多跳一次。
    /// 改跳终点之后它们无人引用，由 <see cref="DropUnusedLabels"/> 一并清掉。
    ///
    /// 链式转发一次解析到底，成环则保持原样。
    /// </summary>
    private static StructuredStatement.Block ShortCircuitForwarding(
        StructuredStatement.Block block)
    {
        var direct = new Dictionary<string, string>(StringComparer.Ordinal);
        CollectForwarding(block, direct);
        if (direct.Count == 0)
        {
            return block;
        }

        var resolved = new Dictionary<string, string>(StringComparer.Ordinal);
        foreach (var (from, _) in direct)
        {
            var seen = new HashSet<string>(StringComparer.Ordinal) { from };
            var target = direct[from];
            while (direct.TryGetValue(target, out var next) && seen.Add(target))
            {
                target = next;
            }

            if (target != from)
            {
                resolved[from] = target;
            }
        }

        return resolved.Count == 0 ? block : RedirectGotos(block, resolved);
    }

    private readonly record struct DispatchTarget(
        SemanticExpression Condition,
        string ThenLabel,
        string ElseLabel,
        EvidenceSet Evidence);

    /// <summary>
    /// 标签体只是 <c>if (c) goto A; else goto B</c> 时，把每处 <c>goto L</c>
    /// 换成这道分发。il2cpp 常把共享收尾的入口收成这种跳板；展开之后
    /// 才看得出源码里的 <c>if</c>，也不再多跳一次。成环则不动。
    /// </summary>
    private static StructuredStatement.Block ExpandDispatchLabels(
        StructuredStatement.Block block)
    {
        var dispatch = new Dictionary<string, DispatchTarget>(StringComparer.Ordinal);
        CollectDispatch(block, dispatch);
        foreach (var name in dispatch.Keys.ToArray())
        {
            var target = dispatch[name];
            var conditionStatement = new StructuredStatement.Semantic(
                new SemanticStatement.Expression(target.Condition, target.Evidence),
                target.Evidence);
            if (StructuredTryScope.CopyEntersTry(block, name, [conditionStatement]))
            {
                dispatch.Remove(name);
            }
        }

        return dispatch.Count == 0 ? block : ReplaceDispatchGotos(block, dispatch);
    }

    private static void CollectDispatch(
        StructuredStatement.Block block,
        IDictionary<string, DispatchTarget> dispatch)
    {
        for (var index = 0; index < block.Statements.Length; index++)
        {
            if (block.Statements[index] is not StructuredStatement.Label label)
            {
                continue;
            }

            var start = index + 1;
            while (start < block.Statements.Length
                && block.Statements[start] is StructuredStatement.Label)
            {
                start++;
            }

            if (start >= block.Statements.Length
                || !TryDispatch(block.Statements[start], out var target)
                || target.ThenLabel == label.Name
                || target.ElseLabel == label.Name)
            {
                continue;
            }

            var next = start + 1;
            if (next < block.Statements.Length
                && block.Statements[next] is not StructuredStatement.Label)
            {
                continue;
            }

            dispatch[label.Name] = target;
        }

        foreach (var statement in block.Statements)
        {
            foreach (var nested in StructuredBlocks.Children(statement))
            {
                CollectDispatch(nested, dispatch);
            }
        }
    }

    private static bool TryDispatch(
        StructuredStatement statement,
        out DispatchTarget target)
    {
        if (statement is StructuredStatement.If
            {
                Else: { } otherwise
            } conditional
            && SoleGoto(conditional.Then) is { } thenLabel
            && SoleGoto(otherwise) is { } elseLabel)
        {
            target = new DispatchTarget(
                conditional.Condition,
                thenLabel,
                elseLabel,
                conditional.Evidence);
            return true;
        }

        target = default;
        return false;
    }

    private static StructuredStatement.Block ReplaceDispatchGotos(
        StructuredStatement.Block block,
        IReadOnlyDictionary<string, DispatchTarget> dispatch) =>
        StructuredStatementFactory.Block(
            block.Statements.Select(statement => ReplaceDispatchGoto(statement, dispatch)));

    private static StructuredStatement ReplaceDispatchGoto(
        StructuredStatement statement,
        IReadOnlyDictionary<string, DispatchTarget> dispatch) =>
        statement switch
        {
            StructuredStatement.Goto jump
                when dispatch.TryGetValue(jump.TargetLabel, out var target) =>
                new StructuredStatement.If(
                    target.Condition,
                    StructuredStatementFactory.Block(
                        [new StructuredStatement.Goto(target.ThenLabel, jump.Evidence)]),
                    StructuredStatementFactory.Block(
                        [new StructuredStatement.Goto(target.ElseLabel, jump.Evidence)]),
                    jump.Evidence.Union(target.Evidence)),
            StructuredStatement.Block block => ReplaceDispatchGotos(block, dispatch),
            StructuredStatement.If conditional => conditional with
            {
                Then = ReplaceDispatchGotos(conditional.Then, dispatch),
                Else = conditional.Else is { } otherwise
                    ? ReplaceDispatchGotos(otherwise, dispatch)
                    : null
            },
            StructuredStatement.While loop =>
                loop with { Body = ReplaceDispatchGotos(loop.Body, dispatch) },
            StructuredStatement.DoWhile loop =>
                loop with { Body = ReplaceDispatchGotos(loop.Body, dispatch) },
            StructuredStatement.For loop =>
                loop with { Body = ReplaceDispatchGotos(loop.Body, dispatch) },
            StructuredStatement.ForEach loop =>
                loop with { Body = ReplaceDispatchGotos(loop.Body, dispatch) },
            StructuredStatement.Using resource =>
                resource with { Body = ReplaceDispatchGotos(resource.Body, dispatch) },
            StructuredStatement.Switch selection => selection with
            {
                Cases =
                [
                    .. selection.Cases.Select(item => item with
                    {
                        Body = ReplaceDispatchGotos(item.Body, dispatch)
                    })
                ],
                Default = ReplaceDispatchGotos(selection.Default, dispatch)
            },
            StructuredStatement.Try guarded => guarded with
            {
                Body = ReplaceDispatchGotos(guarded.Body, dispatch),
                Handler = ReplaceDispatchGotos(guarded.Handler, dispatch),
                Catches = guarded.Catches.IsDefaultOrEmpty
                    ? guarded.Catches
                    : [.. guarded.Catches.Select(clause => clause with { Body = ReplaceDispatchGotos(clause.Body, dispatch) })],
                Finally = guarded.Finally is { } fin ? ReplaceDispatchGotos(fin, dispatch) : null
            },
            _ => statement
        };

    /// <summary>
    /// 无条件转移之后、下一个标签之前的语句删掉：没有任何路径能走到那里。
    ///
    /// 退回显式控制流时块尾的 goto 是照着 CFG 边发的，可前一段自己已经走光了所有出路
    /// ——<c>try</c> 体和 <c>catch</c> 各自跳走，或者干脆 return——后面那条边就再没人走。
    /// 留着它，读的人会以为 try 之后还接着往下执行。
    /// </summary>
    private static StructuredStatement.Block DropUnreachable(
        StructuredStatement.Block block)
    {
        block = StructuredBlocks.Flatten(block);
        var output = new List<StructuredStatement>(block.Statements.Length);
        var reachable = true;
        foreach (var statement in block.Statements)
        {
            if (statement is StructuredStatement.Label)
            {
                // 标签是别处 goto 的落点，从这里重新有路可走。
                reachable = true;
            }
            else if (!reachable)
            {
                continue;
            }

            if (StructuredContinuation.IsInvisible(statement))
            {
                // 留下这句当结构化终结符，但不当「已经走光」——发射层本来就不写它，
                // switch 的 break 落点在汇合标签被清掉之后必须还能走到收尾。
                output.Add(statement);
                continue;
            }

            var cleaned = DropUnreachableIn(statement);
            output.Add(cleaned);
            reachable = !StructuredContinuation.AlwaysTransfers(cleaned);
        }

        return StructuredStatementFactory.Block(output);
    }

    private static StructuredStatement DropUnreachableIn(StructuredStatement statement) =>
        statement switch
        {
            StructuredStatement.Block block => DropUnreachable(block),
            StructuredStatement.If conditional => conditional with
            {
                Then = DropUnreachable(conditional.Then),
                Else = conditional.Else is { } otherwise
                    ? DropUnreachable(otherwise)
                    : null
            },
            StructuredStatement.While loop =>
                loop with { Body = DropUnreachable(loop.Body) },
            StructuredStatement.DoWhile loop =>
                loop with { Body = DropUnreachable(loop.Body) },
            StructuredStatement.For loop =>
                loop with { Body = DropUnreachable(loop.Body) },
            StructuredStatement.ForEach loop =>
                loop with { Body = DropUnreachable(loop.Body) },
            StructuredStatement.Using resource =>
                resource with { Body = DropUnreachable(resource.Body) },
            StructuredStatement.Switch selection => selection with
            {
                Cases =
                [
                    .. selection.Cases.Select(item => item with
                    {
                        Body = DropUnreachable(item.Body)
                    })
                ],
                Default = DropUnreachable(selection.Default)
            },
            StructuredStatement.Try guarded => guarded.MapBlocks(DropUnreachable),
            _ => statement
        };

    /// <summary>
    /// <c>if (c) goto L;</c> 而 L 只能从 goto 进来，体是若干赋值再以跳转结束：
    /// 把尾巴抄进每个入口。出口可以是一条 <c>goto</c>，也可以是两臂都跳走的
    /// <c>if</c>。il2cpp 把标志决策树的一支单独开块，2020–6000 同一形状。
    /// 抄完删掉原标签，避免留下死的 <c>goto B</c>。
    /// </summary>
    private static StructuredStatement.Block InlineSharedGotoTails(
        StructuredStatement.Block block,
        StructuredDuplicationBudget? budget)
    {
        var incoming = new Dictionary<string, int>(StringComparer.Ordinal);
        CountGotos(block, incoming);
        var tails = new Dictionary<string, SharedGotoTail>(StringComparer.Ordinal);
        CollectSharedGotoTails(block, incoming, tails);
        if (tails.Count == 0)
        {
            return block;
        }

        return WithinCumulativeBudget(
            block,
            tails,
            incoming,
            tail => tail.Body.Sum(StructuredDuplicationBudget.Count) + StructuredDuplicationBudget.Count(tail.Exit),
            _ => true,
            budget,
            selected => ExpandSharedGotoTailsOnce(block, selected));
    }

    private static StructuredStatement.Block ExpandSharedGotoTailsOnce(
        StructuredStatement.Block block,
        Dictionary<string, SharedGotoTail> tails)
    {
        var expanded = ExpandSharedGotoTails(block, tails);
        var remaining = new Dictionary<string, int>(StringComparer.Ordinal);
        CountGotos(expanded, remaining);
        var removable = new Dictionary<string, SharedGotoTail>(StringComparer.Ordinal);
        foreach (var (name, tail) in tails)
        {
            if (remaining.GetValueOrDefault(name) == 0)
            {
                removable[name] = tail;
            }
        }

        return removable.Count == 0 ? expanded : RemoveSharedGotoTails(expanded, removable, remaining);
    }

    private sealed record SharedGotoTail(
        ImmutableArray<StructuredStatement> Body,
        StructuredStatement Exit)
    {
        /// <summary>标签处 break / continue 的归属（见 <see cref="ContinueTail"/>）。</summary>
        public JumpScope Scope { get; init; }

        public FreeJumps Free { get; } = FreeJumps.Of([.. Body, Exit]);
    }

    private static void CountGotos(
        StructuredStatement statement,
        Dictionary<string, int> incoming)
    {
        switch (statement)
        {
            case StructuredStatement.Goto jump:
                incoming[jump.TargetLabel] = incoming.GetValueOrDefault(jump.TargetLabel) + 1;
                break;
            case StructuredStatement.Block inner:
                foreach (var child in inner.Statements)
                {
                    CountGotos(child, incoming);
                }

                break;
            default:
                foreach (var child in StructuredBlocks.Children(statement))
                {
                    CountGotos(child, incoming);
                }

                break;
        }
    }

    private static void CollectSharedGotoTails(
        StructuredStatement.Block block,
        IReadOnlyDictionary<string, int> incoming,
        Dictionary<string, SharedGotoTail> tails,
        JumpScope scope = default)
    {
        var statements = block.Statements;
        for (var index = 0; index < statements.Length; index++)
        {
            if (statements[index] is not StructuredStatement.Label label
                || !incoming.TryGetValue(label.Name, out var count)
                || count < 1
                || !OnlyReachedByGoto(statements, index)
                || !TryParseSharedTail(statements, index, label.Name, out var tail)
                || tails.ContainsKey(label.Name))
            {
                continue;
            }

            tails[label.Name] = tail with { Scope = scope };
        }

        foreach (var statement in statements)
        {
            foreach (var (nested, inner) in JumpScope.Children(statement, scope))
            {
                CollectSharedGotoTails(nested, incoming, tails, inner);
            }
        }
    }

    private static bool OnlyReachedByGoto(
        ImmutableArray<StructuredStatement> statements,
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

    private static bool TryParseSharedTail(
        ImmutableArray<StructuredStatement> statements,
        int labelIndex,
        string label,
        out SharedGotoTail tail)
    {
        tail = null!;
        var body = ImmutableArray.CreateBuilder<StructuredStatement>();
        for (var index = labelIndex + 1; index < statements.Length; index++)
        {
            switch (statements[index])
            {
                case StructuredStatement.Label:
                    return false;
                case StructuredStatement.Goto jump:
                    if (jump.TargetLabel == label
                        || body.Count is 0 or > 8)
                    {
                        return false;
                    }

                    tail = new SharedGotoTail(body.ToImmutable(), jump);
                    return true;
                case StructuredStatement.If conditional
                    when body.Count is > 0 and <= 8
                        && StructuredContinuation.AlwaysTransfers(conditional)
                        && !JumpsTo(conditional, label):
                    tail = new SharedGotoTail(body.ToImmutable(), conditional);
                    return true;
                case StructuredStatement.Semantic semantic
                    when !StructuredContinuation.AlwaysTransfers(semantic):
                    body.Add(statements[index]);
                    break;
                default:
                    return false;
            }
        }

        return false;
    }

    private static bool JumpsTo(StructuredStatement statement, string label) =>
        statement is StructuredStatement.Goto jump
            ? jump.TargetLabel == label
            : StructuredBlocks.Children(statement).Any(child => child.Statements.Any(item => JumpsTo(item, label)));

    private static StructuredStatement.Block ExpandSharedGotoTails(
        StructuredStatement.Block block,
        IReadOnlyDictionary<string, SharedGotoTail> tails,
        JumpScope scope = default) =>
        StructuredStatementFactory.Block(
            block.Statements.Select(statement => ExpandSharedGotoTailsIn(statement, tails, scope)));

    private static StructuredStatement ExpandSharedGotoTailsIn(
        StructuredStatement statement,
        IReadOnlyDictionary<string, SharedGotoTail> tails,
        JumpScope scope)
    {
        if (statement is StructuredStatement.Goto jump)
        {
            return tails.TryGetValue(jump.TargetLabel, out var tail) && tail.Free.SameMeaning(tail.Scope, scope)
                ? StructuredStatementFactory.Block([.. tail.Body, tail.Exit])
                : statement;
        }

        return statement is StructuredStatement.Block inner
            ? ExpandSharedGotoTails(inner, tails, scope)
            : StructuredRewrite.MapChildren(statement, scope, (child, childScope) => ExpandSharedGotoTails(child, tails, childScope));
    }

    private static StructuredStatement.Block RemoveSharedGotoTails(
        StructuredStatement.Block block,
        IReadOnlyDictionary<string, SharedGotoTail> tails,
        IReadOnlyDictionary<string, int> remaining)
    {
        var output = new List<StructuredStatement>(block.Statements.Length);
        var skipToExit = false;
        foreach (var statement in block.Statements)
        {
            if (skipToExit)
            {
                if (statement is StructuredStatement.Label inner
                    && remaining.GetValueOrDefault(inner.Name) > 0)
                {
                    skipToExit = false;
                }
                else
                {
                    if (StructuredContinuation.AlwaysTransfers(statement))
                    {
                        skipToExit = false;
                    }

                    continue;
                }
            }

            if (statement is StructuredStatement.Label label && tails.ContainsKey(label.Name))
            {
                skipToExit = true;
                continue;
            }

            output.Add(RemoveSharedGotoTailsIn(statement, tails, remaining));
        }

        return StructuredStatementFactory.Block(output);
    }

    private static StructuredStatement RemoveSharedGotoTailsIn(
        StructuredStatement statement,
        IReadOnlyDictionary<string, SharedGotoTail> tails,
        IReadOnlyDictionary<string, int> remaining) =>
        statement switch
        {
            StructuredStatement.Block inner => RemoveSharedGotoTails(inner, tails, remaining),
            StructuredStatement.If conditional => conditional with
            {
                Then = RemoveSharedGotoTails(conditional.Then, tails, remaining),
                Else = conditional.Else is { } otherwise
                    ? RemoveSharedGotoTails(otherwise, tails, remaining)
                    : null
            },
            StructuredStatement.While loop =>
                loop with { Body = RemoveSharedGotoTails(loop.Body, tails, remaining) },
            StructuredStatement.DoWhile loop =>
                loop with { Body = RemoveSharedGotoTails(loop.Body, tails, remaining) },
            StructuredStatement.For loop =>
                loop with { Body = RemoveSharedGotoTails(loop.Body, tails, remaining) },
            StructuredStatement.ForEach loop =>
                loop with { Body = RemoveSharedGotoTails(loop.Body, tails, remaining) },
            StructuredStatement.Using resource =>
                resource with { Body = RemoveSharedGotoTails(resource.Body, tails, remaining) },
            StructuredStatement.Switch selection => selection with
            {
                Cases =
                [
                    .. selection.Cases.Select(item => item with
                    {
                        Body = RemoveSharedGotoTails(item.Body, tails, remaining)
                    })
                ],
                Default = RemoveSharedGotoTails(selection.Default, tails, remaining)
            },
            StructuredStatement.Try guarded => guarded.MapBlocks(inner => RemoveSharedGotoTails(inner, tails, remaining)),
            _ => statement
        };

    /// <summary>标签紧跟一条 goto，中间没有别的语句——那就是一个纯中转点。</summary>
    private static void CollectForwarding(
        StructuredStatement.Block block,
        IDictionary<string, string> forwarding)
    {
        for (var index = 0; index + 1 < block.Statements.Length; index++)
        {
            if (block.Statements[index] is StructuredStatement.Label label
                && block.Statements[index + 1] is StructuredStatement.Goto jump
                && label.Name != jump.TargetLabel)
            {
                forwarding[label.Name] = jump.TargetLabel;
            }
        }

        foreach (var statement in block.Statements)
        {
            foreach (var nested in StructuredBlocks.Children(statement))
            {
                CollectForwarding(nested, forwarding);
            }
        }
    }

    private static StructuredStatement.Block RedirectGotos(
        StructuredStatement.Block block,
        IReadOnlyDictionary<string, string> forwarding) =>
        StructuredStatementFactory.Block(
            block.Statements.Select(statement => RedirectGotosIn(statement, forwarding)));

    private static StructuredStatement RedirectGotosIn(
        StructuredStatement statement,
        IReadOnlyDictionary<string, string> forwarding) =>
        statement switch
        {
            StructuredStatement.Goto jump
                when forwarding.TryGetValue(jump.TargetLabel, out var target) =>
                jump with { TargetLabel = target },
            StructuredStatement.Block block => RedirectGotos(block, forwarding),
            StructuredStatement.If conditional => conditional with
            {
                Then = RedirectGotos(conditional.Then, forwarding),
                Else = conditional.Else is { } otherwise
                    ? RedirectGotos(otherwise, forwarding)
                    : null
            },
            StructuredStatement.While loop =>
                loop with { Body = RedirectGotos(loop.Body, forwarding) },
            StructuredStatement.DoWhile loop =>
                loop with { Body = RedirectGotos(loop.Body, forwarding) },
            StructuredStatement.For loop =>
                loop with { Body = RedirectGotos(loop.Body, forwarding) },
            StructuredStatement.ForEach loop =>
                loop with { Body = RedirectGotos(loop.Body, forwarding) },
            StructuredStatement.Using resource =>
                resource with { Body = RedirectGotos(resource.Body, forwarding) },
            StructuredStatement.Switch selection => selection with
            {
                Cases =
                [
                    .. selection.Cases.Select(item => item with
                    {
                        Body = RedirectGotos(item.Body, forwarding)
                    })
                ],
                Default = RedirectGotos(selection.Default, forwarding)
            },
            StructuredStatement.Try guarded => guarded.MapBlocks(inner => RedirectGotos(inner, forwarding)),
            _ => statement
        };

    private static StructuredStatement.Block DropFallthroughGotos(
        StructuredStatement.Block block)
    {
        var nested = block.Statements.Select(RewriteNested).ToList();
        var output = new List<StructuredStatement>(nested.Count);
        for (var index = 0; index < nested.Count; index++)
        {
            var current = nested[index];
            if (index + 1 < nested.Count
                && nested[index + 1] is StructuredStatement.Label label)
            {
                if (current is StructuredStatement.Goto target
                    && target.TargetLabel == label.Name)
                {
                    continue;
                }

                current = StripTrailingGoto(current, label.Name);
            }

            output.Add(current);
        }

        return StructuredStatementFactory.Block(output);
    }

    /// <summary>
    /// <c>if (c) goto L; 工作; L:</c> 就是源码里的 <c>if (!c) 工作;</c>。
    /// <c>if (c) { 干活; goto L; } 另一臂; L:</c> 则是 <c>if (c) 干活; else 另一臂;</c>。
    /// 切汇合边时常留下这两种「跳过一段再汇合」；中间不能夹标签——那是别人的落点。
    ///
    /// 汇合标签在外层 if 之后、goto 落在内层 then 里时，同一条规则仍成立：
    /// <c>if (outer) { if (c) { 干活; goto L; } 另一臂; } L:</c>
    /// 收成 <c>if (outer) { if (c) 干活; else 另一臂; } L:</c>。
    /// </summary>
    private static StructuredStatement.Block DropSkipGotos(
        StructuredStatement.Block block,
        StructuredDuplicationBudget? budget,
        IReadOnlySet<string>? followingLabels = null) =>
        DropSkipGotosCore(block, budget, followingLabels);

    private static bool ContainsAnyLabel(StructuredStatement statement) =>
        statement is StructuredStatement.Label
        || StructuredBlocks.Children(statement).Any(child =>
            !child.Statements.IsDefaultOrEmpty && child.Statements.Any(ContainsAnyLabel));

    private static StructuredStatement.Block DropSkipGotosCore(
        StructuredStatement.Block block,
        StructuredDuplicationBudget? budget,
        IReadOnlySet<string>? followingLabels)
    {
        var nested = new List<StructuredStatement>(block.Statements.Length);
        for (var index = 0; index < block.Statements.Length; index++)
        {
            // 传给内层的"后续标签"只能是内层结束后**立刻**到达的：本块里紧跟着的标签，以及本语句已是块尾时
            // 外层传下来的那些。中间还隔着语句（`return`）的标签不能传——内层会把 `if (c) goto L; S` 改成
            // `if (!c) { S }`，让 goto 那条路掉进本该被跳过的中间语句里。那种情形由下面的
            // NearestEscapedSkip 把中间语句推进内层处理。
            nested.Add(
                RewriteSkipNested(
                    block.Statements[index],
                    budget,
                    ImmediateLabelsAfter(block.Statements, index, followingLabels)));
        }

        var output = new List<StructuredStatement>(nested.Count);
        for (var index = 0; index < nested.Count; index++)
        {
            // `if (!a) { if (!b) goto L; } 工作; L:`：goto 走到当且仅当 !a && !b，工作就是 `if (a || b) 工作;`（条件求值次序不变）。
            // 交给下面的 TerminalThenSkip / escaped skip 会把工作抄进每条不跳的路径，写成 `if (!a) { if (b) 工作; } else 工作;`。
            if (nested[index] is StructuredStatement.If chain
                && ConjunctionSkip(chain) is { Conditions.Length: > 1 } conjunction
                && SkipRange(nested, index, conjunction.Label, followingLabels) is { Count: > 0 } guarded
                && guarded.TrueForAll(item => !ContainsAnyLabel(item)))
            {
                output.Add(new StructuredStatement.If(
                    AnyNegated(conjunction.Conditions),
                    StructuredStatementFactory.Block(guarded),
                    null,
                    chain.Evidence));
                index += guarded.Count;
                continue;
            }

            if (nested[index] is StructuredStatement.If terminal
                && TrailingGoto(terminal.Then) is null
                && TerminalThenSkip(terminal, nested, index, followingLabels, budget) is { } converted)
            {
                output.Add(converted.Statement);
                index += converted.Consumed;
                continue;
            }

            if (nested[index] is StructuredStatement.If guard
                && TrailingGoto(guard.Then) is { } skip
                && SkipRange(nested, index, skip.Label, followingLabels) is { } skipped
                && skipped.TrueForAll(item => !ContainsAnyLabel(item)))
            {
                if (guard.Else is null)
                {
                    var skippedBlock = StructuredStatementFactory.Block(skipped);
                    output.Add(
                        skip.Body.Statements.IsEmpty
                            ? new StructuredStatement.If(
                                StructuredStatementFactory.Negate(guard.Condition),
                                skippedBlock,
                                null,
                                guard.Evidence)
                            : new StructuredStatement.If(
                                guard.Condition,
                                skip.Body,
                                skippedBlock,
                                guard.Evidence));
                    index += skipped.Count;
                    continue;
                }

                if (SoleGoto(guard.Then) == skip.Label)
                {
                    var otherwise = new List<StructuredStatement>(guard.Else.Statements);
                    otherwise.AddRange(skipped);
                    output.Add(
                        new StructuredStatement.If(
                            StructuredStatementFactory.Negate(guard.Condition),
                            StructuredStatementFactory.Block(otherwise),
                            null,
                            guard.Evidence));
                    index += skipped.Count;
                    continue;
                }
            }

            if (nested[index] is StructuredStatement.If outer
                && NearestEscapedSkip(
                    outer,
                    nested,
                    index,
                    followingLabels) is { } escaped
                && !escaped.Rest.Any(StructuredLabels.ContainsLabel)
                && PushRestIntoSkips(outer.Then, escaped.Label, escaped.Rest) is { } pushedThen
                && (outer.Else is { } outerElse
                    ? PushRestIntoSkips(outerElse, escaped.Label, escaped.Rest)
                    : StructuredStatementFactory.Block(escaped.Rest)) is { } pushedElse)
            {
                var pushed = Normalize(outer with { Then = pushedThen, Else = pushedElse });
                if (WithinDuplicationBudget(outer, escaped.Rest, pushed, budget))
                {
                    output.Add(pushed);
                    index += escaped.Rest.Count;
                    continue;
                }
            }

            output.Add(nested[index]);
        }

        return StructuredStatementFactory.Block(output);
    }

    private readonly record struct EscapedSkip(
        string Label,
        IReadOnlyList<StructuredStatement> Rest);

    /// <summary>
    /// <c>if (c1) { if (c2) { … if (cn) goto L; } }</c>：每层只包着下一层、都没有 else，最里层只有那条 goto，
    /// 条件都是 bool。goto 走到当且仅当 c1 &amp;&amp; … &amp;&amp; cn。
    /// </summary>
    private static (ImmutableArray<SemanticExpression> Conditions, string Label)? ConjunctionSkip(StructuredStatement.If guard)
    {
        if (guard.Else is not null || !ConditionMergePass.IsBooleanValued(guard.Condition))
        {
            return null;
        }

        var visible = StructuredBlocks.Flatten(guard.Then).Statements
            .Where(statement => !StructuredContinuation.IsInvisible(statement))
            .ToArray();
        return visible switch
        {
            [StructuredStatement.Goto jump] => ([guard.Condition], jump.TargetLabel),
            [StructuredStatement.If inner] when ConjunctionSkip(inner) is { } rest => ([guard.Condition, .. rest.Conditions], rest.Label),
            _ => null
        };
    }

    /// <summary><c>!(c1 &amp;&amp; … &amp;&amp; cn)</c> 按 De Morgan 写成 <c>!c1 || … || !cn</c>，从左到右求值、短路处不变。</summary>
    private static SemanticExpression AnyNegated(ImmutableArray<SemanticExpression> conditions)
    {
        var result = StructuredStatementFactory.Negate(conditions[0]);
        foreach (var condition in conditions.Skip(1))
        {
            var negated = StructuredStatementFactory.Negate(condition);
            result = new SemanticExpression.Binary("||", result, negated, result.Type, result.Evidence.Union(negated.Evidence));
        }

        return result;
    }

    /// <summary>
    /// rest 要抄进每一条不跳 L 的落地路径。路径多、rest 大时抄出来的代码呈指数增长——一个字符
    /// 分派的解析循环（每个 case 都 <c>goto</c> 下一轮）能把三百行的方法抄成三万行。只允许
    /// 「几乎不复制」：多出来的语句数不超过 rest 自身大小（相当于多抄一份），或者 rest 很小
    /// （<c>return;</c> 一类）时多抄几份也无妨。超出预算就把 goto 如实留下。
    /// </summary>
    private static bool WithinDuplicationBudget(
        StructuredStatement outer,
        IReadOnlyList<StructuredStatement> rest,
        StructuredStatement pushed,
        StructuredDuplicationBudget? budget)
    {
        var restSize = rest.Sum(CountStatements);
        var growth = CountStatements(pushed) - CountStatements(outer) - restSize;
        // 单次改写的上限之外，还要放得进本方法的累计额度（见 StructuredDuplicationBudget）。
        return growth <= Math.Max(restSize, 8)
            && (budget is null || budget.TrySpend(growth));
    }

    private static int CountStatements(StructuredStatement statement) =>
        statement switch
        {
            StructuredStatement.Block block => block.Statements.Sum(CountStatements),
            StructuredStatement.If conditional =>
                1 + CountStatements(conditional.Then)
                + (conditional.Else is { } otherwise ? CountStatements(otherwise) : 0),
            StructuredStatement.While loop => 1 + CountStatements(loop.Body),
            StructuredStatement.DoWhile loop => 1 + CountStatements(loop.Body),
            StructuredStatement.For loop => 1 + CountStatements(loop.Body),
            StructuredStatement.ForEach loop => 1 + CountStatements(loop.Body),
            StructuredStatement.Using resource => 1 + CountStatements(resource.Body),
            StructuredStatement.Switch selection =>
                1 + selection.Cases.Sum(item => CountStatements(item.Body))
                + CountStatements(selection.Default),
            StructuredStatement.Try guarded =>
                1 + guarded.AllBlocks().Sum(CountStatements),
            _ => 1
        };

    /// <summary>
    /// 内层还留着跳到外层标签的 goto。一棵 if 里可以同时跳两个汇合点
    /// （先汇合再往下走）；每次只收「到 L 的 rest 里没有别人的标签」的最近 L，
    /// 更远的那个留给后面的 pass。不要求整棵树只有一个逃逸目标。
    /// </summary>
    private static EscapedSkip? NearestEscapedSkip(
        StructuredStatement statement,
        IReadOnlyList<StructuredStatement> statements,
        int index,
        IReadOnlySet<string>? followingLabels)
    {
        var following = LabelsAfter(statements, index, followingLabels);
        if (following.Count == 0)
        {
            return null;
        }

        var escaped = new HashSet<string>(StringComparer.Ordinal);
        CollectEscapedSkips(statement, escaped, following);
        EscapedSkip? nearest = null;
        foreach (var label in escaped)
        {
            if (SkipRange(statements, index, label, followingLabels) is not { } rest
                || rest.Count == 0
                || rest.Exists(item => item is StructuredStatement.Label))
            {
                continue;
            }

            if (nearest is not { } current || rest.Count < current.Rest.Count)
            {
                nearest = new EscapedSkip(label, rest);
            }
        }

        return nearest;
    }

    private static void CollectEscapedSkips(
        StructuredStatement statement,
        ISet<string> escaped,
        IReadOnlySet<string> followingLabels)
    {
        switch (statement)
        {
            case StructuredStatement.Goto jump when followingLabels.Contains(jump.TargetLabel):
                escaped.Add(jump.TargetLabel);
                break;
            case StructuredStatement.Block block:
                foreach (var child in block.Statements)
                {
                    CollectEscapedSkips(child, escaped, followingLabels);
                }

                break;
            case StructuredStatement.If conditional:
                CollectEscapedSkips(conditional.Then, escaped, followingLabels);
                if (conditional.Else is { } otherwise)
                {
                    CollectEscapedSkips(otherwise, escaped, followingLabels);
                }

                break;
        }
    }

    /// <summary>
    /// 把「if 与标签 L 之间的那段 rest」推进 if 里去：跳到 L 的路径跳过 rest，其它每一条
    /// 走到块尾的路径都必须先执行 rest 再落到 L。以前只在 <c>if (c) goto L</c> 那一处补 rest，
    /// 块尾不是这种形状的路径（<c>else { SetResult(); }</c> 之后本该 <c>return</c>）就把 rest 丢了——
    /// async MoveNext 的 state 1 会直接掉进下一段 await。现在块尾没被终结、也没被内层 if 接管时，
    /// 一律把 rest 接在块尾。
    ///
    /// 含 <c>goto L</c> 的语句不在块尾时（<c>if (p) { …goto L… } j++; goto Head;</c>），跳 L 的路径
    /// 推完之后会从这句落出来，不能再执行块里后面的语句：后面的语句连同 rest 一起推进这句的各条落出路径。
    /// 要抄的语句里有标签时返回空（抄两份就是两个同名落点），调用方保持原样。
    /// </summary>
    private static StructuredStatement.Block? PushRestIntoSkips(
        StructuredStatement.Block block,
        string label,
        IReadOnlyList<StructuredStatement> rest)
    {
        var source = block.Statements;
        var statements = new List<StructuredStatement>(source.Length);
        var lastHandledRest = false;
        for (var index = 0; index < source.Length; index++)
        {
            // `if (c) goto L; S…`：goto 那条路跳过本块剩下的 S 和 rest；另一条路先 S 再 rest。
            // 剩下的 S 得一起搬进分支里，不能只把 rest 塞进去。
            if (source[index] is StructuredStatement.If guard
                && TrailingGoto(guard.Then) is { } skip
                && skip.Label == label
                && (guard.Else is null || skip.Body.Statements.IsEmpty))
            {
                var following = source.Skip(index + 1).ToList();
                if (guard.Else is { } work && skip.Body.Statements.IsEmpty)
                {
                    if (PushRestIntoSkips(StructuredStatementFactory.Block([.. work.Statements, .. following]), label, rest) is not { } inner)
                    {
                        return null;
                    }

                    statements.Add(new StructuredStatement.If(
                        StructuredStatementFactory.Negate(guard.Condition),
                        inner,
                        null,
                        guard.Evidence));
                }
                else
                {
                    if (PushRestIntoSkips(StructuredStatementFactory.Block(following), label, rest) is not { } inner)
                    {
                        return null;
                    }

                    statements.Add(skip.Body.Statements.IsEmpty
                        ? new StructuredStatement.If(
                            StructuredStatementFactory.Negate(guard.Condition),
                            inner,
                            null,
                            guard.Evidence)
                        : new StructuredStatement.If(
                            guard.Condition,
                            skip.Body,
                            inner,
                            guard.Evidence));
                }

                lastHandledRest = true;
                break;
            }

            if (index < source.Length - 1 && ContainsGotoTo(source[index], label))
            {
                var following = source.Skip(index + 1).ToList();
                if (following.Any(StructuredLabels.ContainsLabel)
                    || PushRestIntoSkips(source[index], label, [.. following, .. rest]).Statement is not { } pushed)
                {
                    return null;
                }

                statements.Add(pushed);
                lastHandledRest = true;
                break;
            }

            var (rewritten, handledRest) = PushRestIntoSkips(source[index], label, rest);
            if (rewritten is null)
            {
                return null;
            }

            statements.Add(rewritten);
            lastHandledRest = handledRest;
        }

        if (statements.Count == 0 || (!lastHandledRest && !EndsControlFlow(statements[^1])))
        {
            statements.AddRange(rest);
        }

        return StructuredStatementFactory.Block(statements);
    }

    private static bool ContainsGotoTo(StructuredStatement statement, string label) =>
        JumpsTo(statement, label);

    /// <summary>块尾这句之后控制流不会往下走：goto / return / throw / break / continue / 已证不返回。</summary>
    private static bool EndsControlFlow(StructuredStatement statement) =>
        statement switch
        {
            StructuredStatement.Goto or StructuredStatement.Break or StructuredStatement.Continue => true,
            StructuredStatement.Semantic { Statement: SemanticStatement.Return or SemanticStatement.Throw } => true,
            StructuredStatement.Semantic semantic => SyntheticNoreturn.IsTerminator(semantic.Statement),
            StructuredStatement.Block nested => nested.Statements.Length > 0 && EndsControlFlow(nested.Statements[^1]),
            _ => false
        };

    /// <summary>
    /// 返回改写结果，以及这句是否已经自己安排好了 rest（两臂都以 rest 或跳转收尾）。
    /// 推不进去（要抄的语句里有标签）时结果为空。
    /// </summary>
    private static (StructuredStatement? Statement, bool HandledRest) PushRestIntoSkips(
        StructuredStatement statement,
        string label,
        IReadOnlyList<StructuredStatement> rest)
    {
        // 里面根本没有跳到 L 的 goto：不必往两臂里各抄一份 rest，让所在块在它后面接一次就够。
        if (!ContainsGotoTo(statement, label))
        {
            return (statement, false);
        }

        switch (statement)
        {
            case StructuredStatement.Block inner:
                return (PushRestIntoSkips(inner, label, rest), true);
            case StructuredStatement.If conditional:
                var then = PushRestIntoSkips(conditional.Then, label, rest);
                var otherwise = PushRestIntoSkips(conditional.Else ?? StructuredStatementFactory.Block([]), label, rest);
                return then is null || otherwise is null
                    ? (null, true)
                    : (Normalize(conditional with { Then = then, Else = otherwise }), true);
            default:
                return (null, true);
        }
    }

    private static StructuredStatement RewriteSkipNested(
        StructuredStatement statement,
        StructuredDuplicationBudget? budget,
        IReadOnlySet<string> followingLabels) =>
        statement switch
        {
            StructuredStatement.Block inner => DropSkipGotos(inner, budget, followingLabels),
            StructuredStatement.If conditional => Normalize(conditional with
            {
                Then = DropSkipGotos(conditional.Then, budget, followingLabels),
                Else = conditional.Else is null
                    ? null
                    : DropSkipGotos(conditional.Else, budget, followingLabels)
            }),
            StructuredStatement.While loop => loop with { Body = DropSkipGotos(loop.Body, budget) },
            StructuredStatement.DoWhile loop => loop with { Body = DropSkipGotos(loop.Body, budget) },
            StructuredStatement.For loop => loop with { Body = DropSkipGotos(loop.Body, budget) },
            StructuredStatement.ForEach loop => loop with { Body = DropSkipGotos(loop.Body, budget) },
            StructuredStatement.Using resource => resource with { Body = DropSkipGotos(resource.Body, budget) },
            StructuredStatement.Switch selection => selection with
            {
                Cases = selection.Cases
                    .Select(item => item with { Body = DropSkipGotos(item.Body, budget) })
                    .ToImmutableArray(),
                Default = DropSkipGotos(selection.Default, budget)
            },
            StructuredStatement.Try guarded => guarded.MapBlocks(inner => DropSkipGotos(inner, budget)),
            _ => statement
        };

    /// <summary>
    /// 本块里 <paramref name="index"/> 之后会出现的标签，并上外层顺序续流上的标签。
    /// 循环/switch 体不往里传——那里的跳转是 break/continue，不是「跳过一段再汇合」。
    /// </summary>
    /// <summary>
    /// <paramref name="index"/> 这句结束后不经任何别的语句就能到达的标签：紧跟其后的连续标签，
    /// 若这串标签一直排到块尾，再并上外层的续流标签。
    /// </summary>
    private static HashSet<string> ImmediateLabelsAfter(
        IReadOnlyList<StructuredStatement> statements,
        int index,
        IReadOnlySet<string>? inherited)
    {
        var labels = new HashSet<string>(StringComparer.Ordinal);
        var next = index + 1;
        // ABI 占位赋值、合成 noreturn 这类不可见语句不算"中间隔着的语句"。
        while (next < statements.Count
            && (statements[next] is StructuredStatement.Label || StructuredContinuation.IsInvisible(statements[next])))
        {
            if (statements[next] is StructuredStatement.Label label)
            {
                labels.Add(label.Name);
            }

            next++;
        }

        if (next >= statements.Count && inherited is not null)
        {
            labels.UnionWith(inherited);
        }

        return labels;
    }

    private static HashSet<string> LabelsAfter(
        IReadOnlyList<StructuredStatement> statements,
        int index,
        IReadOnlySet<string>? inherited)
    {
        var labels = inherited is null
            ? new HashSet<string>(StringComparer.Ordinal)
            : new HashSet<string>(inherited, StringComparer.Ordinal);
        for (var next = index + 1; next < statements.Count; next++)
        {
            if (statements[next] is StructuredStatement.Label label)
            {
                labels.Add(label.Name);
            }
        }

        return labels;
    }

    /// <summary>
    /// 被 <c>goto L</c> 跳过的那段。L 在本块里就切到标签前；L 在外层续流上则吃掉本块剩余语句。
    /// </summary>
    private static List<StructuredStatement>? SkipRange(
        IReadOnlyList<StructuredStatement> statements,
        int index,
        string label,
        IReadOnlySet<string>? followingLabels)
    {
        if (IndexOfLabel(statements, index + 1, label) is { } labelIndex
            && labelIndex >= index + 1)
        {
            return statements.Skip(index + 1).Take(labelIndex - index - 1).ToList();
        }

        if (followingLabels is not null
            && followingLabels.Contains(label)
            && index + 1 < statements.Count)
        {
            return statements.Skip(index + 1).ToList();
        }

        return null;
    }

    private static (StructuredStatement.Block Body, string Label)? TrailingGoto(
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

    private static string? SoleGoto(StructuredStatement.Block block)
    {
        var statement = block.Statements.Length == 1 ? block.Statements[0] : null;
        return statement is StructuredStatement.Block nested
            ? SoleGoto(nested)
            : statement is StructuredStatement.Goto jump ? jump.TargetLabel : null;
    }

    private static int? IndexOfLabel(
        IReadOnlyList<StructuredStatement> statements,
        int start,
        string name)
    {
        for (var index = start; index < statements.Count; index++)
        {
            if (statements[index] is StructuredStatement.Label label
                && label.Name == name)
            {
                return index;
            }
        }

        return null;
    }

    private static StructuredStatement RewriteNested(StructuredStatement statement) =>
        statement switch
        {
            StructuredStatement.Block block => DropFallthroughGotos(block),
            StructuredStatement.If conditional => Normalize(conditional with
            {
                Then = DropFallthroughGotos(conditional.Then),
                Else = conditional.Else is null
                    ? null
                    : DropFallthroughGotos(conditional.Else)
            }),
            StructuredStatement.While loop => loop with
            {
                Body = DropFallthroughGotos(loop.Body)
            },
            StructuredStatement.DoWhile loop => loop with
            {
                Body = DropFallthroughGotos(loop.Body)
            },
            StructuredStatement.For loop => loop with
            {
                Body = DropFallthroughGotos(loop.Body)
            },
            StructuredStatement.ForEach loop => loop with
            {
                Body = DropFallthroughGotos(loop.Body)
            },
            StructuredStatement.Using resource => resource with
            {
                Body = DropFallthroughGotos(resource.Body)
            },
            StructuredStatement.Switch selection => selection with
            {
                Cases = selection.Cases
                    .Select(item => item with { Body = DropFallthroughGotos(item.Body) })
                    .ToImmutableArray(),
                Default = DropFallthroughGotos(selection.Default)
            },
            StructuredStatement.Try guarded => guarded.MapBlocks(DropFallthroughGotos),
            _ => statement
        };

    /// <summary>
    /// 空分支归一。运行期检查被消掉、块尾 goto 被删掉之后，常剩下 <c>if (c) { } else { … }</c>：
    /// 真正要做的事全在 else 里，而 then 是空的。取反条件把它写成源码的样子。
    /// </summary>
    private static StructuredStatement Normalize(StructuredStatement.If conditional)
    {
        var otherwise = conditional.Else is { Statements.IsEmpty: false }
            ? conditional.Else
            : null;
        if (!conditional.Then.Statements.IsEmpty)
        {
            return conditional with { Else = otherwise };
        }

        return otherwise is null
            ? conditional with { Else = null }
            : conditional with
            {
                Condition = StructuredStatementFactory.Negate(conditional.Condition),
                Then = otherwise,
                Else = null
            };
    }

    /// <summary>
    /// 语句尾部那条「跳到紧接着的标签」的 goto。分支两侧都要看：源码里的 <c>if</c> 只写一侧，
    /// 另一侧本来就是落下来。
    /// </summary>
    private static StructuredStatement StripTrailingGoto(
        StructuredStatement statement,
        string label)
    {
        switch (statement)
        {
            case StructuredStatement.Block block:
                return StructuredStatementFactory.Block(Without(block.Statements, label));
            case StructuredStatement.If conditional:
                var then = StructuredStatementFactory.Block(
                    Without(conditional.Then.Statements, label));
                var otherwise = conditional.Else is null
                    ? null
                    : StructuredStatementFactory.Block(
                        Without(conditional.Else.Statements, label));
                if (otherwise is { Statements.IsEmpty: true })
                {
                    otherwise = null;
                }

                // 条件为真那侧空了：把条件取反，让本来落下来的那一侧成为 then。
                if (then.Statements.IsEmpty && otherwise is not null)
                {
                    return conditional with
                    {
                        Condition = StructuredStatementFactory.Negate(conditional.Condition),
                        Then = otherwise,
                        Else = null
                    };
                }

                return conditional with { Then = then, Else = otherwise };
            // try 体（和 catch 臂）的尾巴落下去就是 try 之后：finally 照样执行。
            case StructuredStatement.Try guarded:
                return guarded with
                {
                    Body = StructuredStatementFactory.Block(Without(guarded.Body.Statements, label)),
                    Handler = guarded.IsFinally || guarded.IsFault ? guarded.Handler : StructuredStatementFactory.Block(Without(guarded.Handler.Statements, label)),
                    Catches = guarded.Catches.IsDefaultOrEmpty
                        ? guarded.Catches
                        : [.. guarded.Catches.Select(clause => clause with { Body = StructuredStatementFactory.Block(Without(clause.Body.Statements, label)) })]
                };
            default:
                return statement;
        }
    }

    private static IEnumerable<StructuredStatement> Without(
        ImmutableArray<StructuredStatement> statements,
        string label)
    {
        if (statements is [.., StructuredStatement.Goto target]
            && target.TargetLabel == label)
        {
            return statements.Take(statements.Length - 1);
        }

        // 尾部是分支时再往里剥一层：两侧都跳向同一个紧邻标签的形状很常见。
        if (statements is [.., StructuredStatement.If or StructuredStatement.Block or StructuredStatement.Try] &&
            StripTrailingGoto(statements[^1], label) is var stripped
            && !ReferenceEquals(stripped, statements[^1]))
        {
            return [.. statements.Take(statements.Length - 1), stripped];
        }

        return statements;
    }

    private static void CollectTargets(
        StructuredStatement statement,
        HashSet<string> targets)
    {
        switch (statement)
        {
            case StructuredStatement.Goto target:
                targets.Add(target.TargetLabel);
                break;
            case StructuredStatement.Block block:
                foreach (var child in block.Statements)
                {
                    CollectTargets(child, targets);
                }

                break;
            case StructuredStatement.If conditional:
                CollectTargets(conditional.Then, targets);
                if (conditional.Else is { } alternative)
                {
                    CollectTargets(alternative, targets);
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
            case StructuredStatement.ForEach loop:
                CollectTargets(loop.Body, targets);
                break;
            case StructuredStatement.Using resource:
                CollectTargets(resource.Body, targets);
                break;
            case StructuredStatement.Switch selection:
                foreach (var item in selection.Cases)
                {
                    CollectTargets(item.Body, targets);
                }

                CollectTargets(selection.Default, targets);
                break;
            case StructuredStatement.Try guarded:
                foreach (var child in guarded.AllBlocks())
                {
                    CollectTargets(child, targets);
                }

                break;
        }
    }

    private static StructuredStatement.Block DropUnusedLabels(
        StructuredStatement.Block block,
        IReadOnlySet<string> referenced) =>
        StructuredStatementFactory.Block(block.Statements
            .Where(statement => statement is not StructuredStatement.Label label
                || referenced.Contains(label.Name))
            .Select(statement => DropUnusedLabelsIn(statement, referenced)));

    private static StructuredStatement DropUnusedLabelsIn(
        StructuredStatement statement,
        IReadOnlySet<string> referenced) =>
        statement switch
        {
            StructuredStatement.Block block => DropUnusedLabels(block, referenced),
            StructuredStatement.If conditional => conditional with
            {
                Then = DropUnusedLabels(conditional.Then, referenced),
                Else = conditional.Else is null
                    ? null
                    : DropUnusedLabels(conditional.Else, referenced)
            },
            StructuredStatement.While loop => loop with
            {
                Body = DropUnusedLabels(loop.Body, referenced)
            },
            StructuredStatement.DoWhile loop => loop with
            {
                Body = DropUnusedLabels(loop.Body, referenced)
            },
            StructuredStatement.For loop => loop with
            {
                Body = DropUnusedLabels(loop.Body, referenced)
            },
            StructuredStatement.ForEach loop => loop with
            {
                Body = DropUnusedLabels(loop.Body, referenced)
            },
            StructuredStatement.Using resource => resource with
            {
                Body = DropUnusedLabels(resource.Body, referenced)
            },
            StructuredStatement.Switch selection => selection with
            {
                Cases = selection.Cases
                    .Select(item => item with
                    {
                        Body = DropUnusedLabels(item.Body, referenced)
                    })
                    .ToImmutableArray(),
                Default = DropUnusedLabels(selection.Default, referenced)
            },
            StructuredStatement.Try guarded => guarded.MapBlocks(block => DropUnusedLabels(block, referenced)),
            _ => statement
        };
}
