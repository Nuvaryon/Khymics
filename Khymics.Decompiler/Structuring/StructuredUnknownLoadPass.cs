using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// jump table 把 usage 页基址和 <c>load.unknown(页, 位移)</c> 拆到两个前驱；
/// 结构化抄进同一条 case 之后，语义层那一轮已经跑过了。这里按语句序列
/// 再折一次，查找表和 <see cref="UnknownLoadFolding"/> 相同，不按脚本名猜。
///
/// 数组字段赋值和 <c>if (load.unknown(arr, 24))</c> 也不在同一段连续语义句里：
/// 条件、Then 各自是新的片段。64 位 <c>Il2CppArray.max_length@24 / vector@32</c>
/// 从 2020 到 6000 没变，缺的是把父块到达定义带进折叠，而不是猜类型名。
///
/// 中段 case 的页寄存器常是 <c>Default</c>，但兄弟臂里有页常量。
/// <see cref="UsagePageRecovery"/> 只在 usage 表对 <c>page+off</c> 唯一命中、
/// 且基址仍是未绑定页寄存器时才补，不把数组头位移收成 GOT 槽。
/// </summary>
public sealed class StructuredUnknownLoadPass : IStructuredResugaringPass
{
    private sealed record FragmentState(
        IReadOnlyDictionary<int, ArrayByteCursor> Cursors,
        HashSet<int> Captured,
        HashSet<int> Read);

    public StructuredStatement.Block Rewrite(
        StructuredStatement.Block body,
        StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        if (context.FieldLookup is not { } lookup)
        {
            return body;
        }

        var pages = new HashSet<ulong>();
        UsagePageRecovery.Collect(body, pages);
        UsagePageRecovery.Collect(context.Semantic, pages);
        var captured = ExpressionInliningPass.CapturedWrites(body);
        var typeInfos = new Dictionary<int, SemanticExpression?>();
        UsagePageRecovery.CollectTypeInfos(body, typeInfos, captured);
        // 片段里看不见循环游标在别处的初值和步进（`p = arr + 40` 在外层、`p += 8` 在回边上），
        // 按片段收会把 `load(p, j << 3)` 当成数组对象上折了头的下标：整方法的游标表带进每次片段折叠。
        var state = new FragmentState(
            ArrayAddressing.CollectByteCursors(context.Semantic),
            captured,
            ReadLocals(body));
        return DropUnusedKlassPointerAssigns(
            RewriteBlock(
                body,
                lookup,
                new Dictionary<int, SemanticExpression>(),
                pages,
                typeInfos,
                state),
            lookup,
            new HashSet<int>());
    }

    /// <summary>整棵结构化树里被读过的局部：出现次数去掉作为赋值目标的那几次还剩的。片段里没人读的赋值，读它的可能在片段外（循环头、汇合之后）。</summary>
    private static HashSet<int> ReadLocals(StructuredStatement.Block body)
    {
        var counts = StructuredExpressionWalk.CountLocals(body);
        foreach (var statement in StructuredExpressionWalk.Semantics(body))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target } && counts.TryGetValue(target.Id, out var count))
            {
                counts[target.Id] = count - 1;
            }
        }

        return counts.Where(pair => pair.Value > 0).Select(pair => pair.Key).ToHashSet();
    }

    /// <summary>
    /// <c>klass-&gt;static_fields / rgctx / cast_class</c> 是运行时指针，源码没有
    /// 这次赋值。jump table 把同一 SSA 写进多个 case 之后，方法级 DCE 会因为
    /// 另一臂读过同号局部而留下死存储。按汇合后的活跃变量、在臂内删。
    /// 位移来自画像，不是写死的 184。
    /// </summary>
    private static StructuredStatement.Block DropUnusedKlassPointerAssigns(
        StructuredStatement.Block block,
        IInstanceFieldLookup lookup,
        IReadOnlySet<int> liveOut)
    {
        var live = new HashSet<int>(liveOut);
        var output = new List<StructuredStatement>();
        for (var index = block.Statements.Length - 1; index >= 0; index--)
        {
            var statement = CleanKlassPointerAssigns(block.Statements[index], lookup, live);
            if (statement is null)
            {
                continue;
            }

            output.Add(statement);
        }

        output.Reverse();
        return StructuredStatementFactory.Block(output);
    }

    private static StructuredStatement? CleanKlassPointerAssigns(
        StructuredStatement statement,
        IInstanceFieldLookup lookup,
        HashSet<int> live)
    {
        if (IsUnusedKlassPointerAssign(statement, lookup, live))
        {
            return null;
        }

        switch (statement)
        {
            case StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local local
                } assign
            } semantic:
                live.Remove(local.Id);
                AddReads(assign.Value, live);
                if (assign.Target is not SemanticExpression.Local)
                {
                    AddReads(assign.Target, live);
                }

                return semantic;
            case StructuredStatement.If conditional:
            {
                var then = DropUnusedKlassPointerAssigns(conditional.Then, lookup, live);
                var els = conditional.Else is null
                    ? null
                    : DropUnusedKlassPointerAssigns(conditional.Else, lookup, live);
                AddReads(conditional.Condition, live);
                AddReads(then, live);
                if (els is not null)
                {
                    AddReads(els, live);
                }

                return conditional with
                {
                    Then = then,
                    Else = els
                };
            }
            case StructuredStatement.Switch selection:
            {
                var cases = selection.Cases
                    .Select(arm => arm with
                    {
                        Body = DropUnusedKlassPointerAssigns(arm.Body, lookup, live)
                    })
                    .ToImmutableArray();
                var fallback = DropUnusedKlassPointerAssigns(selection.Default, lookup, live);
                AddReads(selection.Selector, live);
                foreach (var arm in cases)
                {
                    AddReads(arm.Body, live);
                }

                AddReads(fallback, live);
                return selection with
                {
                    Cases = cases,
                    Default = fallback
                };
            }
            case StructuredStatement.While loop:
            {
                var carried = new HashSet<int>(live);
                AddReads(loop.Condition, carried);
                AddReads(loop.Body, carried);
                var body = DropUnusedKlassPointerAssigns(loop.Body, lookup, carried);
                AddReads(loop.Condition, live);
                AddReads(body, live);
                return loop with { Body = body };
            }
            case StructuredStatement.DoWhile loop:
            {
                var carried = new HashSet<int>(live);
                AddReads(loop.Condition, carried);
                AddReads(loop.Body, carried);
                var body = DropUnusedKlassPointerAssigns(loop.Body, lookup, carried);
                AddReads(loop.Condition, live);
                AddReads(body, live);
                return loop with { Body = body };
            }
            case StructuredStatement.For loop:
            {
                var carried = new HashSet<int>(live);
                AddReads(loop.Condition, carried);
                AddReads(loop.Iterator.Value, carried);
                AddReads(loop.Body, carried);
                var body = DropUnusedKlassPointerAssigns(loop.Body, lookup, carried);
                AddReads(loop.Condition, live);
                AddReads(loop.Iterator.Value, live);
                AddReads(body, live);
                if (loop.Initializer.Target is SemanticExpression.Local init)
                {
                    live.Remove(init.Id);
                }

                AddReads(loop.Initializer.Value, live);
                return loop with { Body = body };
            }
            case StructuredStatement.Block nested:
            {
                var cleaned = DropUnusedKlassPointerAssigns(nested, lookup, live);
                AddReads(cleaned, live);
                return cleaned;
            }
            case StructuredStatement.Try guarded:
            {
                var body = DropUnusedKlassPointerAssigns(guarded.Body, lookup, live);
                var handler = DropUnusedKlassPointerAssigns(guarded.Handler, lookup, live);
                AddReads(body, live);
                AddReads(handler, live);
                return guarded with
                {
                    Body = body,
                    Handler = handler
                };
            }
            default:
                AddReads(statement, live);
                return statement;
        }
    }

    private static bool IsUnusedKlassPointerAssign(
        StructuredStatement statement,
        IInstanceFieldLookup lookup,
        IReadOnlySet<int> live) =>
        statement is StructuredStatement.Semantic
        {
            Statement: SemanticStatement.Assign
            {
                Target: SemanticExpression.Local local,
                Value: SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.unknown" or "load.compound",
                    Arguments.Length: >= 2
                } load
            }
        }
        && !live.Contains(local.Id)
        && SemanticConstants.TryInt64(load.Arguments[1], out var offset)
        && RuntimeStructureQueries.IsKlassPointerDisplacement(lookup, offset);

    private static void AddReads(StructuredStatement statement, ISet<int> live)
    {
        switch (statement)
        {
            case StructuredStatement.Semantic semantic:
                AddReads(semantic.Statement, live);
                return;
            case StructuredStatement.Block nested:
                foreach (var child in nested.Statements)
                {
                    AddReads(child, live);
                }

                return;
            case StructuredStatement.If conditional:
                AddReads(conditional.Condition, live);
                AddReads(conditional.Then, live);
                if (conditional.Else is { } els)
                {
                    AddReads(els, live);
                }

                return;
            case StructuredStatement.While loop:
                AddReads(loop.Condition, live);
                AddReads(loop.Body, live);
                return;
            case StructuredStatement.DoWhile loop:
                AddReads(loop.Condition, live);
                AddReads(loop.Body, live);
                return;
            case StructuredStatement.For loop:
                AddReads(loop.Initializer.Value, live);
                if (loop.Initializer.Target is not SemanticExpression.Local)
                {
                    AddReads(loop.Initializer.Target, live);
                }

                AddReads(loop.Condition, live);
                AddReads(loop.Iterator.Value, live);
                AddReads(loop.Body, live);
                return;
            case StructuredStatement.Switch selection:
                AddReads(selection.Selector, live);
                foreach (var arm in selection.Cases)
                {
                    AddReads(arm.Body, live);
                }

                AddReads(selection.Default, live);
                return;
            case StructuredStatement.Try guarded:
                AddReads(guarded.Body, live);
                AddReads(guarded.Handler, live);
                return;
            case StructuredStatement.Label:
            case StructuredStatement.Goto:
            case StructuredStatement.Break:
            case StructuredStatement.Continue:
                return;
        }
    }

    private static void AddReads(SemanticStatement statement, ISet<int> live)
    {
        if (statement is SemanticStatement.Assign assign)
        {
            AddReads(assign.Value, live);
            if (assign.Target is not SemanticExpression.Local)
            {
                AddReads(assign.Target, live);
            }

            return;
        }

        foreach (var expression in SemanticExpressionWalk.All(statement))
        {
            if (expression is SemanticExpression.Local local)
            {
                live.Add(local.Id);
            }
        }
    }

    private static void AddReads(SemanticExpression expression, ISet<int> live)
    {
        foreach (var node in SemanticExpressionWalk.All(expression))
        {
            if (node is SemanticExpression.Local local)
            {
                live.Add(local.Id);
            }
        }
    }

    private static StructuredStatement.Block RewriteBlock(
        StructuredStatement.Block block,
        IInstanceFieldLookup lookup,
        Dictionary<int, SemanticExpression> reaching,
        IReadOnlySet<ulong> pages,
        IReadOnlyDictionary<int, SemanticExpression?> typeInfos,
        FragmentState state)
    {
        var output = new List<StructuredStatement>();
        var run = new List<StructuredStatement.Semantic>();
        foreach (var statement in block.Statements)
        {
            if (statement is StructuredStatement.Semantic semantic)
            {
                run.Add(semantic);
                continue;
            }

            Flush(run, lookup, reaching, pages, typeInfos, state, output);
            // 标签是汇合点：goto 过来的那些路径上没有直落这条路记下的定义（RopeVisual.UpdateRope 三臂汇到同一个
            // `store.unknown(v, x8, 4)`，x8 一臂是 `&_pos[i]`、两臂是 `&_pos[i + 1]`，以前全照直落那臂写成 `_pos[i + 1].y`）。
            // 标签藏在子块里时，从它落出来的路径同样走到后面的语句。
            if (statement is StructuredStatement.Label)
            {
                reaching.Clear();
            }

            output.Add(RewriteNested(statement, lookup, reaching, pages, typeInfos, state));
            if (statement is not StructuredStatement.Label && HasLabel(statement))
            {
                reaching.Clear();
            }
        }

        Flush(run, lookup, reaching, pages, typeInfos, state, output);
        return StructuredStatementFactory.Block(output);
    }

    private static bool HasLabel(StructuredStatement statement) =>
        statement switch
        {
            StructuredStatement.Label => true,
            StructuredStatement.Block block => block.Statements.Any(HasLabel),
            StructuredStatement.If conditional => HasLabel(conditional.Then) || conditional.Else is { } otherwise && HasLabel(otherwise),
            StructuredStatement.While loop => HasLabel(loop.Body),
            StructuredStatement.DoWhile loop => HasLabel(loop.Body),
            StructuredStatement.For loop => HasLabel(loop.Body),
            StructuredStatement.ForEach loop => HasLabel(loop.Body),
            StructuredStatement.Using scope => HasLabel(scope.Body),
            StructuredStatement.Switch selection => selection.Cases.Any(item => HasLabel(item.Body)) || HasLabel(selection.Default),
            StructuredStatement.Try guarded => HasLabel(guarded.Body) || HasLabel(guarded.Handler),
            _ => false
        };

    private static StructuredStatement RewriteNested(
        StructuredStatement statement,
        IInstanceFieldLookup lookup,
        Dictionary<int, SemanticExpression> reaching,
        IReadOnlySet<ulong> pages,
        IReadOnlyDictionary<int, SemanticExpression?> typeInfos,
        FragmentState state) =>
        statement switch
        {
            StructuredStatement.Block nested =>
                RewriteBlock(nested, lookup, reaching, pages, typeInfos, state),
            StructuredStatement.If conditional =>
                RewriteIf(conditional, lookup, reaching, pages, typeInfos, state),
            StructuredStatement.While loop =>
                RewriteWhile(loop, lookup, reaching, pages, typeInfos, state),
            StructuredStatement.DoWhile loop =>
                RewriteDoWhile(loop, lookup, reaching, pages, typeInfos, state),
            StructuredStatement.For loop =>
                RewriteFor(loop, lookup, reaching, pages, typeInfos, state),
            StructuredStatement.Switch selection =>
                RewriteSwitch(selection, lookup, reaching, pages, typeInfos, state),
            StructuredStatement.Try guarded =>
                RewriteTry(guarded, lookup, reaching, pages, typeInfos, state),
            _ => statement
        };

    private static StructuredStatement.If RewriteIf(
        StructuredStatement.If conditional,
        IInstanceFieldLookup lookup,
        Dictionary<int, SemanticExpression> reaching,
        IReadOnlySet<ulong> pages,
        IReadOnlyDictionary<int, SemanticExpression?> typeInfos,
        FragmentState state)
    {
        var condition = FoldExpression(conditional.Condition, lookup, reaching, pages, typeInfos, state);
        DropByRef(reaching, conditional.Condition);
        var then = RewriteChild(conditional.Then, lookup, reaching, pages, typeInfos, state);
        var els = conditional.Else is null
            ? null
            : RewriteChild(conditional.Else, lookup, reaching, pages, typeInfos, state);
        DropWrites(reaching, then);
        if (els is not null)
        {
            DropWrites(reaching, els);
        }

        return conditional with
        {
            Condition = condition,
            Then = then,
            Else = els
        };
    }

    private static StructuredStatement.While RewriteWhile(
        StructuredStatement.While loop,
        IInstanceFieldLookup lookup,
        Dictionary<int, SemanticExpression> reaching,
        IReadOnlySet<ulong> pages,
        IReadOnlyDictionary<int, SemanticExpression?> typeInfos,
        FragmentState state)
    {
        var loopReach = LoopCarriedReaching(reaching, loop.Body);
        var condition = FoldExpression(loop.Condition, lookup, loopReach, pages, typeInfos, state);
        DropByRef(loopReach, loop.Condition);
        var body = RewriteChild(loop.Body, lookup, loopReach, pages, typeInfos, state);
        DropWrites(reaching, body);
        DropByRef(reaching, loop.Condition);
        return loop with
        {
            Condition = condition,
            Body = body
        };
    }

    private static StructuredStatement.DoWhile RewriteDoWhile(
        StructuredStatement.DoWhile loop,
        IInstanceFieldLookup lookup,
        Dictionary<int, SemanticExpression> reaching,
        IReadOnlySet<ulong> pages,
        IReadOnlyDictionary<int, SemanticExpression?> typeInfos,
        FragmentState state)
    {
        var bodyReach = LoopCarriedReaching(reaching, loop.Body);
        // 第二圈起，体看到的是上一圈条件求值之后的值。
        DropByRef(bodyReach, loop.Condition);
        var body = RewriteBlock(loop.Body, lookup, bodyReach, pages, typeInfos, state);
        var condition = FoldExpression(loop.Condition, lookup, bodyReach, pages, typeInfos, state);
        DropWrites(reaching, body);
        DropByRef(reaching, loop.Condition);
        return loop with
        {
            Body = body,
            Condition = condition
        };
    }

    private static StructuredStatement.For RewriteFor(
        StructuredStatement.For loop,
        IInstanceFieldLookup lookup,
        Dictionary<int, SemanticExpression> reaching,
        IReadOnlySet<ulong> pages,
        IReadOnlyDictionary<int, SemanticExpression?> typeInfos,
        FragmentState state)
    {
        var initializer = FoldAssign(loop.Initializer, lookup, reaching, pages, typeInfos, state);
        var initReach = Copy(reaching);
        NoteAssign(initializer, initReach);
        ForgetLoopCarried(initReach, loop.Body, loop.Iterator);
        DropByRef(initReach, loop.Iterator.Value);
        var condition = FoldExpression(loop.Condition, lookup, initReach, pages, typeInfos, state);
        DropByRef(initReach, loop.Condition);
        var body = RewriteChild(loop.Body, lookup, initReach, pages, typeInfos, state);
        var iterator = FoldAssign(loop.Iterator, lookup, initReach, pages, typeInfos, state);
        DropWrites(reaching, body);
        DropWrittenLocal(reaching, initializer);
        DropWrittenLocal(reaching, iterator);
        DropByRef(reaching, loop.Initializer.Value);
        DropByRef(reaching, loop.Condition);
        DropByRef(reaching, loop.Iterator.Value);
        return loop with
        {
            Initializer = initializer,
            Condition = condition,
            Iterator = iterator,
            Body = body
        };
    }

    /// <summary>
    /// 循环体（或 for 的 iterator）会写的局部，入口初值不是回边之后的值。
    /// 带着 <c>depth = 0</c> 去折体里的 <c>depth != 0</c> 会收成 <c>0 != 0</c>。
    /// while / do / for 都一样，和 Unity / metadata 版本无关。
    /// </summary>
    private static Dictionary<int, SemanticExpression> LoopCarriedReaching(
        IReadOnlyDictionary<int, SemanticExpression> reaching,
        StructuredStatement.Block body)
    {
        var loopReach = Copy(reaching);
        DropWrites(loopReach, body);
        return loopReach;
    }

    private static void ForgetLoopCarried(
        Dictionary<int, SemanticExpression> reaching,
        StructuredStatement.Block body,
        SemanticStatement.Assign iterator)
    {
        DropWrites(reaching, body);
        DropWrittenLocal(reaching, iterator);
    }

    private static StructuredStatement.Switch RewriteSwitch(
        StructuredStatement.Switch selection,
        IInstanceFieldLookup lookup,
        Dictionary<int, SemanticExpression> reaching,
        IReadOnlySet<ulong> pages,
        IReadOnlyDictionary<int, SemanticExpression?> typeInfos,
        FragmentState state)
    {
        var selector = FoldExpression(selection.Selector, lookup, reaching, pages, typeInfos, state);
        DropByRef(reaching, selection.Selector);
        var regionPages = new HashSet<ulong>();
        UsagePageRecovery.Collect(selection, regionPages);
        var casePages = regionPages.Count > 0 ? regionPages : pages;
        var regionTypes = new Dictionary<int, SemanticExpression?>();
        UsagePageRecovery.CollectTypeInfos(selection, regionTypes, state.Captured);
        var caseTypes = regionTypes.Count > 0 ? regionTypes : typeInfos;
        var cases = selection.Cases
            .Select(arm => arm with
            {
                Body = RewriteChild(arm.Body, lookup, reaching, casePages, caseTypes, state)
            })
            .ToImmutableArray();
        var fallback = RewriteChild(selection.Default, lookup, reaching, casePages, caseTypes, state);
        foreach (var arm in cases)
        {
            DropWrites(reaching, arm.Body);
        }

        DropWrites(reaching, fallback);
        return selection with
        {
            Selector = selector,
            Cases = cases,
            Default = fallback
        };
    }

    private static StructuredStatement.Try RewriteTry(
        StructuredStatement.Try guarded,
        IInstanceFieldLookup lookup,
        Dictionary<int, SemanticExpression> reaching,
        IReadOnlySet<ulong> pages,
        IReadOnlyDictionary<int, SemanticExpression?> typeInfos,
        FragmentState state)
    {
        var body = RewriteChild(guarded.Body, lookup, reaching, pages, typeInfos, state);
        var handler = RewriteChild(guarded.Handler, lookup, reaching, pages, typeInfos, state);
        DropWrites(reaching, body);
        DropWrites(reaching, handler);
        return guarded with
        {
            Body = body,
            Handler = handler
        };
    }

    private static StructuredStatement.Block RewriteChild(
        StructuredStatement.Block block,
        IInstanceFieldLookup lookup,
        IReadOnlyDictionary<int, SemanticExpression> reaching,
        IReadOnlySet<ulong> pages,
        IReadOnlyDictionary<int, SemanticExpression?> typeInfos,
        FragmentState state) =>
        RewriteBlock(block, lookup, Copy(reaching), pages, typeInfos, state);

    private static void Flush(
        List<StructuredStatement.Semantic> run,
        IInstanceFieldLookup lookup,
        Dictionary<int, SemanticExpression> reaching,
        IReadOnlySet<ulong> pages,
        IReadOnlyDictionary<int, SemanticExpression?> typeInfos,
        FragmentState state,
        List<StructuredStatement> output)
    {
        if (run.Count == 0)
        {
            return;
        }

        var folded = Fold(run, lookup, reaching, pages, typeInfos, state);
        NoteAssigns(folded, reaching, state.Captured);
        output.AddRange(folded);
        run.Clear();
    }

    private static IReadOnlyList<StructuredStatement> Fold(
        IReadOnlyList<StructuredStatement.Semantic> run,
        IInstanceFieldLookup lookup,
        IReadOnlyDictionary<int, SemanticExpression> reaching,
        IReadOnlySet<ulong> pages,
        IReadOnlyDictionary<int, SemanticExpression?> typeInfos,
        FragmentState state)
    {
        var evidence = run[0].Evidence;
        var dummyType = new TypeConstraint.Unknown(evidence);
        var method = new SemanticMethod(
            new MethodKey(new TypeKey("StructuredUnknownLoad", "", "Fragment"), "Run"),
            true,
            dummyType,
            []);
        method.EntryBlockId = 0;
        method.AddBlock(
            new SemanticBlock(
                0,
                run.Select(item => item.Statement).ToImmutableArray()));
        var seeded = SeededReaching(
            lookup,
            reaching,
            pages,
            typeInfos,
            run.Select(item => item.Statement));
        var current = method;
        var totalFolded = 0;
        if (Pipeline.SemanticPhaseRunner.HasUnresolvedLoads(current))
        {
            var accessFolded = AccessPathFolding.Apply(current, lookup, exactLoads: false, outerDefinitions: seeded);
            current = accessFolded.Method;
            totalFolded += accessFolded.Folded;
            var lanesFolded = AccessPathFolding.ResolveLeftoverLaneReads(current, lookup, outerDefinitions: seeded);
            current = lanesFolded.Method;
            totalFolded += lanesFolded.Folded;
        }

        if (Pipeline.SemanticPhaseRunner.HasUnresolvedLoads(current))
        {
            var loaded = UnknownLoadFolding.Apply(current, lookup, seeded, state.Cursors, state.Read);
            current = loaded.Method;
            totalFolded += loaded.Folded;
            if (loaded.Folded > 0 && Pipeline.SemanticPhaseRunner.HasUnresolvedLoads(current))
            {
                var loadedAgain = UnknownLoadFolding.Apply(current, lookup, seeded, state.Cursors, state.Read);
                current = loadedAgain.Method;
                totalFolded += loadedAgain.Folded;
            }

            if (Pipeline.SemanticPhaseRunner.HasUnresolvedLoads(current))
            {
                var lanesAfter = AccessPathFolding.ResolveLeftoverLaneReads(current, lookup, outerDefinitions: seeded);
                current = lanesAfter.Method;
                totalFolded += lanesAfter.Folded;
            }
        }

        if (Pipeline.SemanticPhaseRunner.HasUnresolvedStores(current))
        {
            var stored = UnknownStoreFolding.Apply(current, lookup, seeded, state.Cursors);
            current = stored.Method;
            totalFolded += stored.Folded;
        }

        if (totalFolded == 0)
        {
            return run;
        }

        return current.Blocks[0].Statements
            .Select(statement => (StructuredStatement)new StructuredStatement.Semantic(
                statement,
                statement.Evidence))
            .ToArray();
    }

    private static SemanticExpression FoldExpression(
        SemanticExpression expression,
        IInstanceFieldLookup lookup,
        IReadOnlyDictionary<int, SemanticExpression> reaching,
        IReadOnlySet<ulong> pages,
        IReadOnlyDictionary<int, SemanticExpression?> typeInfos,
        FragmentState state)
    {
        var evidence = expression.Evidence;
        var dummyType = new TypeConstraint.Unknown(evidence);
        var method = new SemanticMethod(
            new MethodKey(new TypeKey("StructuredUnknownLoad", "", "Fragment"), "Expr"),
            true,
            dummyType,
            []);
        method.EntryBlockId = 0;
        method.AddBlock(
            new SemanticBlock(
                0,
                [new SemanticStatement.Return(expression, evidence)]));
        if (!Pipeline.SemanticPhaseRunner.HasUnresolvedLoads(method))
        {
            return expression;
        }

        var seeded = Copy(reaching);
        // 式子自己按引用交出去的局部（内联进同一条件的 `TryGetValue(k, out v) && v.m.Contains(o)`）：读到的是调用写的值，不是之前的定义。
        DropByRef(seeded, expression);
        UsagePageRecovery.Seed(lookup, pages, seeded, expression);
        UsagePageRecovery.SeedTypeInfos(lookup, pages, typeInfos, seeded, expression);
        var accessFolded = AccessPathFolding.Apply(method, lookup, exactLoads: false, outerDefinitions: seeded);
        var lanesFolded = AccessPathFolding.ResolveLeftoverLaneReads(accessFolded.Method, lookup, outerDefinitions: seeded);
        var afterAccess = lanesFolded.Method;
        var once = Pipeline.SemanticPhaseRunner.HasUnresolvedLoads(afterAccess)
            ? UnknownLoadFolding.Apply(afterAccess, lookup, seeded, state.Cursors)
            : new UnknownLoadFoldingResult(afterAccess, 0);
        if (accessFolded.Folded + lanesFolded.Folded + once.Folded == 0)
        {
            return expression;
        }

        var finalMethod = Pipeline.SemanticPhaseRunner.HasUnresolvedLoads(once.Method)
            ? UnknownLoadFolding.Apply(once.Method, lookup, seeded, state.Cursors).Method
            : once.Method;
        if (Pipeline.SemanticPhaseRunner.HasUnresolvedLoads(finalMethod))
        {
            finalMethod = AccessPathFolding.ResolveLeftoverLaneReads(finalMethod, lookup, outerDefinitions: seeded).Method;
        }
        return finalMethod.Blocks[0].Statements[0] is SemanticStatement.Return { Value: { } value }
            ? value
            : expression;
    }

    private static Dictionary<int, SemanticExpression> SeededReaching(
        IInstanceFieldLookup lookup,
        IReadOnlyDictionary<int, SemanticExpression> reaching,
        IReadOnlySet<ulong> pages,
        IReadOnlyDictionary<int, SemanticExpression?> typeInfos,
        IEnumerable<SemanticStatement> statements)
    {
        var seeded = Copy(reaching);
        UsagePageRecovery.Seed(lookup, pages, seeded, statements);
        UsagePageRecovery.SeedTypeInfos(lookup, pages, typeInfos, seeded, statements);
        return seeded;
    }

    private static SemanticStatement.Assign FoldAssign(
        SemanticStatement.Assign assign,
        IInstanceFieldLookup lookup,
        IReadOnlyDictionary<int, SemanticExpression> reaching,
        IReadOnlySet<ulong> pages,
        IReadOnlyDictionary<int, SemanticExpression?> typeInfos,
        FragmentState state)
    {
        var value = FoldExpression(assign.Value, lookup, reaching, pages, typeInfos, state);
        return ReferenceEquals(value, assign.Value)
            ? assign
            : assign with { Value = value };
    }

    private static void NoteAssigns(
        IEnumerable<StructuredStatement> statements,
        Dictionary<int, SemanticExpression> reaching,
        HashSet<int> captured)
    {
        foreach (var statement in statements)
        {
            if (statement is not StructuredStatement.Semantic { Statement: var semantic })
            {
                continue;
            }

            foreach (var root in SemanticExpressionWalk.Roots(semantic))
            {
                DropByRef(reaching, root);
            }

            if (semantic is SemanticStatement.Assign assign)
            {
                if (SemanticExpressionWalk.All(assign).Any(node => node is SemanticExpression.Local local && captured.Contains(local.Id)))
                {
                    if (assign.Target is SemanticExpression.Local target)
                    {
                        reaching.Remove(target.Id);
                    }

                    continue;
                }

                NoteAssign(assign, reaching);
            }
        }
    }

    /// <summary>
    /// 作为引用实参（ref / out，或形参类型未知）交给调用的局部，调用之后的值是被调方写的，之前记的定义作废：
    /// EventCenterMgr.RegisterEvent 的 out 槽调用前先清零（<c>t = null</c>），<c>TryGetValue(type, out t)</c> 之后读
    /// <c>t.TheObjs</c>，以前照那次清零折成 <c>0.ContainsKey(o)</c>（静默错码）。
    /// </summary>
    private static void DropByRef(Dictionary<int, SemanticExpression> reaching, SemanticExpression? expression)
    {
        if (expression is null)
        {
            return;
        }

        foreach (var id in SemanticFlow.ByRefLocals(expression))
        {
            reaching.Remove(id);
        }
    }

    private static void NoteAssign(
        SemanticStatement.Assign assign,
        Dictionary<int, SemanticExpression> reaching)
    {
        if (assign.Target is not SemanticExpression.Local local)
        {
            return;
        }

        // `p = p + 8` 是递推：记成定义会让地址剥离绕回自己。
        if (SemanticDefinitions.IsRecurrence(local.Id, assign.Value))
        {
            reaching.Remove(local.Id);
            return;
        }

        reaching[local.Id] = assign.Value;
    }

    private static void DropWrites(
        Dictionary<int, SemanticExpression> reaching,
        StructuredStatement.Block block)
    {
        var written = new HashSet<int>();
        CollectAssigned(block, written);
        foreach (var id in written)
        {
            reaching.Remove(id);
        }
    }

    private static void DropWrittenLocal(
        Dictionary<int, SemanticExpression> reaching,
        SemanticStatement.Assign assign)
    {
        if (assign.Target is SemanticExpression.Local local)
        {
            reaching.Remove(local.Id);
        }
    }

    private static void CollectAssigned(StructuredStatement statement, ISet<int> ids)
    {
        switch (statement)
        {
            case StructuredStatement.Semantic { Statement: var semantic }:
                if (semantic is SemanticStatement.Assign { Target: SemanticExpression.Local local })
                {
                    ids.Add(local.Id);
                }

                foreach (var root in SemanticExpressionWalk.Roots(semantic))
                {
                    ids.UnionWith(SemanticFlow.ByRefLocals(root));
                }

                return;
            case StructuredStatement.Block nested:
                foreach (var child in nested.Statements)
                {
                    CollectAssigned(child, ids);
                }

                return;
            case StructuredStatement.If conditional:
                ids.UnionWith(SemanticFlow.ByRefLocals(conditional.Condition));
                CollectAssigned(conditional.Then, ids);
                if (conditional.Else is { } els)
                {
                    CollectAssigned(els, ids);
                }

                return;
            case StructuredStatement.While loop:
                ids.UnionWith(SemanticFlow.ByRefLocals(loop.Condition));
                CollectAssigned(loop.Body, ids);
                return;
            case StructuredStatement.DoWhile loop:
                ids.UnionWith(SemanticFlow.ByRefLocals(loop.Condition));
                CollectAssigned(loop.Body, ids);
                return;
            case StructuredStatement.For loop:
                if (loop.Initializer.Target is SemanticExpression.Local init)
                {
                    ids.Add(init.Id);
                }

                if (loop.Iterator.Target is SemanticExpression.Local step)
                {
                    ids.Add(step.Id);
                }

                ids.UnionWith(SemanticFlow.ByRefLocals(loop.Condition));
                ids.UnionWith(SemanticFlow.ByRefLocals(loop.Iterator.Value));
                CollectAssigned(loop.Body, ids);
                return;
            case StructuredStatement.Switch selection:
                ids.UnionWith(SemanticFlow.ByRefLocals(selection.Selector));
                foreach (var arm in selection.Cases)
                {
                    CollectAssigned(arm.Body, ids);
                }

                CollectAssigned(selection.Default, ids);
                return;
            case StructuredStatement.Try guarded:
                CollectAssigned(guarded.Body, ids);
                CollectAssigned(guarded.Handler, ids);
                return;
        }
    }

    private static Dictionary<int, SemanticExpression> Copy(
        IReadOnlyDictionary<int, SemanticExpression> reaching) =>
        new(reaching);
}
