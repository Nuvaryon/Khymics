using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Structuring;

public sealed class ForLoopResugaringPass : IStructuredResugaringPass
{
    /// <summary>正在改写的语句外面套着几层 try（剥 continue 前的步进拷贝时用）。</summary>
    private int tryDepth;

    /// <summary>整个方法体（改写之前）里每个局部出现的次数：判断循环头的临时量在循环外还有没有人读。</summary>
    private Dictionary<int, int>? bodyCounts;

    /// <summary>新造局部（倒数循环收回 for 时的计数）的下一个编号：整个方法里没用过的。</summary>
    private int nextLocal;

    /// <summary>整个方法体（改写之前）上的活跃性：问某条原始循环语句之后局部还活不活（体末上界能不能折进条件）。</summary>
    private StructuredLiveness? liveness;

    /// <summary>
    /// then 臂外面那个 if 的条件和 if 之前的语句：臂里的 do-while 改 for 时用来证首轮条件成立
    /// （do-while 至少跑一轮，for 先测条件）。
    /// </summary>
    // Outer：这条 if 所在的块自己的守卫（块是外层 if 的分支时），循环前的直线可以顺着它往外接。
    private sealed record EntryGuard(SemanticExpression Condition, IReadOnlyList<StructuredStatement> Preceding, EntryGuard? Outer = null);

    public StructuredStatement.Block Rewrite(
        StructuredStatement.Block body,
        StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        var counts = StructuredExpressionWalk.CountLocals(body);
        var run = new ForLoopResugaringPass
        {
            tryDepth = 0,
            bodyCounts = counts,
            nextLocal = StructuredLocalNumbering.NextOuterId(counts.Keys),
            liveness = new StructuredLiveness(body)
        };
        return run.RewriteBlock(body);
    }

    private StructuredStatement.Block RewriteBlock(StructuredStatement.Block block, EntryGuard? guard = null)
    {
        // 改写、摊平后的语句 → 树里原来那条语句（活跃性按原树的位置问）。摊平会重建循环对象，所以逐句摊：
        // 一句原语句摊完仍是一句的，记下它的来源（摊平本来就逐句独立，与整块摊平同一个结果）。
        var origins = new Dictionary<StructuredStatement, StructuredStatement>(ReferenceEqualityComparer.Instance);
        var flattened = new List<StructuredStatement>(block.Statements.Length);
        for (var at = 0; at < block.Statements.Length; at++)
        {
            var pieces = StructuredBlocks.Flatten(StructuredStatementFactory.Block([RewriteNested(block.Statements[at], block.Statements, at, guard)])).Statements;
            if (pieces.Length == 1)
            {
                origins.TryAdd(pieces[0], block.Statements[at]);
            }

            flattened.AddRange(pieces);
        }

        var nested = flattened.ToArray();
        var result = new List<StructuredStatement>();
        for (var index = 0; index < nested.Length; index++)
        {
            var following = nested.Skip(index + 1);
            // 循环紧前面的标签被体里的 goto 跳回：体末尾那条就是 while 的回边（与落到体尾等价），删掉；
            // 体中间还有跳回去的，那是跳过步进 / 重新初始化的转移，收成 for 会改掉它的语义，这条循环不动。
            if (HeadLabels(result) is { Count: > 0 } heads
                && nested[index] is StructuredStatement.While or StructuredStatement.DoWhile)
            {
                if (nested[index] is StructuredStatement.While headed
                    && headed.Body.Statements is [.., StructuredStatement.Goto trailing]
                    && heads.Contains(trailing.TargetLabel))
                {
                    // 去掉回边之后再按 while 重整一次（步进下沉之前被那条 goto 挡着）。
                    nested[index] = RewriteWhile(headed with
                    {
                        Body = StructuredStatementFactory.Block(headed.Body.Statements[..^1])
                    });
                }

                if (JumpsToAny(nested[index], heads))
                {
                    result.Add(nested[index]);
                    continue;
                }

                // 标签只能从它所在的块（及其内层）跳进来：整块里再没人跳它，就是个空标签，删掉免得挡住初值。
                foreach (var head in heads)
                {
                    var single = new HashSet<string>(StringComparer.Ordinal) { head };
                    if (!result.Any(statement => JumpsToAny(statement, single))
                        && !nested.Any(statement => JumpsToAny(statement, single)))
                    {
                        result.RemoveAll(statement => statement is StructuredStatement.Label label && label.Name == head);
                    }
                }
            }

            // ARM64 il2cpp (Unity 2020–6000) sometimes keeps the native
            // induction value in a wide register and materialises the actual
            // array index at the top of a ``while (true)``:
            //
            //     i = base - C;
            //     if ((int)i >= bound) break;
            //     ...;
            //     base++;
            //
            // This is the same counted loop as ``for (i = 0; i < bound;
            // i++)`` when the reaching definition of base is C.  Recognise
            // the shape before the ordinary loop matcher (which quite
            // correctly refuses it because the condition mentions the
            // derived local rather than base).  The proof below is deliberately
            // conservative: base must be a constant reaching definition and
            // the body may not observe or mutate it anywhere else.
            if (TryCreateAffineDerivedFor(
                    result,
                    nested[index],
                    following,
                    out var affine,
                    out var affineInitializerIndex,
                    out var affineBaseInitializerIndex,
                    out var affineKeepInitializer))
            {
                // Remove the native bias assignment independently of the
                // source index declaration.  The latter may need to remain
                // visible after the loop; base is proven dead once the
                // affine lowering is folded.
                foreach (var remove in new[]
                    {
                        affineInitializerIndex,
                        affineBaseInitializerIndex
                    }
                    .Where(indexToRemove => indexToRemove >= 0)
                    .Distinct()
                    .OrderByDescending(indexToRemove => indexToRemove))
                {
                    if (remove == affineInitializerIndex && affineKeepInitializer)
                    {
                        continue;
                    }

                    result.RemoveAt(remove);
                }

                result.Add(RefineFor(affine, result, following));
                continue;
            }

            // 计数在体里用不到的倒数（c = 4; do { 体; c--; } while (c != 0)）先认：一般的收法会写成 for (c = 4; c != 0; c--)，
            // 体里用不到计数时源码的写法是 for (int i = 0; i < 4; i++)（TrackTerrainLine 给四个顶点各加一条法线）。
            if (TryCountdownFor(result, nested[index], following, guard, out var countdown, out var counterIndex))
            {
                result.RemoveAt(counterIndex);
                result.Add(countdown);
                continue;
            }

            if (TryCreateFor(
                    result,
                    nested[index],
                    following,
                    out var loop,
                    out var initializerIndex,
                    out var keepInitializer))
            {
                var preceding = new List<StructuredStatement>(result);
                if (!keepInitializer && initializerIndex >= 0)
                {
                    preceding.RemoveAt(initializerIndex);
                }

                var refined = RefineFor(
                    loop,
                    preceding,
                    following,
                    origins.TryGetValue(nested[index], out var site) && liveness is { } live ? id => live.LiveAfter(site, id) : null);
                // do-while 至少跑一轮，for 先测条件：首轮条件证得出成立（初值代进去就是真，或外面的守卫就是它）才换。
                if (nested[index] is not StructuredStatement.DoWhile
                    || EntryHolds(refined)
                    || FactsProveEntry(guard, result, refined))
                {
                    result.Clear();
                    result.AddRange(preceding);
                    result.Add(UndoTripCount(result, refined));
                    continue;
                }
            }

            if (TryShadowCountdownFor(result, nested[index], guard, out var reversed))
            {
                result.Add(reversed);
                continue;
            }

            if (TryCallBoundFor(nested[index], out var callBound))
            {
                result.AddRange(callBound);
                continue;
            }

            if (TryUnwrapGuardedFor(
                    result,
                    nested[index],
                    following,
                    guard,
                    origins.TryGetValue(nested[index], out var unwrapSite) && liveness is { } unwrapLive ? id => unwrapLive.LiveAfter(unwrapSite, id) : null,
                    out var unwrapped,
                    out var liftedPrefix,
                    out var deadBoundIndex))
            {
                if (deadBoundIndex >= 0)
                {
                    result.RemoveAt(deadBoundIndex);
                }

                result.AddRange(liftedPrefix);
                result.Add(RefineFor(
                    unwrapped,
                    result,
                    following,
                    origins.TryGetValue(nested[index], out var refinedSite) && liveness is { } refinedLive ? id => refinedLive.LiveAfter(refinedSite, id) : null));
                continue;
            }

            result.Add(
                nested[index] is StructuredStatement.For existing
                    ? UndoTripCount(result, RefineFor(existing, result, following))
                    : nested[index]);
        }

        return StructuredStatementFactory.Block(result);
    }

    /// <summary>
    /// 上界是一次调用的计数循环（<c>for (int i = 0; i &lt; tm.childCount; i++)</c>）：首轮测试被旋转进守卫的最后一项、每圈末尾再调一次——
    /// <c>if (… &amp;&amp; tm.childCount &gt;= 1) { i = 0; do { 体; n = tm.childCount; i++; } while (i &lt; n); }</c>（RFCustom 的 ChildrenTransform、
    /// RayfireRigidRoot、MeshUtility 的 subMeshCount）。调用不能多一次少一次：守卫的最后一项去掉、由 for 的首轮测试顶上，体末那次重读折进条件，
    /// 调用的次数与先后都不变。要求：守卫最后一项是同一个式子与 c0 + 1 的有符号比较（i 从常数 c0 起）；体末两句是这次重读与 i++（次序不论）；
    /// n 整个方法里只出现在这两处；体里没有本循环的 continue（它跳过重读、直接测条件）、不写 i；守卫与循环之间只有寄存器赋值，不写那个式子读的局部。
    /// 守卫只剩这一项时整个拆掉：那几句初值要能抬到外面，i 在别处不再出现（守卫不成立时 i 原来没被赋值）。
    /// </summary>
    private bool TryCallBoundFor(StructuredStatement statement, out List<StructuredStatement> replacement)
    {
        replacement = null!;
        if (bodyCounts is null
            || statement is not StructuredStatement.If { Else: null, Then.Statements: { Length: > 0 } then } guard
            || then[^1] is not StructuredStatement.DoWhile loop
            || loop.Condition is not SemanticExpression.Binary
            {
                Operator: "<",
                Left: SemanticExpression.Local counter,
                Right: SemanticExpression.Local bound
            } exit
            || IsUnsigned(exit)
            || bodyCounts.GetValueOrDefault(bound.Id) != 2)
        {
            return false;
        }

        var body = loop.Body.Statements;
        var last = StructuredContinuation.PreviousVisible(body, body.Length);
        var before = last <= 0 ? -1 : StructuredContinuation.PreviousVisible(body, last);
        if (before < 0)
        {
            return false;
        }

        SemanticExpression? reload = null;
        SemanticStatement.Assign? step = null;
        foreach (var at in new[] { before, last })
        {
            if (body[at] is not StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local target } assign })
            {
                return false;
            }

            if (target.Id == bound.Id)
            {
                reload = assign.Value;
            }
            else if (target.Id == counter.Id
                && Peel(assign.Value) is SemanticExpression.Binary { Operator: "+" } increment
                && (Peel(increment.Left) is SemanticExpression.Local { Id: var left } && left == counter.Id && IsInteger(Peel(increment.Right), 1)
                    || Peel(increment.Right) is SemanticExpression.Local { Id: var right } && right == counter.Id && IsInteger(Peel(increment.Left), 1)))
            {
                step = assign;
            }
        }

        var remaining = body.Where((_, at) => at != before && at != last).ToList();
        if (reload is null
            || step is null
            || ContainsContinue(remaining)
            || remaining.Any(item => Writes(item, counter.Id) || UsesLocal(item, bound.Id)))
        {
            return false;
        }

        // 守卫与循环之间：只有寄存器赋值，其中有 i 的常数初值，都不写那个式子读的局部。
        var prefix = then.Take(then.Length - 1).ToList();
        var initIndex = prefix.FindLastIndex(item => item is StructuredStatement.Semantic
        {
            Statement: SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var id }, Value: SemanticExpression.Constant }
        } && id == counter.Id);
        var readByReload = SemanticExpressionWalk.All(reload).OfType<SemanticExpression.Local>().Select(local => local.Id).ToHashSet();
        if (initIndex < 0
            || ((SemanticStatement.Assign)((StructuredStatement.Semantic)prefix[initIndex]).Statement) is not { Value: SemanticExpression.Constant { Value: { } raw } } initializer
            || !TryInteger(raw, out var start)
            || start == long.MaxValue
            || prefix.Any(item => item is not StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local, Value: var value } }
                || !IsArithmetic(value)
                || readByReload.Any(id => Writes(item, id))))
        {
            return false;
        }

        // 守卫的最后一项（短路求值里紧挨着进循环的那一项）就是首轮测试。
        var (rest, test) = guard.Condition is SemanticExpression.Binary { Operator: "&&" } both
            ? (both.Left, both.Right)
            : ((SemanticExpression?)null, guard.Condition);
        if (test is not SemanticExpression.Binary comparison
            || IsUnsigned(comparison)
            || !TryAsBoundAtLeast(test, out var tested, out var atLeast)
            || atLeast != start + 1
            || !StructuralEquality.Equal(Peel(tested), Peel(reload)))
        {
            return false;
        }

        prefix.RemoveAt(initIndex);
        var counted = new StructuredStatement.For(
            initializer,
            exit with { Right = reload },
            step,
            StructuredStatementFactory.Block(remaining),
            loop.Evidence);
        if (rest is not null)
        {
            replacement = [guard with { Condition = rest, Then = StructuredStatementFactory.Block([.. prefix, counted]) }];
            return true;
        }

        // 守卫整个拆掉：i 只在这条 if 里出现，初值都能抬出去。
        if (bodyCounts.GetValueOrDefault(counter.Id) != StructuredExpressionWalk.CountLocals(guard).GetValueOrDefault(counter.Id)
            || !prefix.All(item => IsDroppableInit(item, counted)))
        {
            return false;
        }

        replacement = [.. prefix, counted];
        return true;

        static bool IsUnsigned(SemanticExpression.Binary compare) =>
            compare.Left.Type is TypeConstraint.Integer { Signedness: Signedness.Unsigned }
            || compare.Right.Type is TypeConstraint.Integer { Signedness: Signedness.Unsigned };
    }

    /// <summary>
    /// LLVM 的出口改写（LFTR）把 <c>for (i = c0; i &lt; B; i++)</c> 的出口换成与行程数比：循环前 <c>n = Math.Max(B, c0)</c>，
    /// 出口 <c>i != n</c>（数组遍历的 <c>smax(len, 0)</c>）。i 从 c0 起每次 +1、B 在循环里不变：i 走到 max(B, c0) 停，
    /// 正是 <c>i &lt; B</c> 不再成立的那一刻（B ≤ c0 时一轮不走，两边一样）。n 只在定义和出口两处出现时写回 <c>i &lt; B</c>，
    /// 删掉 n 那句；之后外面的入口守卫才对得上首轮条件（<see cref="TryUnwrapGuardedFor"/>）。
    /// n 已经被代进出口（<c>Math.Max(length, 0) != i</c>，g2 UINavbar.GetItemCenterX）时同理，没有定义要删。
    /// </summary>
    private StructuredStatement.For UndoTripCount(List<StructuredStatement> preceding, StructuredStatement.For loop)
    {
        if (loop.Initializer is not { Target: SemanticExpression.Local iterator, Value: var initial }
            || Peel(initial) is not SemanticExpression.Constant { Value: { } startValue }
            || !TryInteger(startValue, out var start)
            || Peel(loop.Condition) is not SemanticExpression.Binary { Operator: "!=" } exit
            || Peel(loop.Iterator.Value) is not SemanticExpression.Binary { Operator: "+" } step
            || !(Peel(step.Left) is SemanticExpression.Local { Id: var leftId } && leftId == iterator.Id && IsInteger(Peel(step.Right), 1)
                || Peel(step.Right) is SemanticExpression.Local { Id: var rightId } && rightId == iterator.Id && IsInteger(Peel(step.Left), 1))
            || Writes(loop.Body, iterator.Id))
        {
            return loop;
        }

        var (counter, tripCount) = Peel(exit.Left) is SemanticExpression.Local { Id: var id } && id == iterator.Id
            ? (exit.Left, exit.Right)
            : (exit.Right, exit.Left);
        if (Peel(counter) is not SemanticExpression.Local { Id: var counted } || counted != iterator.Id)
        {
            return loop;
        }

        if (TripBound(Peel(tripCount), start, loop) is { } inlined)
        {
            return loop with { Condition = new SemanticExpression.Binary("<", counter, inlined, exit.Type, exit.Evidence) };
        }

        // 上界是常数（`for (i = 0; i != 3; i++)`）：从不大于它的起点每次 +1，走到它就停，与 `i < 3` 一样。
        if (Peel(tripCount) is SemanticExpression.Constant { Value: { } limitValue } && TryInteger(limitValue, out var limit) && start <= limit)
        {
            return loop with { Condition = new SemanticExpression.Binary("<", counter, tripCount, exit.Type, exit.Evidence) };
        }

        if (Peel(tripCount) is not SemanticExpression.Local trip
            || bodyCounts?.GetValueOrDefault(trip.Id) != 2)
        {
            return loop;
        }

        var at = preceding.FindLastIndex(statement => statement is StructuredStatement.Semantic
        {
            Statement: SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var target } }
        } && target == trip.Id);
        if (at < 0
            || preceding[at] is not StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Value: var count } }
            || TripBound(Peel(count), start, loop) is not { } bound
            || SemanticExpressionWalk.All(bound).OfType<SemanticExpression.Local>().Any(local =>
                preceding.Skip(at + 1).Any(statement => Writes(statement, local.Id))))
        {
            return loop;
        }

        preceding.RemoveAt(at);
        return loop with { Condition = new SemanticExpression.Binary("<", counter, bound, exit.Type, exit.Evidence) };
    }

    /// <summary><c>Math.Max(B, c0)</c>（实参次序不论）里循环中不变的 B；不是这个形状为 null。</summary>
    private static SemanticExpression? TripBound(SemanticExpression count, long start, StructuredStatement.For loop)
    {
        if (count is not SemanticExpression.Call
            {
                Receiver: null,
                Method: { DeclaringType: { Namespace: "System", Name: "Math" } },
                DisplayName: "Max",
                Arguments: [var first, var second]
            })
        {
            return null;
        }

        var bound = IsInteger(Peel(second), start) ? first : IsInteger(Peel(first), start) ? second : null;
        return bound is not null && IsInvariantCount(Peel(bound), loop) ? bound : null;
    }

    private StructuredStatement RewriteNested(
        StructuredStatement statement,
        IReadOnlyList<StructuredStatement> siblings,
        int index,
        EntryGuard? enclosing) =>
        statement switch
        {
            StructuredStatement.Block block => RewriteBlock(block),
            StructuredStatement.If conditional => conditional with
            {
                Then = RewriteBlock(conditional.Then, new EntryGuard(conditional.Condition, [.. siblings.Take(index)], enclosing)),
                Else = conditional.Else is null
                    ? null
                    : RewriteBlock(conditional.Else, new EntryGuard(StructuredStatementFactory.Negate(conditional.Condition), [.. siblings.Take(index)], enclosing))
            },
            StructuredStatement.While loop => RewriteWhile(
                loop with { Body = RewriteBlock(loop.Body) },
                StructuredExpressionWalk.CountLocals(loop)),
            StructuredStatement.DoWhile loop => RewriteDoWhile(
                loop with { Body = RewriteBlock(loop.Body) }),
            StructuredStatement.For loop => loop with { Body = RewriteBlock(loop.Body) },
            StructuredStatement.Switch selection => selection with
            {
                Cases = selection.Cases
                    .Select(item => item with { Body = RewriteBlock(item.Body) })
                    .ToImmutableArray(),
                Default = RewriteBlock(selection.Default)
            },
            StructuredStatement.Try guarded => RewriteTry(guarded),
            StructuredStatement.Using scope => RewriteUsing(scope),
            StructuredStatement.ForEach each => each with { Body = RewriteBlock(each.Body) },
            _ => statement
        };

    private StructuredStatement.Using RewriteUsing(StructuredStatement.Using scope)
    {
        tryDepth++;
        try
        {
            return scope with { Body = RewriteBlock(scope.Body) };
        }
        finally
        {
            tryDepth--;
        }
    }

    private StructuredStatement.Try RewriteTry(StructuredStatement.Try guarded)
    {
        tryDepth++;
        StructuredStatement.Block rewrittenBody;
        try
        {
            rewrittenBody = RewriteBlock(guarded.Body);
        }
        finally
        {
            tryDepth--;
        }

        return guarded with
        {
            Body = rewrittenBody,
            Handler = RewriteBlock(guarded.Handler),
            Catches = guarded.Catches.IsDefault
                ? guarded.Catches
                : guarded.Catches.Select(c => c with { Body = RewriteBlock(c.Body) }).ToImmutableArray(),
            Finally = guarded.Finally is { } fin ? RewriteBlock(fin) : null
        };
    }

    private StructuredStatement RewriteWhile(
        StructuredStatement.While loop,
        IReadOnlyDictionary<int, int>? originalCounts = null)
    {
        loop = SinkInduction(
            loop with { Body = RewriteJoinIncrement(loop.Condition, loop.Body) });
        if (loop.Condition is not SemanticExpression.Constant { Value: true })
        {
            return RewriteTrailingBreak(loop);
        }

        var substitutions = new Dictionary<int, SemanticExpression>();
        var prefixLength = 0;
        var statements = loop.Body.Statements;
        // 前缀的值代进条件。前缀只在循环前执行一次时（下面的外提），值里读的局部在循环里被写过（`n = n - 1` 读自己、
        // 读别的步进量）就不是不变量——提出去循环体就空了，条件也不再变化（variant）。
        var written = WrittenLocals(loop.Body);
        var targets = new List<int>();
        var variant = false;
        var carried = false;
        while (prefixLength < statements.Length)
        {
            if (StructuredContinuation.IsInvisible(statements[prefixLength]))
            {
                prefixLength++;
                continue;
            }

            if (statements[prefixLength] is StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local local
                    } assign
                }
                && IsPureBound(assign.Value))
            {
                var reads = SemanticExpressionWalk.All(assign.Value).OfType<SemanticExpression.Local>().Select(read => read.Id).ToHashSet();
                variant |= reads.Overlaps(written)
                    || (ReadsField(assign.Value) && loop.Body.Statements.Skip(prefixLength + 1).Any(MayMutateFields));
                // 读自己（或之后才赋的前缀目标）：读到的是上一圈的值，代进条件表达不了。
                carried |= reads.Contains(local.Id);
                targets.Add(local.Id);
                substitutions[local.Id] = Substitute(assign.Value, substitutions);
                prefixLength++;
                continue;
            }

            break;
        }

        carried |= statements.Take(prefixLength).Select((statement, at) => (statement, at)).Any(item =>
            item.statement is StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Value: var value } }
            && SemanticExpressionWalk.All(value).OfType<SemanticExpression.Local>()
                .Any(read => statements.Skip(item.at + 1).Take(prefixLength - item.at - 1).Any(later => AssignedLocals(later).Contains(read.Id))));

        if (prefixLength >= statements.Length
            || statements[prefixLength] is not StructuredStatement.If
            {
                Then.Statements: [StructuredStatement.Break],
                Else: null
            } guard)
        {
            return RewriteTrailingBreak(loop);
        }

        var remainder = statements.Skip(prefixLength + 1).ToArray();
        // 体末 continue 等于进入下一轮，迭代器 yield 常留下这一句。
        while (remainder.Length > 0 && remainder[^1] is StructuredStatement.Continue)
        {
            remainder = remainder[..^1];
        }

        var prefix = statements
            .Take(prefixLength)
            .Where(statement => !StructuredContinuation.IsInvisible(statement))
            .ToArray();
        // 前缀目标在循环外有没有人读（按改写前的整体与本循环的出现次数之差；数不出就当有）。
        var usedOutside = targets.Any(id =>
            originalCounts is null
            || bodyCounts is null
            || bodyCounts.GetValueOrDefault(id) > originalCounts.GetValueOrDefault(id));
        StructuredStatement.Block body;
        StructuredStatement[] keptPrefix;
        if (substitutions.Keys.Any(id => remainder.Any(statement => UsesLocal(statement, id))))
        {
            // 体里还用前缀算出的值（`arr = data.items; if (i >= arr.Length) break; arr[i] = 0; i++;`，clang 把源码
            // `i < data.items.Length` 与 `data.items[i]` 的两次读 CSE 成了循环头一次）：条件里代入，体首照旧每圈执行前缀——
            // 条件与体首之间没有别的语句，代入的值就是体首马上要算的那个（前缀值都无副作用，多算一次不可观察）。
            // 前缀每圈照旧执行，读上一圈的自己、体里再写它都与原来一样；只是出口那一刻的值体首算不到，循环外不能有人读。
            if (usedOutside)
            {
                return RewriteTrailingBreak(loop);
            }

            body = StructuredStatementFactory.Block([.. prefix, .. remainder]);
            keptPrefix = [];
        }
        else
        {
            // 体里不用：前缀只为条件服务。循环外还有人读时提到循环前（只执行一次，所以值必须与循环无关）；没人读就不必留。
            if (carried || variant && usedOutside)
            {
                return RewriteTrailingBreak(loop);
            }

            body = StructuredStatementFactory.Block(remainder);
            keptPrefix = usedOutside ? prefix : variant ? [] : prefix;
        }

        var lifted = SinkInduction(
            loop with
            {
                Condition = Substitute(
                    StructuredStatementFactory.Negate(guard.Condition),
                    substitutions),
                Body = body
            });
        // 上界局部可能在循环之后还要用来判断「没找到 / 越界」。
        // 只写进条件会删掉唯一一次赋值，后面读到的是未初始化的默认值。
        return keptPrefix.Length == 0
            ? lifted
            : StructuredStatementFactory.Block([.. keptPrefix, lifted]);
    }

    /// <summary>
    /// <c>while (true) { if (c) break; S }</c> 已在 <see cref="RewriteWhile"/> 收成
    /// <c>while (!c) { S }</c>。<c>while (true) { S; if (c) break; }</c> 才是
    /// <c>do { S } while (!c)</c>。余下部分里的 break/continue 仍针对同一层循环。
    /// </summary>
    private static StructuredStatement RewriteDoWhile(StructuredStatement.DoWhile loop) =>
        SinkInduction(loop with { Body = RewriteJoinIncrement(loop.Condition, loop.Body) });

    /// <summary>
    /// il2cpp 把 <c>for</c> 里的 <c>i = f(i); continue;</c> 编成汇合临时量：
    /// 各臂 <c>t = i</c> 或 <c>t = f(i)</c>，latch 再 <c>i = t + 1</c>。
    /// 这就是源码的「先改 i，再走步进」。收成对 i 的赋值之后，后面的
    /// <c>i++</c> 才能进 for 头部。t 若还有别的读，或有路径没赋值，不动。
    /// </summary>
    private static StructuredStatement.Block RewriteJoinIncrement(
        SemanticExpression condition,
        StructuredStatement.Block body)
    {
        if (!TryJoinIncrement(
                condition,
                body.Statements,
                out var iterator,
                out var tempId,
                out var stepIndex))
        {
            return body;
        }

        var rewritten = new List<StructuredStatement>(body.Statements.Length);
        for (var index = 0; index < body.Statements.Length; index++)
        {
            if (index == stepIndex)
            {
                var semantic = (StructuredStatement.Semantic)body.Statements[index];
                var assign = (SemanticStatement.Assign)semantic.Statement;
                rewritten.Add(
                    semantic with
                    {
                        Statement = assign with
                        {
                            Value = new SemanticExpression.Binary(
                                "+",
                                iterator,
                                new SemanticExpression.Constant(
                                    1L,
                                    iterator.Type,
                                    assign.Evidence),
                                assign.Value.Type,
                                assign.Evidence)
                        }
                    });
                continue;
            }

            if (RewriteJoinStatement(body.Statements[index], iterator, tempId)
                is { } next)
            {
                rewritten.Add(next);
            }
        }

        return StructuredStatementFactory.Block(rewritten);
    }

    private static bool TryJoinIncrement(
        SemanticExpression condition,
        ImmutableArray<StructuredStatement> statements,
        out SemanticExpression.Local iterator,
        out int tempId,
        out int stepIndex)
    {
        iterator = null!;
        tempId = -1;
        stepIndex = -1;
        var end = statements.Length;
        while (end > 0 && IsTrailingBoundReload(statements, end - 1, condition, end))
        {
            end--;
        }

        if (end < 1
            || statements[end - 1] is not StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local local
                } assign
            }
            || !TryUnitAdd(assign.Value, out var temp)
            || temp.Id == local.Id
            || !UsesLocal(condition, local.Id)
            || UsesLocal(condition, temp.Id))
        {
            return false;
        }

        var prefix = statements.Take(end - 1).ToArray();
        if (prefix.Any(item => Writes(item, local.Id))
            || !TempOnlyUsedAsJoin(prefix, temp.Id, local.Id)
            || NestedLoopWrites(prefix, temp.Id)
            || NestedLoopWrites(prefix, local.Id)
            || SequenceAssign(prefix, temp.Id) != JoinReach.Assigned)
        {
            return false;
        }

        iterator = local;
        tempId = temp.Id;
        stepIndex = end - 1;
        return true;
    }

    private static bool TempOnlyUsedAsJoin(
        IEnumerable<StructuredStatement> statements,
        int tempId,
        int iteratorId) =>
        statements.All(item => TempOnlyUsedAsJoin(item, tempId, iteratorId));

    private static bool TempOnlyUsedAsJoin(
        StructuredStatement statement,
        int tempId,
        int iteratorId)
    {
        switch (statement)
        {
            case StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local target
                } assign
            } when target.Id == tempId:
                return !UsesLocal(assign.Value, tempId) || IsPlaceholder(assign.Value);
            case StructuredStatement.Block block:
                return TempOnlyUsedAsJoin(block.Statements, tempId, iteratorId);
            case StructuredStatement.If conditional:
                return !UsesLocal(conditional.Condition, tempId)
                    && TempOnlyUsedAsJoin(conditional.Then.Statements, tempId, iteratorId)
                    && (conditional.Else is null
                        || TempOnlyUsedAsJoin(
                            conditional.Else.Statements,
                            tempId,
                            iteratorId));
            case StructuredStatement.Switch selection:
                return !UsesLocal(selection.Selector, tempId)
                    && selection.Cases.All(item =>
                        TempOnlyUsedAsJoin(item.Body.Statements, tempId, iteratorId))
                    && TempOnlyUsedAsJoin(selection.Default.Statements, tempId, iteratorId);
            default:
                return !UsesLocal(statement, tempId);
        }
    }

    private static bool NestedLoopWrites(
        IEnumerable<StructuredStatement> statements,
        int localId) =>
        statements.Any(statement => NestedLoopWrites(statement, localId));

    private static bool NestedLoopWrites(StructuredStatement statement, int localId) =>
        statement switch
        {
            StructuredStatement.Block block => NestedLoopWrites(block.Statements, localId),
            StructuredStatement.If conditional =>
                NestedLoopWrites(conditional.Then.Statements, localId)
                || conditional.Else is { } otherwise
                    && NestedLoopWrites(otherwise.Statements, localId),
            StructuredStatement.Switch selection =>
                selection.Cases.Any(item => NestedLoopWrites(item.Body.Statements, localId))
                || NestedLoopWrites(selection.Default.Statements, localId),
            StructuredStatement.While loop =>
                Writes(loop, localId) || UsesLocal(loop.Condition, localId),
            StructuredStatement.DoWhile loop =>
                Writes(loop, localId) || UsesLocal(loop.Condition, localId),
            StructuredStatement.For loop =>
                Writes(loop, localId)
                || UsesLocal(loop.Condition, localId)
                || UsesLocal(loop.Iterator.Value, localId)
                || (!loop.ExtraIterators.IsDefaultOrEmpty && loop.ExtraIterators.Any(extra => UsesLocal(extra.Value, localId))),
            StructuredStatement.ForEach loop =>
                Writes(loop, localId) || UsesLocal(loop.Collection, localId),
            StructuredStatement.Using scope =>
                Writes(scope, localId) || UsesLocal(scope.Initializer, localId),
            StructuredStatement.Try guarded =>
                guarded.AllBlocks().Any(block => NestedLoopWrites(block.Statements, localId)),
            _ => false
        };

    private enum JoinReach
    {
        Unassigned,
        Assigned,
        Exits
    }

    private static JoinReach SequenceAssign(
        IEnumerable<StructuredStatement> statements,
        int tempId)
    {
        var state = JoinReach.Unassigned;
        foreach (var statement in statements)
        {
            state = ApplyAssign(state, statement, tempId);
            if (state == JoinReach.Exits)
            {
                break;
            }
        }

        return state;
    }

    private static JoinReach ApplyAssign(
        JoinReach state,
        StructuredStatement statement,
        int tempId)
    {
        if (state == JoinReach.Exits)
        {
            return JoinReach.Exits;
        }

        switch (statement)
        {
            case StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local target
                } assign
            } when target.Id == tempId:
                return IsPlaceholder(assign.Value) ? state : JoinReach.Assigned;
            case StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Return or SemanticStatement.Throw
            }:
                return JoinReach.Exits;
            case StructuredStatement.Break or StructuredStatement.Continue:
                return JoinReach.Exits;
            case StructuredStatement.Block block:
                return block.Statements.Aggregate(
                    state,
                    (current, child) => ApplyAssign(current, child, tempId));
            case StructuredStatement.If conditional:
                var then = SequenceAssign(conditional.Then.Statements, tempId);
                then = JoinThen(state, then);
                var otherwise = conditional.Else is { } els
                    ? JoinThen(state, SequenceAssign(els.Statements, tempId))
                    : state;
                return JoinReachJoin(then, otherwise);
            case StructuredStatement.Switch selection:
                var arms = selection.Cases
                    .Select(item => JoinThen(state, SequenceAssign(item.Body.Statements, tempId)))
                    .Append(JoinThen(state, SequenceAssign(selection.Default.Statements, tempId)));
                return arms.Aggregate(JoinReachJoin);
            default:
                return state;
        }
    }

    private static JoinReach JoinThen(JoinReach before, JoinReach next) =>
        next == JoinReach.Exits ? JoinReach.Exits
        : next == JoinReach.Assigned ? JoinReach.Assigned
        : before;

    private static JoinReach JoinReachJoin(JoinReach left, JoinReach right) =>
        left == JoinReach.Exits ? right
        : right == JoinReach.Exits ? left
        : left == JoinReach.Assigned && right == JoinReach.Assigned
            ? JoinReach.Assigned
            : JoinReach.Unassigned;

    private static StructuredStatement? RewriteJoinStatement(
        StructuredStatement statement,
        SemanticExpression.Local iterator,
        int tempId)
    {
        switch (statement)
        {
            case StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local target
                } assign
            } semantic when target.Id == tempId:
                if (IsPlaceholder(assign.Value)
                    || IsLocal(Peel(assign.Value), iterator.Id))
                {
                    return null;
                }

                return semantic with
                {
                    Statement = assign with { Target = iterator }
                };
            case StructuredStatement.Block block:
                return RewriteJoinBlock(block, iterator, tempId);
            case StructuredStatement.If conditional:
                var then = RewriteJoinBlock(conditional.Then, iterator, tempId);
                var otherwise = conditional.Else is { } els
                    ? RewriteJoinBlock(els, iterator, tempId)
                    : null;
                return conditional with
                {
                    Then = then,
                    Else = otherwise is { Statements.Length: 0 } ? null : otherwise
                };
            case StructuredStatement.Switch selection:
                return selection with
                {
                    Cases = selection.Cases
                        .Select(item => item with
                        {
                            Body = RewriteJoinBlock(item.Body, iterator, tempId)
                        })
                        .ToImmutableArray(),
                    Default = RewriteJoinBlock(selection.Default, iterator, tempId)
                };
            default:
                return statement;
        }
    }

    private static StructuredStatement.Block RewriteJoinBlock(
        StructuredStatement.Block block,
        SemanticExpression.Local iterator,
        int tempId) =>
        StructuredStatementFactory.Block(
            block.Statements
                .Select(item => RewriteJoinStatement(item, iterator, tempId))
                .OfType<StructuredStatement>());

    private static bool IsLocal(SemanticExpression expression, int id) =>
        expression is SemanticExpression.Local local && local.Id == id;

    private static bool IsPlaceholder(SemanticExpression expression) =>
        expression is SemanticExpression.RuntimeIntrinsic
        {
            Name: "Default" or "Uninitialized"
        };

    private static bool TryUnitAdd(
        SemanticExpression value,
        out SemanticExpression.Local added)
    {
        added = null!;
        if (Peel(value) is not SemanticExpression.Binary { Operator: "+" } binary)
        {
            return false;
        }

        var left = Peel(binary.Left);
        var right = Peel(binary.Right);
        if (left is SemanticExpression.Local local && IsOne(right))
        {
            added = local;
            return true;
        }

        if (right is SemanticExpression.Local other && IsOne(left))
        {
            added = other;
            return true;
        }

        return false;
    }

    private static bool IsOne(SemanticExpression expression) =>
        IsConstantInteger(expression, out var value) && value == 1;

    private static bool IsConstantInteger(SemanticExpression expression, out long value)
    {
        value = 0;
        var peeled = Peel(expression);
        if (peeled is SemanticExpression.Constant { Value: { } raw })
        {
            return TryInteger(raw, out value);
        }

        // 常数之间的加减乘（代入初值之后的 `4 - 4`，偏置计数的首轮条件）：64 位上算，溢出或出了表达式的位宽就不算常数。
        if (peeled is SemanticExpression.Binary { Operator: "+" or "-" or "*", Type: TypeConstraint.Integer { Width: > 1 and <= 64 and var width } } arithmetic
            && IsConstantInteger(arithmetic.Left, out var left)
            && IsConstantInteger(arithmetic.Right, out var right))
        {
            try
            {
                var result = arithmetic.Operator switch
                {
                    "+" => checked(left + right),
                    "-" => checked(left - right),
                    _ => checked(left * right)
                };
                if (width == 64 || result >= -(1L << (width - 1)) && result < 1L << (width - 1))
                {
                    value = result;
                    return true;
                }
            }
            catch (OverflowException)
            {
            }
        }

        return false;
    }

    private static SemanticExpression Peel(SemanticExpression expression)
    {
        // 仅剥离无损转换，绝不剥离对变量的截断（如 (byte)n / (int)longBound）或可能改变值的显式用户转换，
        // 否则倒数循环 `byte c = (byte)n; do { Work(); c--; } while (c != 0);` 在 n=257 时会被改错为 257 次迭代！
        if (expression is SemanticExpression.Unary
            {
                Operator: "zero_extend" or "sign_extend" or "int_convert" or "uint_convert"
            } unary
            && !(unary.Type is TypeConstraint.Integer { Width: > 0 and var dst }
                && unary.Operand.Type is TypeConstraint.Integer { Width: > 0 and var src }
                && dst < src))
        {
            return Peel(unary.Operand);
        }

        // 对已经落入目标位宽范围内的常量截断（如首轮代入 `(int)0L`），截断前后值完全相同，可安全剥离。
        if (expression is SemanticExpression.Unary
            {
                Operator: "truncate" or "cast",
                Operand: SemanticExpression.Constant constant,
                Type: TypeConstraint.Integer { Width: > 0 and <= 64 and var targetWidth, Signedness: var targetSign }
            }
            && Semantics.SemanticConstants.TryInt64(constant, out var value)
            && ConstantFits(value, targetWidth, targetSign))
        {
            return constant;
        }

        return expression;
    }

    private static bool ConstantFits(long value, int width, Signedness signedness)
    {
        if (width >= 64)
        {
            return signedness != Signedness.Unsigned || value >= 0;
        }

        return signedness == Signedness.Unsigned
            ? value >= 0 && value < 1L << width
            : value >= -(1L << (width - 1)) && value < 1L << (width - 1);
    }

    private static StructuredStatement RewriteTrailingBreak(StructuredStatement.While loop)
    {
        if (loop.Condition is not SemanticExpression.Constant { Value: true }
            || loop.Body.Statements.Length < 1
            || loop.Body.Statements[^1] is not StructuredStatement.If
            {
                Then.Statements: [StructuredStatement.Break],
                Else: null
            } guard
            || ContainsContinue(loop.Body.Statements.Take(loop.Body.Statements.Length - 1)))
        {
            return loop;
        }

        // 体中间别的 break 照样离开循环（do-while 里也一样；switch 里的 break 两种写法里都属于 switch），不妨碍改写：
        // AdsRewardsManager 的 `while (true) { v = …; if (v != 0) break; i++; if (i >= n) break; }`。continue 不行——
        // while (true) 里它回到头部、跳过体末的测试，do-while 里它先测条件。步进沉到体末时不越过 break（TrySinkInduction）。
        // 出口条件这时才读到步进变量：体中间的 i++ 沉到体末（while (true) 阶段条件是常量，找不到它）。
        // 收成 for 时首轮条件另有证明（FactsProveEntry），不会把只跑一轮的 do-while 改成先测。
        return SinkInduction(new StructuredStatement.DoWhile(
            StructuredStatementFactory.Block(
                loop.Body.Statements.Take(loop.Body.Statements.Length - 1)),
            StructuredStatementFactory.Negate(guard.Condition),
            loop.Evidence.Union(guard.Evidence)));
    }

    private bool TryCreateFor(
        IReadOnlyList<StructuredStatement> precedingStatements,
        StructuredStatement loopStatement,
        IEnumerable<StructuredStatement> followingStatements,
        out StructuredStatement.For result,
        out int initializerIndex,
        out bool keepInitializer)
    {
        result = null!;
        initializerIndex = -1;
        keepInitializer = false;
        if (loopStatement is StructuredStatement.While loop
            && TryLoopStep(
                loop.Body.Statements,
                loop.Condition,
                out var whileIterator,
                out var whileStep,
                out var whileBody)
            && TryStripContinueSteps(whileBody, whileStep, whileIterator.Id, out var whileStripped)
            && UsesLocal(loop.Condition, whileIterator.Id)
            && IsInduction(whileStep, whileIterator.Id))
        {
            return TryFinishFor(
                precedingStatements,
                followingStatements,
                whileIterator.Id,
                loop.Condition,
                whileStep,
                whileStripped,
                loop.Evidence,
                out result,
                out initializerIndex,
                out keepInitializer);
        }

        if (loopStatement is StructuredStatement.DoWhile doWhile
            && TryLoopStep(
                doWhile.Body.Statements,
                doWhile.Condition,
                out var doIterator,
                out var doStep,
                out var doBody)
            && TryStripContinueSteps(doBody, doStep, doIterator.Id, out var doStripped)
            && UsesLocal(doWhile.Condition, doIterator.Id)
            && IsInduction(doStep, doIterator.Id))
        {
            return TryFinishFor(
                precedingStatements,
                followingStatements,
                doIterator.Id,
                doWhile.Condition,
                doStep,
                doStripped,
                doWhile.Evidence,
                out result,
                out initializerIndex,
                out keepInitializer);
        }

        return false;
    }

    /// <summary>
    /// clang 把体里用不到的计数换成对行程数倒数（循环强度削弱）：源码 <c>for (int i = 0; i &lt; n; i++) { 体 }</c> 编成
    /// <c>c = n; do { 体; c--; } while (c != 0);</c>（守卫 <c>n &gt;= 1</c> 在外面）。c 只在步进和条件里出现、循环后没人读，
    /// n 是体里不写的局部 / 形参 / 常量（倒数只在进门时读一次 n，for 每圈读——n 不变才等价），体里没有跳过末尾步进的 continue，
    /// 首轮条件 <c>0 &lt; n</c> 由外面的守卫证得：收回源码的 for，计数换成一个新局部
    /// （Extensions.DoHorizontalShakeSequence 的 <c>for (int i = 0; i &lt; shakesAmount; i++)</c>）。
    /// </summary>
    private bool TryCountdownFor(
        List<StructuredStatement> preceding,
        StructuredStatement statement,
        IEnumerable<StructuredStatement> following,
        EntryGuard? guard,
        out StructuredStatement.For result,
        out int counterIndex)
    {
        result = null!;
        counterIndex = -1;
        if (statement is not StructuredStatement.DoWhile loop
            || Peel(loop.Condition) is not SemanticExpression.Binary { Operator: "!=" } test
            || (Peel(test.Left), Peel(test.Right)) switch
            {
                (SemanticExpression.Local local, SemanticExpression.Constant zero) when IsInteger(zero, 0) => local,
                (SemanticExpression.Constant zero, SemanticExpression.Local local) when IsInteger(zero, 0) => local,
                _ => null
            } is not { } counter)
        {
            return false;
        }

        var statements = loop.Body.Statements.ToList();
        var last = StructuredContinuation.PreviousVisible(statements, statements.Count);
        if (last < 0 || StepDelta(statements[last], counter.Id) != -1)
        {
            return false;
        }

        statements.RemoveAt(last);
        var body = StructuredStatementFactory.Block(statements);
        if (StructuredExpressionWalk.CountLocals(body).ContainsKey(counter.Id)
            || following.Any(item => StructuredExpressionWalk.CountLocals(item).ContainsKey(counter.Id))
            || ContinuesThisLoop(body))
        {
            return false;
        }

        for (var index = preceding.Count - 1; index >= 0; index--)
        {
            if (preceding[index] is StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value }
                }
                && target.Id == counter.Id)
            {
                counterIndex = index;
                break;
            }

            if (StructuredExpressionWalk.CountLocals(preceding[index]).ContainsKey(counter.Id))
            {
                return false;
            }
        }

        if (counterIndex < 0
            || preceding[counterIndex] is not StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Value: var initial } }
            || Peel(initial) is not { } bound
            || bound is not (SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Constant)
            || bound.Type is not TypeConstraint.Integer integer)
        {
            return false;
        }

        // c 在整个方法里只出现在初始化与这条循环里（循环外更深或更外层再读它，读的是倒数完的 0）。
        var mentions = StructuredExpressionWalk.CountLocals(preceding[counterIndex]).GetValueOrDefault(counter.Id)
            + StructuredExpressionWalk.CountLocals(loop).GetValueOrDefault(counter.Id);
        if (bodyCounts is not null && bodyCounts.GetValueOrDefault(counter.Id) != mentions)
        {
            return false;
        }

        // 行程数在循环里（以及计数初始化之后、循环之前）不能被改。
        var between = StructuredStatementFactory.Block(preceding.Skip(counterIndex + 1));
        if (bound is SemanticExpression.Local boundLocal
                && (WrittenLocals(body).Contains(boundLocal.Id) || WrittenLocals(between).Contains(boundLocal.Id))
            || bound is SemanticExpression.Parameter boundParameter
                && (WritesParameter(body, boundParameter.Index) || WritesParameter(between, boundParameter.Index)))
        {
            return false;
        }

        var evidence = loop.Evidence;
        var iterator = new SemanticExpression.Local(nextLocal, "i", integer, evidence);
        var candidate = new StructuredStatement.For(
            new SemanticStatement.Assign(iterator, new SemanticExpression.Constant(0L, integer, evidence), evidence),
            new SemanticExpression.Binary("<", iterator, bound, new TypeConstraint.Integer(1, Signedness.Unsigned, evidence), evidence),
            new SemanticStatement.Assign(
                iterator,
                new SemanticExpression.Binary("+", iterator, new SemanticExpression.Constant(1L, integer, evidence), integer, evidence),
                evidence),
            body,
            evidence);
        var skipped = counterIndex;
        var before = preceding.Where((_, at) => at != skipped).ToList();
        if (!EntryHolds(candidate) && !FactsProveEntry(guard, before, candidate))
        {
            return false;
        }

        nextLocal++;
        result = candidate;
        return true;

        static bool ContinuesThisLoop(StructuredStatement statement) =>
            statement switch
            {
                StructuredStatement.Continue => true,
                StructuredStatement.Block block => block.Statements.Any(ContinuesThisLoop),
                StructuredStatement.If conditional => ContinuesThisLoop(conditional.Then)
                    || conditional.Else is { } otherwise && ContinuesThisLoop(otherwise),
                StructuredStatement.Switch selection => selection.Cases.Any(item => ContinuesThisLoop(item.Body)) || ContinuesThisLoop(selection.Default),
                StructuredStatement.Try guarded => ContinuesThisLoop(guarded.Body)
                    || (!guarded.IsFault && guarded.AllCatches().Any(clause => ContinuesThisLoop(clause.Body))),
                StructuredStatement.Using scope => ContinuesThisLoop(scope.Body),
                // 嵌套循环里的 continue 属于那层循环；goto / 标签可能跳回循环头，一律不收。
                StructuredStatement.Goto or StructuredStatement.Label => true,
                _ => false
            };
    }

    /// <summary>
    /// 倒序遍历 <c>for (int i = n - 1; i &gt;= 0; i--) 体(i)</c> 被 LLVM 编成影子计数（ShopScreen / DecalShadowManager / PopShaderEffectManager
    /// 的 <c>for (int i = list.Count - 1; i &gt;= 0; i--)</c>）：<c>if (c &gt;= 1) { do { i = c - 1; 体(i); c = i; } while (i &gt; 0); }</c>——
    /// c 是 i + 1 的影子，只在体首算出 i、体尾回写（<c>c = i</c>，或等价的 <c>c--</c>：体里不碰 c，DynamicShadowMap）。
    /// 体按 i = c₀−1, c₀−2, … 一直跑到条件 <c>i &gt;= m</c> 头一次不成立的那个 i（= m−1）为止，
    /// 正是 <c>for (i = c - 1; i &gt;= m - 1; i--)</c>：先减再测 <c>i - 1 &gt;= m - 1</c> 与原来的 <c>i &gt;= m</c> 同真同假（i ≥ m−1 时减一不回绕）。
    /// 要求：体里不读 c、不写 c 和 i、没有本层 continue（它跳过回写）；c、i 在整个方法里除了循环前的定义、守卫和这条循环之外不再出现
    /// （for 走完时 i 停在 m−2，原来停在 m−1）；do-while 至少跑一轮，首轮 <c>c - 1 &gt;= m - 1</c> 要由外面的守卫或循环前的退出给出。
    /// </summary>
    private bool TryShadowCountdownFor(
        IReadOnlyList<StructuredStatement> preceding,
        StructuredStatement statement,
        EntryGuard? guard,
        out StructuredStatement.For result)
    {
        result = null!;
        if (statement is not StructuredStatement.DoWhile loop || bodyCounts is null)
        {
            return false;
        }

        var statements = loop.Body.Statements.ToList();
        var first = statements.FindIndex(item => !StructuredContinuation.IsInvisible(item));
        var last = StructuredContinuation.PreviousVisible(statements, statements.Count);
        if (first < 0
            || last <= first
            || statements[first] is not StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Assign { Target: SemanticExpression.Local index, Value: var derived } definition
            }
            || Peel(derived) is not SemanticExpression.Binary { Operator: "-" } minus
            || Peel(minus.Left) is not SemanticExpression.Local shadow
            || !IsInteger(Peel(minus.Right), 1)
            || shadow.Id == index.Id
            || statements[last] is not StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Assign { Target: SemanticExpression.Local copied, Value: var copiedValue }
            }
            || copied.Id != shadow.Id
            || !(Peel(copiedValue) is SemanticExpression.Local { Id: var source } && source == index.Id
                || Peel(copiedValue) is SemanticExpression.Binary { Operator: "-", Left: var decremented, Right: var unit }
                    && Peel(decremented) is SemanticExpression.Local { Id: var again } && again == shadow.Id
                    && IsInteger(Peel(unit), 1))
            || !TryAsBoundAtLeast(loop.Condition, out var tested, out var lowest)
            || Peel(tested) is not SemanticExpression.Local { Id: var testedId }
            || testedId != index.Id
            || index.Type is TypeConstraint.Integer { Signedness: Signedness.Unsigned }
            || shadow.Type is TypeConstraint.Integer { Signedness: Signedness.Unsigned }
            || tested.Type is TypeConstraint.Integer { Signedness: Signedness.Unsigned }
            || lowest is <= int.MinValue + 1 or > int.MaxValue)
        {
            return false;
        }

        var body = StructuredStatementFactory.Block(statements.Where((_, at) => at != first && at != last));
        if (UsesLocal(body, shadow.Id) || Writes(body, index.Id) || ContainsContinue(body.Statements))
        {
            return false;
        }

        // c、i 在整个方法里的出现只在循环前的同块语句、守卫（条件与它之前的语句）和这条循环里。
        int Mentions(IEnumerable<StructuredStatement> items, int id) =>
            items.Sum(item => StructuredExpressionWalk.CountLocals(item).GetValueOrDefault(id));
        int InGuard(int id) => guard is null
            ? 0
            : Mentions(guard.Preceding, id) + SemanticExpressionWalk.All(guard.Condition).Count(node => node is SemanticExpression.Local local && local.Id == id);
        foreach (var id in new[] { shadow.Id, index.Id })
        {
            if (bodyCounts.GetValueOrDefault(id) != Mentions(preceding, id) + InGuard(id) + Mentions([loop], id))
            {
                return false;
            }
        }

        // 首轮 c - 1 >= m - 1，即 c >= m：外面守卫的某一项，或循环前同块的退出 if (c < m) { 离开 }。
        var entry = new SemanticExpression.Binary(">=", shadow, new SemanticExpression.Constant(lowest, shadow.Type, shadow.Evidence), loop.Condition.Type, loop.Evidence);
        if (!EntryImplied(entry, guard, preceding))
        {
            return false;
        }

        var evidence = loop.Evidence;
        result = new StructuredStatement.For(
            definition,
            new SemanticExpression.Binary(">=", index, new SemanticExpression.Constant(lowest - 1, index.Type, evidence), loop.Condition.Type, evidence),
            new SemanticStatement.Assign(
                index,
                new SemanticExpression.Binary("-", index, new SemanticExpression.Constant(1L, index.Type, evidence), index.Type, evidence),
                evidence),
            body,
            evidence);
        return true;

        static bool EntryImplied(SemanticExpression needed, EntryGuard? guard, IReadOnlyList<StructuredStatement> before)
        {
            if (!TryAsBoundAtLeast(needed, out var neededBound, out var neededAtLeast))
            {
                return false;
            }

            var facts = new List<SemanticExpression>();
            if (guard is not null && !before.Any(statement => Writes(statement, ((SemanticExpression.Local)neededBound).Id)))
            {
                facts.AddRange(Split(guard.Condition));
            }

            for (var index = 0; index < before.Count; index++)
            {
                if (before[index] is StructuredStatement.If { Else: null } exit
                    && StructuredContinuation.EndsWithTransfer(exit.Then)
                    && !before.Skip(index + 1).Any(statement => Writes(statement, ((SemanticExpression.Local)neededBound).Id)))
                {
                    facts.AddRange(Split(StructuredStatementFactory.Negate(exit.Condition)));
                }
            }

            return facts.Any(fact => TryAsBoundAtLeast(fact, out var known, out var knownAtLeast)
                && knownAtLeast >= neededAtLeast
                && SameBound(known, neededBound));
        }

        static IEnumerable<SemanticExpression> Split(SemanticExpression condition) =>
            condition is SemanticExpression.Binary { Operator: "&&" } both ? Split(both.Left).Concat(Split(both.Right)) : [condition];
    }

    /// <summary>
    /// Recognise the wide-register form emitted for a counted array loop.
    ///
    /// <para>The native lowering commonly starts an i32 loop with a biased
    /// i64 value (for example <c>num = 4</c> followed by
    /// <c>index = num - 4</c>).  The old structurer left that as a
    /// <c>while (true)</c> with a break and a second bounds check.  This pass
    /// removes only the proven ABI scaffolding; it does not infer a loop from
    /// arbitrary arithmetic.</para>
    /// </summary>
    private static bool TryCreateAffineDerivedFor(
        IReadOnlyList<StructuredStatement> precedingStatements,
        StructuredStatement loopStatement,
        IEnumerable<StructuredStatement> followingStatements,
        out StructuredStatement.For result,
        out int initializerIndex,
        out int baseInitializerIndex,
        out bool keepInitializer)
    {
        result = null!;
        initializerIndex = -1;
        baseInitializerIndex = -1;
        keepInitializer = false;

        if (loopStatement is not StructuredStatement.While
            {
                Condition: SemanticExpression.Constant { Value: true },
                Body.Statements: { Length: >= 4 } statements
            })
        {
            return false;
        }

        if (statements[0] is not StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local index,
                    Value: var affine
                } indexAssign
            }
            || !TryAffineBaseMinusConstant(affine, out var baseLocal, out var bias)
            || baseLocal.Id == index.Id)
        {
            return false;
        }

        if (statements[1] is not StructuredStatement.If
            {
                Condition: var guard,
                Then.Statements: [StructuredStatement.Break],
                Else: null
            }
            || !IsAffineBoundGuard(guard, index.Id)
            || UsesLocal(guard, baseLocal.Id))
        {
            return false;
        }

        // The reaching value of the native bias must be the same constant
        // that was subtracted above.  If it is absent, or a path can rewrite
        // it, the first index is not provably zero and this is not a counted
        // loop.
        if (!TryFindConstantInitializer(
                precedingStatements,
                baseLocal.Id,
                bias,
                out baseInitializerIndex))
        {
            return false;
        }

        var tail = statements.Skip(2).ToArray();
        var stepIndex = -1;
        for (var indexInTail = 0; indexInTail < tail.Length; indexInTail++)
        {
            if (tail[indexInTail] is StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local target
                    } assign
                }
                && target.Id == baseLocal.Id
                && IsUnitIncrement(assign, baseLocal.Id))
            {
                if (stepIndex >= 0)
                {
                    return false;
                }

                stepIndex = indexInTail;
            }
        }

        if (stepIndex < 0)
        {
            return false;
        }

        // Base is an implementation detail.  Any other read/write would make
        // dropping base++ observable, especially when a body call aliases it.
        // Also reject body writes to index: original loop recomputed index = base - bias
        // each iteration, whereas a for loop increments index directly.
        for (var indexInTail = 0; indexInTail < tail.Length; indexInTail++)
        {
            if (indexInTail == stepIndex)
            {
                continue;
            }

            if (UsesLocal(tail[indexInTail], baseLocal.Id)
                || Writes(tail[indexInTail], baseLocal.Id)
                || Writes(tail[indexInTail], index.Id)
                || ContainsBreak([tail[indexInTail]])
                || ContainsContinue([tail[indexInTail]]))
            {
                return false;
            }
        }

        // Do not change the value visible after the loop.  A source loop may
        // legitimately use its native induction temporary later; in that case
        // retaining the original while-loop is safer than synthesising a
        // second assignment after the for.
        if (followingStatements.Any(statement => UsesLocal(statement, baseLocal.Id)))
        {
            return false;
        }

        var indexInitializer = new SemanticStatement.Assign(
            index,
            new SemanticExpression.Constant(0L, index.Type, index.Evidence),
            indexAssign.Evidence);
        var iterator = new SemanticStatement.Assign(
            index,
            new SemanticExpression.Binary(
                "+",
                index,
                new SemanticExpression.Constant(1L, index.Type, index.Evidence),
                index.Type,
                index.Evidence),
            indexAssign.Evidence);

        var body = tail
            .Where((_, indexInTail) => indexInTail != stepIndex)
            .ToArray();
        result = new StructuredStatement.For(
            indexInitializer,
            StructuredStatementFactory.Negate(guard),
            iterator,
            StructuredStatementFactory.Block(body),
            loopStatement.Evidence
                .Union(indexAssign.Evidence)
                .Union(statements[1].Evidence));

        // A pre-existing index initialiser can be moved into the for header;
        // only remove it when it is itself the proven zero constant.  Most
        // il2cpp output has no such statement, hence -1 is a valid result.
        if (TryFindInitializer(precedingStatements, index.Id, out var priorIndex))
        {
            if (!IsConstantInteger(
                    ((SemanticStatement.Assign)((StructuredStatement.Semantic)
                        precedingStatements[priorIndex]).Statement).Value,
                    out var priorValue)
                || priorValue != 0)
            {
                baseInitializerIndex = -1;
                return false;
            }

            initializerIndex = priorIndex;
        }

        keepInitializer = followingStatements.Any(statement => UsesLocal(statement, index.Id));
        return true;
    }

    private static bool TryAffineBaseMinusConstant(
        SemanticExpression expression,
        out SemanticExpression.Local baseLocal,
        out long bias)
    {
        baseLocal = null!;
        bias = 0;
        var peeled = Peel(expression);
        if (peeled is not SemanticExpression.Binary { Operator: "-" } subtraction
            || Peel(subtraction.Left) is not SemanticExpression.Local local
            || !IsConstantInteger(subtraction.Right, out bias))
        {
            return false;
        }

        baseLocal = local;
        return true;
    }

    private static bool IsAffineBoundGuard(
        SemanticExpression expression,
        int indexId)
    {
        if (Peel(expression) is not SemanticExpression.Binary
            {
                Operator: ">=" or ">" or "<=" or "<"
            } compare)
        {
            return false;
        }

        var left = Peel(compare.Left);
        var right = Peel(compare.Right);
        return IsLocal(left, indexId)
            ? !UsesLocal(right, indexId)
            : IsLocal(right, indexId) && !UsesLocal(left, indexId);
    }

    private static bool TryFindConstantInitializer(
        IReadOnlyList<StructuredStatement> preceding,
        int localId,
        long expected,
        out int index)
    {
        for (index = preceding.Count - 1; index >= 0; index--)
        {
            if (preceding[index] is StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local target
                    } assign
                }
                && target.Id == localId)
            {
                return IsConstantInteger(assign.Value, out var actual)
                    && actual == expected;
            }

            if (UsesLocal(preceding[index], localId)
                || Writes(preceding[index], localId))
            {
                break;
            }
        }

        index = -1;
        return false;
    }

    /// <summary>
    /// 体末步进：<c>i++</c>、<c>i++; continue;</c>，或夹在中间的
    /// <c>n = list.Count</c> / <c>n = s.Length</c>。il2cpp（2020–6000）把上界
    /// 重读放在 latch，源码里的 for 条件才是那一次纯 Count / Length。
    /// </summary>
    private static bool TryLoopStep(
        ImmutableArray<StructuredStatement> statements,
        SemanticExpression condition,
        out SemanticExpression.Local iterator,
        out SemanticStatement.Assign step,
        out IEnumerable<StructuredStatement> body)
    {
        iterator = null!;
        step = null!;
        body = [];
        var length = statements.Length;
        var trailingContinue = length >= 1 && statements[^1] is StructuredStatement.Continue;
        var end = trailingContinue ? length - 1 : length;
        var reloadEnd = end;
        while (end > 0 && IsTrailingBoundReload(statements, end - 1, condition, end))
        {
            end--;
        }

        // 重读留在体末、步进挪到它们后面：重读读到步进后的 i 时换序就差一圈，不收。
        if (end < 1
            || statements[end - 1] is not StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local local
                } assign
            })
        {
            return false;
        }

        if (!IsInduction(assign, local.Id) && CopyInduction(statements, end - 1, assign, local.Id) is { } normalized)
        {
            assign = normalized;
        }

        if (!IsInduction(assign, local.Id)
            || !UsesLocal(condition, local.Id)
            || statements.Skip(end).Take(reloadEnd - end).Any(item => UsesLocal(item, local.Id)))
        {
            return false;
        }

        iterator = local;
        step = assign;
        var stepIndex = end - 1;
        var continueIndex = trailingContinue ? length - 1 : -1;
        body = statements.Where((_, index) => index != stepIndex && index != continueIndex);
        return true;
    }

    /// <summary>
    /// 步进写在计数器的加宽副本上：体首 <c>c = sign_extend(i)</c>（IndVarSimplify 给下标加宽的那份）、体末 <c>i = 1 + c</c>
    /// （SkinsManager.PrepareSkinCases、BombManager.ResetBombs）。c 那句之后到步进之间不写 i、也不写 c 时，c 的低位就是 i，
    /// 赋回 i 只留 i 的宽度：<c>i = k + c</c> 恒等于 <c>i = k + i</c>（模 2^n）。只认整句拷贝与扩展（截断会丢高位，不认）。
    /// 返回规整后的步进；c 本身留在体里照旧当下标用。
    /// </summary>
    private static SemanticStatement.Assign? CopyInduction(
        ImmutableArray<StructuredStatement> statements,
        int stepIndex,
        SemanticStatement.Assign step,
        int localId)
    {
        if (Peel(step.Value) is not SemanticExpression.Binary { Operator: "+" or "-" } binary)
        {
            return null;
        }

        (SemanticExpression.Local? Copy, SemanticExpression.Binary? Replaced) found = (Peel(binary.Left), Peel(binary.Right)) switch
        {
            (SemanticExpression.Local left, SemanticExpression.Constant) => (left, binary with { Left = step.Target }),
            (SemanticExpression.Constant, SemanticExpression.Local right) when binary.Operator == "+" => (right, binary with { Right = step.Target }),
            _ => (null, null)
        };
        if (found is not ({ } copy, { } replaced) || copy.Id == localId)
        {
            return null;
        }

        for (var index = stepIndex - 1; index >= 0; index--)
        {
            if (statements[index] is StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value }
                }
                && target.Id == copy.Id)
            {
                return IsCopyOf(value, localId) ? step with { Value = replaced } : null;
            }

            // 往回找 c 的那句定义：路过的每一句都不能写 i、也不能写 c。
            if (StructuredLocalWrites.Writes(statements[index], copy.Id) || StructuredLocalWrites.Writes(statements[index], localId))
            {
                return null;
            }
        }

        return null;

        static bool IsCopyOf(SemanticExpression value, int id) =>
            value switch
            {
                SemanticExpression.Local { Id: var copied } => copied == id,
                SemanticExpression.Unary { Operator: "sign_extend" or "zero_extend", Operand: SemanticExpression.Local { Id: var extended } } => extended == id,
                _ => false
            };
    }

    private static bool IsTrailingBoundReload(
        ImmutableArray<StructuredStatement> statements,
        int index,
        SemanticExpression condition,
        int end)
    {
        if (statements[index] is not StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local bound
                } assign
            }
            || !IsPureBound(assign.Value)
            || !UsesLocal(condition, bound.Id)
            // 重读不依赖上界的旧值；<c>i = 1 + i</c> 是递推——体里不用 i 时它就是步进本身
            // （TrackTerrain.GetPosAtXZPos 的 <c>for (int o = 0; o &lt; noiseOctaves; o++)</c>，以前被当成重读跳过，找不到步进）。
            || UsesLocal(assign.Value, bound.Id))
        {
            return false;
        }

        return !statements.Take(index).Any(item => UsesLocal(item, bound.Id))
            && !statements
                .Skip(index + 1)
                .Take(end - index - 1)
                .Any(item => UsesLocal(item, bound.Id));
    }

    private static bool TryFinishFor(
        IReadOnlyList<StructuredStatement> precedingStatements,
        IEnumerable<StructuredStatement> followingStatements,
        int localId,
        SemanticExpression condition,
        SemanticStatement.Assign iterator,
        IEnumerable<StructuredStatement> body,
        EvidenceSet loopEvidence,
        out StructuredStatement.For result,
        out int initializerIndex,
        out bool keepInitializer)
    {
        result = null!;
        initializerIndex = -1;
        keepInitializer = false;
        if (!TryFindInitializer(precedingStatements, localId, out initializerIndex))
        {
            return false;
        }

        var initializer = (SemanticStatement.Assign)((StructuredStatement.Semantic)
            precedingStatements[initializerIndex]).Statement;
        // 查找循环在 break 之后还要用下标（switch / 越界判断）。
        // 初值留在 for 前面，发射层头部不再声明，后面才能读到同一个变量。
        keepInitializer = followingStatements.Any(statement => UsesLocal(statement, localId));
        // 留在前面的初值也挂在头部：读调用的初值那样就成了两份求值，不收。
        if (keepInitializer && !IsPure(initializer.Value))
        {
            return false;
        }

        result = new StructuredStatement.For(
            initializer,
            condition,
            iterator,
            StructuredStatementFactory.Block(body),
            initializer.Evidence.Union(loopEvidence).Union(iterator.Evidence));
        return true;
    }

    /// <summary>
    /// il2cpp 常把 <c>i++</c> 插在「用旧 i 取元素」和「用这个元素」之间。
    /// 后面那些语句只要不再读 i，把步进沉到体末，形状就回到源码里的 for。
    /// 后缀若只把 i 当 <c>arr[i]</c> 的下标用，且前缀已经这样用过，同样是
    /// copy-back / 同一颗元素，不是源码里的 <c>i++; arr[i] = x</c>。
    /// </summary>
    private static StructuredStatement.DoWhile SinkInduction(StructuredStatement.DoWhile loop) =>
        TrySinkInduction(loop.Condition, loop.Body.Statements, out var statements)
            ? loop with { Body = StructuredStatementFactory.Block(statements) }
            : loop;

    private static StructuredStatement.While SinkInduction(StructuredStatement.While loop) =>
        TrySinkInduction(loop.Condition, loop.Body.Statements, out var statements)
            ? loop with { Body = StructuredStatementFactory.Block(statements) }
            : loop;

    private static bool TrySinkInduction(
        SemanticExpression condition,
        ImmutableArray<StructuredStatement> body,
        out List<StructuredStatement> statements)
    {
        statements = [];
        if (!TryFindInductionStep(condition, body, out var iteratorId, out var stepIndex)
            || stepIndex == body.Length - 1)
        {
            return false;
        }

        var suffix = body.Skip(stepIndex + 1).ToArray();
        var prefix = body.Take(stepIndex).ToArray();
        if (suffix.Any(statement =>
                Writes(statement, iteratorId)
                || ContainsBreak([statement])
                || ContainsContinue([statement])
                || LeavesBody(statement)
                || HasNonArrayIndexUse(statement, iteratorId)))
        {
            return false;
        }

        if (suffix.Any(statement => HasArrayIndexUse(statement, iteratorId))
            && !prefix.Any(statement => HasArrayIndexUse(statement, iteratorId)))
        {
            return false;
        }

        statements = body.ToList();
        var step = statements[stepIndex];
        if (StepDelta(step, iteratorId) is not { } delta)
        {
            statements = [];
            return false;
        }

        statements.RemoveAt(stepIndex);
        // 后缀原来在步进之后执行，读到的 i 是步进后的值：挪到步进之前，那些读换成 i + d（d 为步进量）。
        // IR 里已经补偿过的下标（`arr[i - 1]`）因此折回 `arr[i]`；不换的话就差一（FlagPole.StartCollecting）。
        for (var index = stepIndex; index < statements.Count; index++)
        {
            statements[index] = Advance(statements[index], iteratorId, delta);
        }

        statements.Add(step);
        return true;
    }

    /// <summary>步进 <c>i = i + c</c> / <c>i = c + i</c> / <c>i = i - c</c>（可带转换）的有符号步长。</summary>
    private static long? StepDelta(StructuredStatement step, int localId)
    {
        if (step is not StructuredStatement.Semantic { Statement: SemanticStatement.Assign assign }
            || Peel(assign.Value) is not SemanticExpression.Binary { Operator: "+" or "-" } binary)
        {
            return null;
        }

        var (left, right) = (Peel(binary.Left), Peel(binary.Right));
        return (binary.Operator, left, right) switch
        {
            ("+", SemanticExpression.Local local, SemanticExpression.Constant { Value: { } value })
                when local.Id == localId && TryInteger(value, out var added) => added,
            ("+", SemanticExpression.Constant { Value: { } value }, SemanticExpression.Local local)
                when local.Id == localId && TryInteger(value, out var leading) => leading,
            ("-", SemanticExpression.Local local, SemanticExpression.Constant { Value: { } value })
                when local.Id == localId && TryInteger(value, out var subtracted) && subtracted != long.MinValue => -subtracted,
            _ => null
        };
    }

    /// <summary>语句里对 i 的读换成 <c>i + delta</c>，紧挨着的 <c>(i + delta) ± c</c> 折成一个常数偏移（为 0 时就是 i）。</summary>
    private static StructuredStatement Advance(StructuredStatement statement, int localId, long delta)
    {
        SemanticExpression.Binary? shifted = null;
        SemanticExpression.Local? original = null;
        return StructuredExpressionMap.Map(statement, expression =>
        {
            if (expression is SemanticExpression.Local local && local.Id == localId)
            {
                original ??= local;
                return shifted ??= new SemanticExpression.Binary(
                    "+",
                    local,
                    new SemanticExpression.Constant(delta, local.Type, local.Evidence),
                    local.Type,
                    local.Evidence);
            }

            if (shifted is not null
                && original is not null
                && expression is SemanticExpression.Binary { Operator: "+" or "-" } outer
                && ReferenceEquals(outer.Left, shifted)
                && outer.Right is SemanticExpression.Constant { Value: { } value }
                && TryInteger(value, out var offset))
            {
                long total;
                try
                {
                    total = outer.Operator == "+" ? checked(delta + offset) : checked(delta - offset);
                }
                catch (OverflowException)
                {
                    return expression;
                }

                return total == 0
                    ? original
                    : outer with
                    {
                        Operator = "+",
                        Left = original,
                        Right = new SemanticExpression.Constant(total, outer.Right.Type, outer.Right.Evidence)
                    };
            }

            return expression;
        });
    }

    private static bool TryFindInductionStep(
        SemanticExpression condition,
        ImmutableArray<StructuredStatement> body,
        out int iteratorId,
        out int stepIndex)
    {
        iteratorId = -1;
        stepIndex = -1;
        var found = 0;
        for (var index = 0; index < body.Length; index++)
        {
            if (body[index] is not StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local local
                    } assign
                }
                || !IsInduction(assign, local.Id)
                || !UsesLocal(condition, local.Id))
            {
                continue;
            }

            iteratorId = local.Id;
            stepIndex = index;
            found++;
        }

        return found == 1;
    }

    /// <summary>
    /// 体末上界写进条件，再把循环前已经算过的同一份纯上界收成局部。
    /// il2cpp 常写成 <c>n = GetValues(t).Length; for (; i &lt; GetValues(t).Length;)</c>，
    /// 后面还要用 n 判断越界——条件应读 n，不能再算一遍。
    /// </summary>
    private StructuredStatement.For RefineFor(
        StructuredStatement.For loop,
        IReadOnlyList<StructuredStatement> preceding,
        IEnumerable<StructuredStatement> following,
        Func<int, bool>? liveAfter = null) =>
        ReusePrecedingBoundLocal(
            DropInvariantTrailingReloads(FoldBoundLocal(loop, preceding, following, liveAfter), preceding),
            preceding);

    /// <summary>
    /// 体末 <c>count = list.Count</c> 就是下一轮条件要用的那个绑定。
    /// 折进 <c>i &lt; list.Count</c> 之后，源码里的 for 条件就露出来了。
    /// 上界局部在循环之后还可能被读就不折：删掉体末那次写，后面读到的是旧值
    /// （`if (…) { i = 0; do { …; i++; n = a.Length; } while (i < n); } Use(n)`——那次读在外层块里，同块的 <paramref name="following"/> 看不到）。
    /// 按原树上循环出口处的活跃性问（<paramref name="liveAfter"/>）；问不到原来那条语句时退回保守的计数：整份体里它只出现在这条循环与同块前文里。
    /// </summary>
    private StructuredStatement.For FoldBoundLocal(
        StructuredStatement.For loop,
        IReadOnlyList<StructuredStatement> preceding,
        IEnumerable<StructuredStatement> following,
        Func<int, bool>? liveAfter)
    {
        if (loop.Initializer.Target is not SemanticExpression.Local iterator
            || !TryBoundLocal(loop.Condition, iterator.Id, out var boundId)
            || following.Any(statement => UsesLocal(statement, boundId))
            || (liveAfter is not null
                ? liveAfter(boundId)
                : bodyCounts?.GetValueOrDefault(boundId)
                    > StructuredExpressionWalk.CountLocals(loop).GetValueOrDefault(boundId)
                    + preceding.Sum(statement => StructuredExpressionWalk.CountLocals(statement).GetValueOrDefault(boundId))))
        {
            return loop;
        }

        if (FoldReloadsBeforeEachTest(loop, boundId) is { } reloaded)
        {
            return reloaded;
        }

        var write = -1;
        SemanticExpression? bound = null;
        for (var index = 0; index < loop.Body.Statements.Length; index++)
        {
            if (loop.Body.Statements[index] is not StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local target
                    } assign
                }
                || target.Id != boundId)
            {
                continue;
            }

            if (write >= 0 || !IsPureBound(assign.Value))
            {
                return loop;
            }

            write = index;
            bound = assign.Value;
        }

        // 嵌在 if / switch 里的另一处写（continue 路径上抄的重读）：下面就地代换会连它的赋值目标一起换掉，不折。
        // 条件在步进之后才测：上界读计数器、或读的局部在这次写之后又被改（体里后面的语句、步进），代进条件读到的就是新值，
        // `n = a.Length + i; i++; } while (i < n)` 测的是 1 < a.Length，代成 `i < a.Length + i` 就成了 0 < a.Length——不折。
        // 读上界自己的是递推（`n = n - 1`，两端对换的右端下标），不是重读：删掉它上界就不再变了（trench LTUtility.reverse 曾成了
        // `for (…; i < last - 1; …) { …arr[last - 1]… }`）。
        if (write < 0
            || bound is null
            || loop.Body.Statements.Skip(write + 1).Any(statement => UsesLocal(statement, boundId))
            || loop.Body.Statements.Where((_, index) => index != write).Any(statement => Writes(statement, boundId))
            || SemanticExpressionWalk.All(bound).OfType<SemanticExpression.Local>().Any(read =>
                read.Id == iterator.Id
                || read.Id == boundId
                || loop.Body.Statements.Skip(write + 1).Any(statement => Writes(statement, read.Id))
                || Writes(new StructuredStatement.Semantic(loop.Iterator, loop.Iterator.Evidence), read.Id)))
        {
            return loop;
        }

        // 写之前体里还读这个上界（越界检查 `if (i >= n) throw`）：那里的 n 是上一圈末尾重读、紧接着测过条件的那份。
        // 读之前没有调用 / 字段写时，就地换成上界表达式还是同一个值；否则删掉这次重读会让它过期，不折。
        var fresh = new Dictionary<int, SemanticExpression> { [boundId] = bound };
        var lastUse = loop.Body.Statements.Take(write).Select((statement, index) => (statement, index))
            .Where(item => UsesLocal(item.statement, boundId))
            .Select(item => item.index)
            .DefaultIfEmpty(-1)
            .Max();
        if (lastUse >= 0
            && ReadsField(bound)
            && loop.Body.Statements.Take(lastUse + 1).Any(MayMutateFields))
        {
            return loop;
        }

        var body = loop.Body.Statements
            .Select((statement, index) => index < write && UsesLocal(statement, boundId)
                ? StructuredExpressionMap.Map(statement, expression => expression is SemanticExpression.Local local && local.Id == boundId ? bound : expression)
                : statement)
            .Where((_, index) => index != write);
        return loop with
        {
            Condition = Substitute(loop.Condition, fresh),
            Body = StructuredStatementFactory.Block(body)
        };
    }

    /// <summary>
    /// 上界局部在体里只被写、从不被读，而且每一处写都紧挨着下一次测条件：体末那句（后面只剩步进），或者某个 continue 之前
    /// （中间只有寄存器运算）——结构化器给 continue 抄循环尾巴时连条件前的重读一起抄了。每处写的都是同一个纯上界表达式时，
    /// 条件直接读它（测条件时求值，与重读出来的是同一个值），删掉所有重读。
    /// </summary>
    private static StructuredStatement.For? FoldReloadsBeforeEachTest(StructuredStatement.For loop, int boundId)
    {
        SemanticExpression? bound = null;
        var valid = true;
        var body = Strip(loop.Body.Statements, atBodyEnd: true);
        if (!valid || bound is null || body is null || Mentions(StructuredStatementFactory.Block(body), boundId))
        {
            return null;
        }

        return loop with
        {
            Condition = Substitute(loop.Condition, new Dictionary<int, SemanticExpression> { [boundId] = bound }),
            Body = StructuredStatementFactory.Block(body)
        };

        List<StructuredStatement> Strip(IEnumerable<StructuredStatement> statements, bool atBodyEnd)
        {
            var items = statements.ToList();
            var output = new List<StructuredStatement>(items.Count);
            for (var index = 0; index < items.Count; index++)
            {
                var statement = items[index];
                if (statement is StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var target }, Value: var value } }
                    && target == boundId)
                {
                    // 后面只剩寄存器运算，再往后是 continue（或体末）：这次写就是下一次测条件读到的值。
                    var next = index + 1;
                    while (next < items.Count && IsRegisterOnly(items[next]) && !Mentions(items[next], boundId))
                    {
                        next++;
                    }

                    var beforeTest = next == items.Count ? atBodyEnd : items[next] is StructuredStatement.Continue;
                    // 写与测条件之间还有那几句寄存器运算和 for 的步进：上界读的局部被它们改了，测条件时求值就不是重读出来的那个值
                    // （`n = a.Length + i; } … i++` 测的是旧 i 算出来的 n）。
                    var changedBeforeTest = SemanticExpressionWalk.All(value).OfType<SemanticExpression.Local>().Any(read =>
                        items.Skip(index + 1).Take(next - index - 1).Any(between => Writes(between, read.Id))
                        || Writes(new StructuredStatement.Semantic(loop.Iterator, loop.Iterator.Evidence), read.Id));
                    // 读上界自己（`n = n - 1`）是递推，不是重读。
                    var recurrence = SemanticExpressionWalk.All(value).OfType<SemanticExpression.Local>().Any(read => read.Id == boundId);
                    if (!beforeTest || changedBeforeTest || recurrence || !IsPureBound(value) || bound is not null && !StructuralEquality.Equal(bound, value))
                    {
                        valid = false;
                    }

                    bound ??= value;
                    continue;
                }

                output.Add(statement switch
                {
                    StructuredStatement.Block nested => StructuredStatementFactory.Block(Strip(nested.Statements, atBodyEnd && index == items.Count - 1)),
                    StructuredStatement.If conditional => conditional with
                    {
                        Then = StructuredStatementFactory.Block(Strip(conditional.Then.Statements, atBodyEnd && index == items.Count - 1)),
                        Else = conditional.Else is { } otherwise ? StructuredStatementFactory.Block(Strip(otherwise.Statements, atBodyEnd && index == items.Count - 1)) : null
                    },
                    StructuredStatement.Switch selection => selection with
                    {
                        Cases = [.. selection.Cases.Select(item => item with { Body = StructuredStatementFactory.Block(Strip(item.Body.Statements, false)) })],
                        Default = StructuredStatementFactory.Block(Strip(selection.Default.Statements, false))
                    },
                    _ => statement
                });
            }

            return output;
        }
    }

    /// <summary>
    /// 体末 <c>t = typeof(T)</c> / <c>t = GetValues(t)</c> 且循环前已经是同一个值：
    /// il2cpp 每个迭代重载 TypeInfo，源码里没有这句。条件若读 t，读到的仍是循环前那份。
    /// </summary>
    private static StructuredStatement.For DropInvariantTrailingReloads(
        StructuredStatement.For loop,
        IReadOnlyList<StructuredStatement> preceding)
    {
        var body = loop.Body.Statements.ToList();
        while (body.Count > 0
            && body[^1] is StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local target
                } assign
            }
            && IsLoopInvariantReload(assign.Value)
            && !body.Take(body.Count - 1).Any(item => UsesLocal(item, target.Id))
            && HasSameReachingDef(preceding, target.Id, assign.Value))
        {
            body.RemoveAt(body.Count - 1);
        }

        return body.Count == loop.Body.Statements.Length
            ? loop
            : loop with { Body = StructuredStatementFactory.Block(body) };
    }

    private static bool IsLoopInvariantReload(SemanticExpression expression) =>
        IsPureBound(expression) || IsTypeHandle(expression);

    private static bool IsTypeHandle(SemanticExpression expression) =>
        expression is SemanticExpression.RuntimeIntrinsic intrinsic
        && (intrinsic.Name.StartsWith("metadata.type:", StringComparison.Ordinal)
            || intrinsic.Name.StartsWith("typeof:", StringComparison.Ordinal));

    private static bool HasSameReachingDef(
        IReadOnlyList<StructuredStatement> preceding,
        int localId,
        SemanticExpression value)
    {
        for (var index = preceding.Count - 1; index >= 0; index--)
        {
            if (preceding[index] is not StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local target
                    } assign
                }
                || target.Id != localId)
            {
                if (Writes(preceding[index], localId))
                {
                    return false;
                }

                continue;
            }

            return SameBound(assign.Value, value);
        }

        return false;
    }

    /// <summary>
    /// 条件里又算了一遍循环前已经写入的纯上界：换成那个局部。
    /// 体里若改这个局部就不能换——那时条件读到的不再是循环前那份。
    /// </summary>
    private static StructuredStatement.For ReusePrecedingBoundLocal(
        StructuredStatement.For loop,
        IReadOnlyList<StructuredStatement> preceding)
    {
        if (loop.Initializer.Target is not SemanticExpression.Local iterator
            || loop.Condition is not SemanticExpression.Binary binary
            || !TryBoundExpression(binary, iterator.Id, out var bound, out var iteratorOnLeft)
            // 常量上界不算「又算了一遍」：循环前碰巧有个同值的局部（`Dictionary d = null`）不是上界，它后面还可能被 out 写掉。
            || bound is SemanticExpression.Local or SemanticExpression.Constant
            || !IsPureBound(bound)
            || !TryFindPrecedingSameBound(preceding, bound, out var stored)
            || loop.Body.Statements.Any(statement => Writes(statement, stored.Id))
            || ReadsField(bound) && loop.Body.Statements.Any(MayMutateFields))
        {
            // 上界读字段（<c>this.breaks.Length</c>）、体里又有调用 / 字段写：每一圈的条件重读那个字段，
            // 循环前那份可能已经过期，不能拿来顶替。
            return loop;
        }

        return loop with
        {
            Condition = iteratorOnLeft
                ? binary with { Right = stored }
                : binary with { Left = stored }
        };
    }

    /// <summary>上界读的东西别人改得了：字段、数组元素，或经调用（<c>list.Count</c>）取的值。</summary>
    private static bool ReadsField(SemanticExpression expression) =>
        SemanticExpressionWalk.All(expression).Any(node =>
            node is SemanticExpression.Field or SemanticExpression.ArrayElement or SemanticExpression.Call);

    /// <summary>这段语句可能改写字段：调用（被调方能写任何字段）或对字段 / 数组元素的赋值。</summary>
    private static bool MayMutateFields(StructuredStatement statement) =>
        StructuredExpressionWalk.All(statement).Any(node => node is SemanticExpression.Call)
        || Assigns(statement);

    private static bool Assigns(StructuredStatement statement) =>
        statement switch
        {
            StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Field or SemanticExpression.ArrayElement } } => true,
            StructuredStatement.Semantic { Statement: SemanticStatement.StoreIntrinsic } => true,
            StructuredStatement.Block block => block.Statements.Any(Assigns),
            StructuredStatement.If conditional => Assigns(conditional.Then) || conditional.Else is { } otherwise && Assigns(otherwise),
            StructuredStatement.While loop => Assigns(loop.Body),
            StructuredStatement.DoWhile loop => Assigns(loop.Body),
            StructuredStatement.For loop => Assigns(loop.Body),
            StructuredStatement.ForEach loop => Assigns(loop.Body),
            StructuredStatement.Using scope => Assigns(scope.Body),
            StructuredStatement.Switch selection => selection.Cases.Any(item => Assigns(item.Body)) || Assigns(selection.Default),
            StructuredStatement.Try guarded => guarded.AllBlocks().Any(Assigns),
            _ => false
        };

    private static bool TryBoundExpression(
        SemanticExpression.Binary condition,
        int iteratorId,
        out SemanticExpression bound,
        out bool iteratorOnLeft)
    {
        bound = condition.Right;
        iteratorOnLeft = true;
        if (condition.Operator is not ("<" or ">" or "<=" or ">="))
        {
            return false;
        }

        if (IsIteratorSide(condition.Left, iteratorId)
            && !IsIteratorSide(condition.Right, iteratorId))
        {
            bound = condition.Right;
            iteratorOnLeft = true;
            return true;
        }

        if (IsIteratorSide(condition.Right, iteratorId)
            && !IsIteratorSide(condition.Left, iteratorId))
        {
            bound = condition.Left;
            iteratorOnLeft = false;
            return true;
        }

        return false;
    }

    private static bool IsIteratorSide(SemanticExpression expression, int iteratorId) =>
        expression is SemanticExpression.Local local && local.Id == iteratorId
        || expression is SemanticExpression.Unary { Operand: { } inner }
            && IsIteratorSide(inner, iteratorId);

    private static bool TryFindPrecedingSameBound(
        IReadOnlyList<StructuredStatement> preceding,
        SemanticExpression bound,
        out SemanticExpression.Local stored)
    {
        stored = null!;
        for (var index = preceding.Count - 1; index >= 0; index--)
        {
            if (preceding[index] is not StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local target
                    } assign
                })
            {
                continue;
            }

            if (!SameBound(assign.Value, bound) || !IsPureBound(assign.Value))
            {
                continue;
            }

            // 之后又写过（包括按引用交出去）的局部已经不是那份上界了。
            if (preceding.Skip(index + 1).Any(statement => Writes(statement, target.Id)
                || StructuredExpressionWalk.All(statement).OfType<SemanticExpression.Call>().Any(call => call.Arguments.Any(argument => argument is SemanticExpression.Local { Id: var id } && id == target.Id))))
            {
                return false;
            }

            stored = target;
            return true;
        }

        return false;
    }

    private static bool TryBoundLocal(
        SemanticExpression condition,
        int iteratorId,
        out int boundId)
    {
        boundId = -1;
        if (condition is not SemanticExpression.Binary
            {
                Operator: "<" or ">" or "<=" or ">="
            } compare)
        {
            return false;
        }

        if (IsIteratorSide(compare.Left, iteratorId)
            && !IsIteratorSide(compare.Right, iteratorId)
            && TryBoundLocalId(compare.Right, iteratorId, out boundId))
        {
            return true;
        }

        return IsIteratorSide(compare.Right, iteratorId)
            && !IsIteratorSide(compare.Left, iteratorId)
            && TryBoundLocalId(compare.Left, iteratorId, out boundId);
    }

    /// <summary>
    /// 条件上界里的局部：<c>i &lt; n</c> 或 <c>i &lt; n - 1</c>。后者是
    /// <c>for (i = 1; i &lt; s.Length - 1; i++)</c> 在 latch 里重读 Length 的形状。
    /// </summary>
    private static bool TryBoundLocalId(
        SemanticExpression boundSide,
        int iteratorId,
        out int boundId)
    {
        boundId = -1;
        var peeled = Peel(boundSide);
        if (peeled is SemanticExpression.Local local && local.Id != iteratorId)
        {
            boundId = local.Id;
            return true;
        }

        if (peeled is not SemanticExpression.Binary
            {
                Operator: "+" or "-"
            } binary)
        {
            return false;
        }

        var left = Peel(binary.Left);
        var right = Peel(binary.Right);
        if (left is SemanticExpression.Local stored
            && stored.Id != iteratorId
            && IsConstantInteger(right, out _))
        {
            boundId = stored.Id;
            return true;
        }

        if (binary.Operator == "+"
            && right is SemanticExpression.Local other
            && other.Id != iteratorId
            && IsConstantInteger(left, out _))
        {
            boundId = other.Id;
            return true;
        }

        return false;
    }

    /// <summary>
    /// <c>if (G) for (i = K; C; i++)</c> 在 <c>G</c> 就是 <c>C[i↦K]</c> 时，
    /// 守卫是编译器插的入口测试，不是源码。空集合时两边都不进循环。
    /// 真支里只有 Default / 常数初值时，也可以一起抬出来——那些局部若循环
    /// 不走就不会被后面读到。初值不必是常数，只在寄存器上算（不访存、不调用、不会抛）就行：守卫不成立时多算一次不可观察
    /// （倒序遍历 <c>if (count &gt;= 1) { for (int i = count - 1; i &gt;= 0; i--) … }</c>）。
    /// </summary>
    private bool TryUnwrapGuardedFor(
        IReadOnlyList<StructuredStatement> preceding,
        StructuredStatement statement,
        IEnumerable<StructuredStatement> following,
        EntryGuard? enclosing,
        Func<int, bool>? liveAfter,
        out StructuredStatement.For loop,
        out ImmutableArray<StructuredStatement> liftedPrefix,
        out int deadBoundIndex)
    {
        loop = null!;
        liftedPrefix = [];
        deadBoundIndex = -1;
        if (statement is not StructuredStatement.If
            {
                Else: null,
                Then.Statements: { Length: > 0 } then
            } guard
            || then[^1] is not StructuredStatement.For candidate
            || !then.Take(then.Length - 1).All(item => IsDroppableInit(item, candidate))
            || candidate.Initializer is not
            {
                Target: SemanticExpression.Local iterator,
                Value: var initial
            }
            || !(initial is SemanticExpression.Constant { Value: { } raw } && TryInteger(raw, out _) || IsArithmetic(initial))
            || IsLiveOutside(iterator.Id))
        {
            return false;
        }

        bool IsLiveOutside(int id) =>
            following.Any(item => UsesLocal(item, id))
            || (liveAfter is not null
                ? liveAfter(id)
                : bodyCounts is null
                    || bodyCounts.GetValueOrDefault(id)
                        > StructuredExpressionWalk.CountLocals(statement).GetValueOrDefault(id)
                            + preceding.Sum(p => StructuredExpressionWalk.CountLocals(p).GetValueOrDefault(id)));

        var prefix = then.Take(then.Length - 1).ToImmutableArray();
        if (NotEqualExitAsLess(guard.Condition, candidate, iterator.Id) is { } less)
        {
            candidate = candidate with { Condition = less };
        }

        // 守卫读的局部可以定义在外层守卫之外（定义、外层守卫、这条 if 是一条直线）。
        if (!IsRedundantEntryGuard(
                guard.Condition,
                candidate.Condition,
                iterator.Id,
                initial,
                [.. OuterLine(enclosing), .. preceding],
                prefix,
                candidate)
            || prefix.Any(item => AssignedLocals(item).Any(IsLiveOutside)))
        {
            return false;
        }

        loop = candidate;
        liftedPrefix = prefix;
        if (TryBoundOfCompare(guard.Condition, out var bound)
            && bound is SemanticExpression.Local boundLocal
            && !UsesLocal(candidate, boundLocal.Id)
            && !IsLiveOutside(boundLocal.Id)
            && !prefix.Any(item => UsesLocal(item, boundLocal.Id))
            && TryFindBoundAssign(preceding, boundLocal.Id, out var index)
            && !preceding.Skip(index + 1).Any(item => UsesLocal(item, boundLocal.Id)))
        {
            deadBoundIndex = index;
        }

        return true;
    }

    /// <summary>
    /// LLVM 把 <c>for (i = c0; i &lt; n; i++)</c> 旋转成「先测 c0 &lt; n，再 do-while」之后常把出口换成 <c>i != n</c>：
    /// i 从 c0 起每次 +1、n 在循环里不变、入口已知 c0 &lt; n 时，每次测试 i ≤ n，两者同真同假。
    /// 这里只给出 <c>i &lt; n</c> 的写法；守卫是不是恰好 c0 &lt; n 由随后的 <see cref="IsRedundantEntryGuard"/> 核，
    /// 不是就整条不改。无符号守卫不收（写出来的 &lt; 按有符号算）。
    /// n 只认局部 / 形参 / 常量与它们的数组长度：<c>Count</c> 之类在体里会变，变了 != 与 &lt; 就不等价。
    /// </summary>
    private static SemanticExpression? NotEqualExitAsLess(
        SemanticExpression guard,
        StructuredStatement.For loop,
        int iteratorId)
    {
        if (Peel(loop.Condition) is not SemanticExpression.Binary { Operator: "!=" } exit
            || Peel(loop.Iterator.Value) is not SemanticExpression.Binary { Operator: "+" } step
            || !(Peel(step.Left) is SemanticExpression.Local { Id: var leftId } && leftId == iteratorId && IsInteger(Peel(step.Right), 1)
                || Peel(step.Right) is SemanticExpression.Local { Id: var rightId } && rightId == iteratorId && IsInteger(Peel(step.Left), 1)))
        {
            return null;
        }

        bool IsCountedExitCounter(SemanticExpression expr, SemanticExpression otherBound)
        {
            if (Peel(expr) is SemanticExpression.Local { Id: var id } && id == iteratorId)
            {
                return true;
            }

            // 64 位归纳计数器与 32 位有符号上界比 `bound != (int)i`（从非负 int 常量起每次 +1）：
            // 在 0 <= i <= bound <= int.MaxValue 区间内 `(int)i` 与 `i` 无截断误差。
            return expr is SemanticExpression.Unary
                {
                    Operator: "truncate",
                    Operand: SemanticExpression.Local { Id: var innerId },
                    Type: TypeConstraint.Integer { Width: 32, Signedness: Signedness.Signed }
                }
                && innerId == iteratorId
                && otherBound.Type is TypeConstraint.Integer { Width: <= 32, Signedness: Signedness.Signed }
                && Semantics.SemanticConstants.TryInt64(loop.Initializer.Value, out var initVal)
                && initVal is >= 0 and <= int.MaxValue;
        }

        var (counter, bound) = IsCountedExitCounter(exit.Left, exit.Right)
            ? (exit.Left, exit.Right)
            : (exit.Right, exit.Left);
        if (!IsCountedExitCounter(counter, bound)
            || UsesLocal(bound, iteratorId)
            || Writes(loop.Body, iteratorId)
            || !IsInvariantCount(Peel(bound), loop)
            || Peel(guard) is SemanticExpression.Binary { Left.Type: TypeConstraint.Integer { Signedness: Signedness.Unsigned } }
                or SemanticExpression.Binary { Right.Type: TypeConstraint.Integer { Signedness: Signedness.Unsigned } })
        {
            return null;
        }

        return new SemanticExpression.Binary("<", counter, bound, exit.Type, exit.Evidence);
    }

    /// <summary>循环里不变的上界：局部 / 形参 / 常量，或它们的数组长度（长度不可变）；用到的局部/形参在体与步进里都不写。</summary>
    private static bool IsInvariantCount(SemanticExpression bound, StructuredStatement.For loop)
    {
        // 数组长度的字段键有两种写法：System.Array 上的 Length，或语义层合成在数组类型（T[]）上的那个。
        var root = bound is SemanticExpression.Field { Key.Name: "Length", Receiver: { } array } length
            && (length.Key.DeclaringType is { Namespace: "System", Name: "Array" }
                || ManagedArrayType.RankOf(length.Key.DeclaringType.Name) >= 1)
            ? Peel(array)
            : bound;
        return root switch
        {
            SemanticExpression.Constant => true,
            SemanticExpression.Parameter param => !WritesParameter(loop.Body, param.Index)
                && !StructuredLocalWrites.Writes(loop.Iterator, expr => expr is SemanticExpression.Parameter p && p.Index == param.Index),
            SemanticExpression.Local local => !Writes(loop.Body, local.Id)
                && !(loop.Iterator.Target is SemanticExpression.Local { Id: var stepped } && stepped == local.Id),
            _ => false
        };
    }

    private static bool IsRedundantEntryGuard(
        SemanticExpression guard,
        SemanticExpression condition,
        int iteratorId,
        SemanticExpression init,
        IReadOnlyList<StructuredStatement> preceding,
        IReadOnlyList<StructuredStatement> prefix,
        StructuredStatement.For loop)
    {
        // 首轮测条件时读到的是循环之前的值：体里才赋的上界不能代进来（体里那份要到第一圈之后才有）。
        var map = new Dictionary<int, SemanticExpression>();
        CollectBoundSubstitutions(map, [.. preceding, .. prefix]);
        map[iteratorId] = init;
        // 初值自己读的局部（倒序遍历的 count - 1）也套同一张表，守卫与首轮条件才说同一个东西（count 已被代成 list.Count）。
        if (!UsesLocal(init, iteratorId))
        {
            map[iteratorId] = Substitute(init, map);
        }

        if (SameTest(Substitute(guard, map), Substitute(condition, map)))
        {
            return true;
        }

        // 替换只走一层：条件的上界是守卫所测局部的加宽拷贝（MenuShop.RefreshShop：`n = arr.Length; if (n >= 1) { m = sign_extend(n); for (i = 0; i < m; i++) … }`，
        // 循环比较是 64 位的）时，条件代成 `0 < sign_extend(n)`、守卫却代成 `arr.Length >= 1`。守卫读的局部在 if 里循环前那几句中没被写时，
        // 只用那几句的定义代条件、守卫原样比：那些定义读到的正是守卫测的那个值。
        var guardReads = SemanticExpressionWalk.All(guard).OfType<SemanticExpression.Local>().Select(local => local.Id).ToHashSet();
        if (prefix.Any(statement => guardReads.Any(id => Writes(statement, id))))
        {
            return false;
        }

        var inner = new Dictionary<int, SemanticExpression>();
        CollectBoundSubstitutions(inner, prefix);
        inner[iteratorId] = init;
        if (!UsesLocal(init, iteratorId))
        {
            inner[iteratorId] = Substitute(init, inner);
        }

        return SameTest(guard, Substitute(condition, inner));

        // 两边都化成「同一个上界 ≥ 同一个常数」。
        static bool SameTest(SemanticExpression guarded, SemanticExpression atInit) =>
            TryAsBoundAtLeast(guarded, out var guardBound, out var guardMin)
            && TryAsBoundAtLeast(atInit, out var condBound, out var condMin)
            && guardMin == condMin
            && (SameBound(guardBound, condBound) || SameCountLike(guardBound, condBound));
    }

    /// <summary>
    /// 一条直线上各局部在末尾的值（纯上界式），按顺序收进 <paramref name="map"/>；遇到标签全部作废。之后又被写过的局部作废（哪怕那次写不是纯式，
    /// 末尾的值也不再是这个）；式子读的局部在它之后又被写的不记——代进去说的是改写后的那个局部，不是当时读到的值
    /// （`m = sign_extend(n); n = Read(); if (n < 1) return;` 里的 m 不是 `sign_extend(n)`）。嵌在后面语句里、整句给它赋同一个式子的那些不算改写：
    /// 循环体末把上界原样重读一遍（RFShard：`x8 = shards.Count; … for (…) { …; x8 = shards.Count; } … if (x8 >= 1)`；
    /// SplinePrimitive.ApplyOffset 的 `points = this.points`），末尾的值还是那个式子，式子读的局部之后又没被写过。
    /// </summary>
    private static void CollectBoundSubstitutions(
        Dictionary<int, SemanticExpression> map,
        IReadOnlyList<StructuredStatement> statements)
    {
        for (var index = 0; index < statements.Count; index++)
        {
            var statement = statements[index];
            // 标签：别的路径可以从那里汇进来，之前的定义到这里不一定还成立。
            if (HasLabel(statement))
            {
                map.Clear();
                continue;
            }

            foreach (var stale in map.Keys.Where(id => Writes(statement, id) && Writes(WithoutRereads(statement, id, map[id]), id)).ToList())
            {
                map.Remove(stale);
            }

            if (statement is StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local local,
                        Value: { } value
                    }
                }
                && IsPureBound(value)
                && !SemanticExpressionWalk.All(value).OfType<SemanticExpression.Local>()
                    .Any(read => statements.Skip(index + 1).Any(later => Writes(later, read.Id))))
            {
                map[local.Id] = value;
            }
        }

        // 去掉语句里（嵌在块、if、循环、switch、try 里的也去）整句给 id 赋 value 的那些。
        static StructuredStatement WithoutRereads(StructuredStatement statement, int id, SemanticExpression value) =>
            StructuredRewrite.MapChildren(statement, JumpScope.Root(null), (block, _) => block with
            {
                Statements = [.. block.Statements
                    .Where(item => item is not StructuredStatement.Semantic
                        {
                            Statement: SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var assigned }
                        }
                        || target.Id != id
                        || !StructuralEquality.Equal(assigned, value))
                    .Select(item => WithoutRereads(item, id, value))]
            });
    }

    /// <summary>
    /// 守卫链上、循环所在这一块之前的直线：最外一层守卫之前的语句、……、这层守卫之前的语句。守卫条件是纯的（不写局部）才往外接。
    /// </summary>
    private static List<StructuredStatement> OuterLine(EntryGuard? guard)
    {
        var line = new List<StructuredStatement>();
        for (var current = guard; current is not null && IsPure(current.Condition); current = current.Outer)
        {
            line.InsertRange(0, current.Preceding);
        }

        return line;
    }

    private static bool HasLabel(StructuredStatement statement) =>
        StructuredLabels.ContainsLabel(statement);

    private static bool SameCountLike(SemanticExpression left, SemanticExpression right) =>
        left is SemanticExpression.Call first
        && right is SemanticExpression.Call second
        && first.DisplayName is "get_Length" or "get_Count" or "Length" or "Count"
        && first.DisplayName == second.DisplayName
        && SameNullable(first.Receiver, second.Receiver);

    /// <summary>
    /// 整数比较收成 <c>bound &gt;= threshold</c>。只移动不溢出的加减常数。
    /// <c>1 &lt; Length - 1</c> 与 <c>Length - 1 &gt;= 2</c> 都是 Length ≥ 3。
    /// </summary>
    internal static bool TryAsBoundAtLeast(
        SemanticExpression condition,
        out SemanticExpression bound,
        out long atLeast)
    {
        bound = condition;
        atLeast = 0;
        if (Peel(condition) is not SemanticExpression.Binary
            {
                Operator: "<" or "<=" or ">" or ">="
            } compare
            || !TryConstSide(compare, out var nonConst, out var towardBound, out var rhs)
            || !TrySplitOffset(nonConst, out bound, out var offset))
        {
            return false;
        }

        long shifted;
        try
        {
            shifted = checked(rhs - offset);
        }
        catch (OverflowException)
        {
            return false;
        }

        return TryLowerBound(towardBound, shifted, out atLeast);
    }

    private static bool TryConstSide(
        SemanticExpression.Binary compare,
        out SemanticExpression nonConst,
        out string towardBound,
        out long rhs)
    {
        nonConst = compare.Left;
        towardBound = compare.Operator;
        rhs = 0;
        if (IsConstantInteger(compare.Right, out rhs))
        {
            nonConst = compare.Left;
            towardBound = compare.Operator;
            return true;
        }

        if (IsConstantInteger(compare.Left, out rhs))
        {
            nonConst = compare.Right;
            towardBound = FlipCompare(compare.Operator);
            return true;
        }

        return false;
    }

    private static bool TrySplitOffset(
        SemanticExpression expression,
        out SemanticExpression bound,
        out long offset)
    {
        var peeled = Peel(expression);
        if (peeled is SemanticExpression.Binary
            {
                Operator: "-",
                Left: var left,
                Right: var right
            }
            && IsConstantInteger(right, out var subtracted))
        {
            bound = left;
            offset = -subtracted;
            return true;
        }

        if (peeled is SemanticExpression.Binary { Operator: "+" } plus)
        {
            if (IsConstantInteger(plus.Right, out var added))
            {
                bound = plus.Left;
                offset = added;
                return true;
            }

            if (IsConstantInteger(plus.Left, out var leading))
            {
                bound = plus.Right;
                offset = leading;
                return true;
            }
        }

        bound = peeled;
        offset = 0;
        return true;
    }

    private static bool TryLowerBound(string op, long rhs, out long atLeast)
    {
        atLeast = 0;
        switch (op)
        {
            case ">=":
                atLeast = rhs;
                return true;
            case ">":
                if (rhs == long.MaxValue)
                {
                    return false;
                }

                atLeast = rhs + 1;
                return true;
            default:
                return false;
        }
    }

    private static string FlipCompare(string op) => op switch
    {
        "<" => ">",
        "<=" => ">=",
        ">" => "<",
        ">=" => "<=",
        _ => op
    };

    private static SemanticExpression ResolveBound(
        SemanticExpression bound,
        IReadOnlyList<StructuredStatement> preceding)
    {
        if (bound is SemanticExpression.Local local
            && TryFindBoundAssign(preceding, local.Id, out var index))
        {
            return ((SemanticStatement.Assign)((StructuredStatement.Semantic)
                preceding[index]).Statement).Value;
        }

        return bound;
    }

    private static bool TryBoundOfCompare(
        SemanticExpression condition,
        out SemanticExpression bound) =>
        TryAsBoundAtLeast(condition, out bound, out _);

    private bool IsDroppableInit(StructuredStatement statement, StructuredStatement.For guarded) =>
        statement is StructuredStatement.Semantic
        {
            Statement: SemanticStatement.Assign
            {
                Target: SemanticExpression.Local target,
                Value: { } value
            }
        }
        && (value is SemanticExpression.Constant
            || IsPlaceholder(value)
            // 值只做寄存器 / 地址算术、整个方法里除了这句只在被守卫的这条 for 里出现（或根本没人读）的局部：抬到守卫外面多算一次不可观察
            // ——下标改写成 `arr[i]` 之后剩下的 `p = ptr.add(32, arr)`（FlagPole.Awake 的 `for (int i = 0; i < array.Length; i++)` 因此留着守卫）、
            // 循环比较是 64 位时上界的加宽拷贝 `m = sign_extend(n)`（MenuShop.RefreshShop）。
            || bodyCounts is not null
                && bodyCounts.GetValueOrDefault(target.Id) == 1 + StructuredExpressionWalk.CountLocals(guarded).GetValueOrDefault(target.Id)
                && IsArithmetic(value));

    /// <summary>不访存、不调用、不会抛（没有整数除法）的算式。</summary>
    private static bool IsArithmetic(SemanticExpression expression) =>
        SemanticExpressionWalk.All(expression).All(item =>
            item is SemanticExpression.Constant
                or SemanticExpression.Local { Type: not TypeConstraint.ManagedByRef }
                or SemanticExpression.Parameter { Type: not TypeConstraint.ManagedByRef }
                or SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" or "ptr.sub" or "ptr.subtract" }
            || (item is SemanticExpression.Binary { Operator: "/" or "%" or "/u" or "%u" or "div" or "rem" or "udiv" or "urem" or "sdiv" or "srem" or "div.un" or "rem.un" } div
                ? div.Operator is "/" or "%" or "div" or "rem" && div.Type is TypeConstraint.Float
                : item is SemanticExpression.Binary)
            || item is SemanticExpression.Unary { Operator: "truncate" or "sign_extend" or "zero_extend" or "-" or "~" or "!" });

    /// <summary>
    /// 块里（含嵌套语句、for 头部、foreach / using / catch 变量、按引用传的实参）会被写的局部。
    /// </summary>
    private static HashSet<int> WrittenLocals(StructuredStatement.Block block)
    {
        var written = new HashSet<int>();
        Visit(block);
        return written;

        void Note(SemanticStatement statement)
        {
            // `x = x`（出 SSA 留下的自拷贝）不改值，不算写。
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local local } assign
                && !(assign.Value is SemanticExpression.Local source && source.Id == local.Id))
            {
                written.Add(local.Id);
            }

            foreach (var call in SemanticExpressionWalk.All(statement).OfType<SemanticExpression.Call>())
            {
                if (call.ParameterTypes.IsDefault)
                {
                    continue;
                }

                foreach (var (argument, type) in call.Arguments.Zip(call.ParameterTypes))
                {
                    if (argument is SemanticExpression.Local passed && type is TypeConstraint.ManagedByRef)
                    {
                        written.Add(passed.Id);
                    }
                }
            }
        }

        void Visit(StructuredStatement statement)
        {
            switch (statement)
            {
                case StructuredStatement.Semantic semantic:
                    Note(semantic.Statement);
                    break;
                case StructuredStatement.Block nested:
                    foreach (var child in nested.Statements)
                    {
                        Visit(child);
                    }

                    break;
                case StructuredStatement.If conditional:
                    Visit(conditional.Then);
                    if (conditional.Else is { } otherwise)
                    {
                        Visit(otherwise);
                    }

                    break;
                case StructuredStatement.While loop:
                    Visit(loop.Body);
                    break;
                case StructuredStatement.DoWhile loop:
                    Visit(loop.Body);
                    break;
                case StructuredStatement.For loop:
                    Note(loop.Initializer);
                    if (!loop.ExtraInitializers.IsDefaultOrEmpty)
                    {
                        foreach (var extraInit in loop.ExtraInitializers)
                        {
                            Note(extraInit);
                        }
                    }

                    Note(loop.Iterator);
                    if (!loop.ExtraIterators.IsDefaultOrEmpty)
                    {
                        foreach (var extraIter in loop.ExtraIterators)
                        {
                            Note(extraIter);
                        }
                    }

                    Visit(loop.Body);
                    break;
                case StructuredStatement.ForEach loop:
                    if (loop.Item is { } element)
                    {
                        written.Add(element.Id);
                    }

                    Visit(loop.Body);
                    break;
                case StructuredStatement.Using scope:
                    written.Add(scope.Resource.Id);
                    Visit(scope.Body);
                    break;
                case StructuredStatement.Switch selection:
                    foreach (var arm in selection.Cases)
                    {
                        Visit(arm.Body);
                    }

                    Visit(selection.Default);
                    break;
                case StructuredStatement.Try guarded:
                    Visit(guarded.Body);
                    if (guarded.Exception is { } caught)
                    {
                        written.Add(caught.Id);
                    }

                    if (!guarded.Catches.IsDefaultOrEmpty)
                    {
                        foreach (var clause in guarded.Catches)
                        {
                            if (clause.Exception is { } catchEx)
                            {
                                written.Add(catchEx.Id);
                            }

                            Visit(clause.Body);
                        }
                    }
                    else
                    {
                        Visit(guarded.Handler);
                    }

                    if (guarded.EffectiveFinally is { } fin && !ReferenceEquals(fin, guarded.Handler))
                    {
                        Visit(fin);
                    }

                    break;
            }
        }
    }

    private static IEnumerable<int> AssignedLocals(StructuredStatement statement) =>
        statement is StructuredStatement.Semantic
        {
            Statement: SemanticStatement.Assign
            {
                Target: SemanticExpression.Local local
            }
        }
            ? [local.Id]
            : [];

    private static bool IsPositiveBoundGuard(
        SemanticExpression condition,
        out SemanticExpression bound)
    {
        bound = condition;
        if (condition is not SemanticExpression.Binary
            {
                Operator: var op,
                Left: var left,
                Right: var right
            })
        {
            return false;
        }

        if ((op is ">=" && IsInteger(right, 1) || op is ">" && IsInteger(right, 0))
            && IsBoundExpression(left))
        {
            bound = left;
            return true;
        }

        if ((op is "<=" && IsInteger(left, 1) || op is "<" && IsInteger(left, 0))
            && IsBoundExpression(right))
        {
            bound = right;
            return true;
        }

        return false;
    }

    private static bool IsLessThanBound(
        SemanticExpression condition,
        int iteratorId,
        SemanticExpression bound)
    {
        if (condition is not SemanticExpression.Binary
            {
                Operator: var op,
                Left: var left,
                Right: var right
            })
        {
            return false;
        }

        if (op is "<" or "<="
            && left is SemanticExpression.Local iterator
            && iterator.Id == iteratorId)
        {
            return SameBound(right, bound);
        }

        return (op is ">" or ">=")
            && right is SemanticExpression.Local other
            && other.Id == iteratorId
            && SameBound(left, bound);
    }

    private static bool IsLessThanBoundViaAssign(
        SemanticExpression condition,
        int iteratorId,
        SemanticExpression bound,
        IReadOnlyList<StructuredStatement> preceding)
    {
        if (bound is not SemanticExpression.Local local
            || !TryFindBoundAssign(preceding, local.Id, out var index))
        {
            return false;
        }

        var assign = (SemanticStatement.Assign)((StructuredStatement.Semantic)
            preceding[index]).Statement;
        return IsLessThanBound(condition, iteratorId, assign.Value);
    }

    internal static bool SameBound(SemanticExpression left, SemanticExpression right) =>
        left switch
        {
            SemanticExpression.Local local
                when right is SemanticExpression.Local other =>
                local.Id == other.Id,
            // 同一个形参的两次出现各带各的证据，按序号比。
            SemanticExpression.Parameter parameter
                when right is SemanticExpression.Parameter other =>
                parameter.Index == other.Index,
            SemanticExpression.Constant { Value: { } value }
                when right is SemanticExpression.Constant { Value: { } otherValue } =>
                TryInteger(value, out var number) && TryInteger(otherValue, out var otherNumber) ? number == otherNumber : value.Equals(otherValue),
            SemanticExpression.Field field
                when right is SemanticExpression.Field other =>
                Model.FieldKey.TokenCompatibleEquals(field.Key, other.Key)
                && field.IsStatic == other.IsStatic
                && SameNullable(field.Receiver, other.Receiver),
            SemanticExpression.Call call
                when right is SemanticExpression.Call other =>
                call.DisplayName == other.DisplayName
                && call.Method == other.Method
                && SameNullable(call.Receiver, other.Receiver)
                && call.Arguments.Length == other.Arguments.Length
                && call.Arguments.Zip(other.Arguments, SameBound).All(equal => equal),
            SemanticExpression.ArrayElement element
                when right is SemanticExpression.ArrayElement other =>
                SameBound(element.Array, other.Array)
                && SameBound(element.Index, other.Index)
                && (element.Second is null ? other.Second is null : other.Second is not null && SameBound(element.Second, other.Second))
                && (element.ExtraIndices.IsDefaultOrEmpty && other.ExtraIndices.IsDefaultOrEmpty
                    || !element.ExtraIndices.IsDefault
                        && !other.ExtraIndices.IsDefault
                        && element.ExtraIndices.Length == other.ExtraIndices.Length
                        && element.ExtraIndices.Zip(other.ExtraIndices, SameBound).All(equal => equal)),
            SemanticExpression.RuntimeIntrinsic intrinsic
                when right is SemanticExpression.RuntimeIntrinsic other =>
                intrinsic.Name == other.Name
                && intrinsic.Arguments.Length == other.Arguments.Length
                && intrinsic.Arguments.Zip(other.Arguments, SameBound).All(equal => equal),
            _ => left.Equals(right)
        };

    private static bool SameNullable(SemanticExpression? left, SemanticExpression? right) =>
        left is null && right is null
        || left is not null && right is not null && SameBound(left, right);

    private static bool IsBoundExpression(SemanticExpression expression) =>
        expression is SemanticExpression.Local
            or SemanticExpression.Field
            or SemanticExpression.ArrayElement
            || IsPureBound(expression);

    /// <summary>
    /// 循环上界的重读：<c>list.Count</c> 在 IR 里是 <c>get_Count</c>，不是字段，
    /// 但和 <c>_size</c> 一样没有副作用，可以折进 for 条件。
    /// </summary>
    internal static bool IsPureBound(SemanticExpression expression) =>
        IsPure(expression)
        || expression is SemanticExpression.Call
        {
            DisplayName: "get_Count" or "get_Length" or "Count" or "Length",
            Arguments: []
        } length
            && (length.Receiver is null || IsPureBound(length.Receiver))
        || expression is SemanticExpression.Call
        {
            DisplayName: "GetValues"
        } values
            && (values.Receiver is null || IsPure(values.Receiver))
            && values.Arguments.All(IsPure)
        || expression is SemanticExpression.Field
        {
            Key.Name: "Length" or "Count" or "_size"
        } field
            && (field.Receiver is null || IsPureBound(field.Receiver));

    private static bool IsZero(SemanticExpression.Constant constant) =>
        IsInteger(constant, 0);

    private static bool IsInteger(SemanticExpression expression, long expected) =>
        expression is SemanticExpression.Constant { Value: { } value }
        && TryInteger(value, out var number)
        && number == expected;

    private static bool TryInteger(object value, out long result)
    {
        switch (value)
        {
            case int number:
                result = number;
                return true;
            case long number:
                result = number;
                return true;
            case uint number:
                result = number;
                return true;
            case ulong number when number <= long.MaxValue:
                result = (long)number;
                return true;
            default:
                result = 0;
                return false;
        }
    }

    /// <summary>
    /// 循环变量的初值语句。它不一定紧挨着循环：出 SSA 时同一条边上的几条 φ 拷贝会一起落在
    /// 循环之前，初值常被别的拷贝隔开。往回找到最近的那一条，只要中间的语句既不碰这个变量、
    /// 也不改初值表达式读到的东西，把初值挪进 <c>for</c> 的头部就与原来等价。
    /// 紧挨着循环的初值不挪动，读调用也行（<c>for (int i = list.Count - 1; i &gt;= 0; i--)</c>）；
    /// 这种初值不能同时留在循环前面（见 <see cref="TryCreateFor"/> 的 keepInitializer）。
    /// </summary>
    /// <summary>
    /// 上界局部的最近一次赋值。与 <see cref="TryFindInitializer"/> 不同，这里允许
    /// <c>get_Count</c>——那不是算术纯，但是循环上界的合法来源。
    /// </summary>
    private static bool TryFindBoundAssign(
        IReadOnlyList<StructuredStatement> preceding,
        int localId,
        out int index)
    {
        for (index = preceding.Count - 1; index >= 0; index--)
        {
            if (preceding[index] is StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local target
                    } assign
                }
                && target.Id == localId)
            {
                return IsPureBound(assign.Value);
            }

            if (UsesLocal(preceding[index], localId))
            {
                break;
            }
        }

        index = -1;
        return false;
    }

    private static bool TryFindInitializer(
        IReadOnlyList<StructuredStatement> preceding,
        int localId,
        out int index)
    {
        for (index = preceding.Count - 1; index >= 0; index--)
        {
            // 标签是别处的落点：初值挪过它，从那里进来就会多执行（或漏执行）一次初始化。
            if (preceding[index] is StructuredStatement.Label)
            {
                break;
            }

            if (preceding[index] is not StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local target
                    } assign
                })
            {
                if (UsesLocal(preceding[index], localId))
                {
                    break;
                }

                continue;
            }

            var between = preceding.Skip(index + 1).ToArray();
            if (target.Id == localId)
            {
                return IsPure(assign.Value) ? CanMoveDown(assign.Value, between) : between.Length == 0;
            }

            if (UsesLocal(preceding[index], localId))
            {
                break;
            }
        }

        index = -1;
        return false;
    }

    /// <summary>
    /// 初值表达式下移到循环头部是否仍读到同样的东西。纯算术只怕它读的局部在中间被改写；
    /// 读字段、取元素还怕中间有调用或存储改了内存，那种一律不动。
    /// </summary>
    private static bool CanMoveDown(
        SemanticExpression value,
        IReadOnlyList<StructuredStatement> between)
    {
        if (between.Count == 0)
        {
            return true;
        }

        if (Expressions(value).Any(item => item
                is SemanticExpression.Field
                or SemanticExpression.ArrayElement))
        {
            return false;
        }

        var read = Expressions(value)
            .OfType<SemanticExpression.Local>()
            .Select(local => local.Id)
            .ToHashSet();
        return read.Count == 0
            || !between.Any(statement => read.Any(id => Writes(statement, id)));
    }

    /// <summary>
    /// 语句会不会改写这个局部：整句赋值之外，for 的初值 / 步进、foreach / using / catch 的变量、按地址交给调用、值类型局部的字段写都算
    /// （<see cref="StructuredLocalWrites"/>）。以前只认整句赋值：<c>m = sign_extend(n); Fill(out n); if (n &lt; 1) return;</c> 里 m 照样被当成新 n 的拷贝，
    /// 内层已收成的 for 写它的计数也看不见。
    /// </summary>
    private static bool Writes(StructuredStatement statement, int localId) =>
        StructuredLocalWrites.Writes(statement, localId);

    private static IEnumerable<SemanticExpression> Expressions(SemanticExpression expression)
    {
        yield return expression;
        var children = expression switch
        {
            SemanticExpression.Binary binary =>
                (IEnumerable<SemanticExpression>)[binary.Left, binary.Right],
            SemanticExpression.Unary unary => [unary.Operand],
            SemanticExpression.Field { Receiver: { } receiver } => [receiver],
            SemanticExpression.ArrayElement element =>
                element.ExtraIndices.IsDefaultOrEmpty
                    ? (element.Second is { } trailing ? [element.Array, element.Index, trailing] : [element.Array, element.Index])
                    : (element.Second is { } trailing2 ? [element.Array, element.Index, trailing2, .. element.ExtraIndices] : [element.Array, element.Index, .. element.ExtraIndices]),
            SemanticExpression.Call call => call.Receiver is { } target
                ? [target, .. call.Arguments]
                : call.Arguments,
            SemanticExpression.RuntimeIntrinsic intrinsic => intrinsic.Arguments,
            SemanticExpression.NewObject created => created.Arguments,
            SemanticExpression.NewArray array => array.Lengths.Concat(array.Elements.IsDefault ? [] : array.Elements),
            _ => []
        };

        foreach (var child in children.SelectMany(Expressions))
        {
            yield return child;
        }
    }

    /// <summary>
    /// 步进：本变量与一个常量的加减。加法的两个操作数编译器摆成什么顺序都有，
    /// 只认 <c>i + 1</c> 会漏掉同样常见的 <c>1 + i</c>。
    /// </summary>
    private static bool IsInduction(SemanticStatement.Assign iterator, int localId)
    {
        if (Peel(iterator.Value) is not SemanticExpression.Binary
            {
                Operator: "+" or "-"
            } binary)
        {
            return false;
        }

        var left = Peel(binary.Left);
        var right = Peel(binary.Right);
        return binary.Operator == "+"
                && (left is SemanticExpression.Local added
                    && added.Id == localId
                    && right is SemanticExpression.Constant
                    || right is SemanticExpression.Local other
                    && other.Id == localId
                    && left is SemanticExpression.Constant)
            || binary.Operator == "-"
                && left is SemanticExpression.Local minuend
                && minuend.Id == localId
                && right is SemanticExpression.Constant;
    }

    private static bool IsUnitIncrement(SemanticStatement.Assign iterator, int localId)
    {
        if (Peel(iterator.Value) is not SemanticExpression.Binary { Operator: "+" } binary)
        {
            return false;
        }

        var left = Peel(binary.Left);
        var right = Peel(binary.Right);
        return left is SemanticExpression.Local added && added.Id == localId && IsInteger(right, 1)
            || right is SemanticExpression.Local other && other.Id == localId && IsInteger(left, 1);
    }

    private static bool ContainsBreak(IEnumerable<StructuredStatement> statements)
    {
        foreach (var statement in statements)
        {
            if (statement is StructuredStatement.Break)
            {
                return true;
            }

            if (statement is StructuredStatement.Block block
                && ContainsBreak(block.Statements)
                || statement is StructuredStatement.If conditional
                && (ContainsBreak(conditional.Then.Statements)
                    || conditional.Else is not null
                    && ContainsBreak(conditional.Else.Statements))
                || statement is StructuredStatement.Try guarded
                && (ContainsBreak(guarded.Body.Statements)
                    || guarded.AllCatches().Any(c => ContainsBreak(c.Body.Statements))
                    || guarded.EffectiveFinally is { } fin && ContainsBreak(fin.Statements))
                || statement is StructuredStatement.Using scope
                && ContainsBreak(scope.Body.Statements))
            {
                return true;
            }
        }

        return false;
    }

    /// <summary>
    /// 这条语句可能不落到下一句：goto / return / throw（含嵌在 if、块里的）。步进挪到它后面就可能执行不到。
    /// </summary>
    private static bool LeavesBody(StructuredStatement statement) =>
        statement switch
        {
            StructuredStatement.Goto => true,
            StructuredStatement.Semantic { Statement: SemanticStatement.Return or SemanticStatement.Throw } => true,
            StructuredStatement.Block block => block.Statements.Any(LeavesBody),
            StructuredStatement.If conditional =>
                conditional.Then.Statements.Any(LeavesBody)
                || conditional.Else is { } otherwise && otherwise.Statements.Any(LeavesBody),
            StructuredStatement.Switch selection =>
                selection.Cases.Any(item => item.Body.Statements.Any(LeavesBody)) || selection.Default.Statements.Any(LeavesBody),
            StructuredStatement.Using scope => scope.Body.Statements.Any(LeavesBody),
            StructuredStatement.Try region => region.AllBlocks().Any(b => b.Statements.Any(LeavesBody)),
            StructuredStatement.While or StructuredStatement.DoWhile or StructuredStatement.For or StructuredStatement.ForEach =>
                JumpsToAny(statement, AllLabelsTargeted(statement)),
            _ => false
        };

    /// <summary>循环里 goto 的目标（循环里跳出去的 goto 也会让步进执行不到）。</summary>
    private static HashSet<string> AllLabelsTargeted(StructuredStatement statement)
    {
        var labels = new HashSet<string>(StringComparer.Ordinal);
        void Visit(StructuredStatement item)
        {
            if (item is StructuredStatement.Goto jump)
            {
                labels.Add(jump.TargetLabel);
                return;
            }

            foreach (var child in StructuredBlocks.Children(item))
            {
                foreach (var inner in child.Statements)
                {
                    Visit(inner);
                }
            }
        }

        Visit(statement);
        return labels;
    }

    /// <summary>语句表末尾连续的那几个标签（循环紧前面的落点）。</summary>
    private static HashSet<string> HeadLabels(List<StructuredStatement> preceding)
    {
        var labels = new HashSet<string>(StringComparer.Ordinal);
        for (var index = preceding.Count - 1; index >= 0 && preceding[index] is StructuredStatement.Label label; index--)
        {
            labels.Add(label.Name);
        }

        return labels;
    }

    private static bool JumpsToAny(StructuredStatement statement, HashSet<string> labels) =>
        statement is StructuredStatement.Goto jump
            ? labels.Contains(jump.TargetLabel)
            : StructuredBlocks.Children(statement).Any(child => child.Statements.Any(item => JumpsToAny(item, labels)));

    private static bool ContainsContinue(IEnumerable<StructuredStatement> statements)
    {
        foreach (var statement in statements)
        {
            if (statement is StructuredStatement.Continue)
            {
                return true;
            }

            if (statement is StructuredStatement.Block block
                && ContainsContinue(block.Statements)
                || statement is StructuredStatement.If conditional
                && (ContainsContinue(conditional.Then.Statements)
                    || conditional.Else is not null
                    && ContainsContinue(conditional.Else.Statements))
                || statement is StructuredStatement.Switch selection
                && (selection.Cases.Any(item => ContainsContinue(item.Body.Statements))
                    || ContainsContinue(selection.Default.Statements))
                // try / catch / using 体里的 continue 同样作用于外面这层循环（finally / fault 里除外）。
                || statement is StructuredStatement.Try guarded
                && (ContainsContinue(guarded.Body.Statements)
                    || (!guarded.IsFault && guarded.AllCatches().Any(c => ContainsContinue(c.Body.Statements))))
                || statement is StructuredStatement.Using scope
                && ContainsContinue(scope.Body.Statements))
            {
                return true;
            }
        }

        return false;
    }

    private static bool HasArrayIndexUse(StructuredStatement statement, int localId) =>
        statement switch
        {
            StructuredStatement.Semantic { Statement: SemanticStatement.Assign assign } =>
                HasArrayIndexUse(assign.Target, localId)
                || HasArrayIndexUse(assign.Value, localId),
            StructuredStatement.Semantic { Statement: SemanticStatement.Expression expression } =>
                HasArrayIndexUse(expression.Value, localId),
            StructuredStatement.Semantic { Statement: SemanticStatement.StoreIntrinsic store } =>
                store.Arguments.Any(argument => HasArrayIndexUse(argument, localId)),
            StructuredStatement.Block block =>
                block.Statements.Any(child => HasArrayIndexUse(child, localId)),
            StructuredStatement.If conditional =>
                HasArrayIndexUse(conditional.Condition, localId)
                || conditional.Then.Statements.Any(child => HasArrayIndexUse(child, localId))
                || conditional.Else is not null
                && conditional.Else.Statements.Any(child => HasArrayIndexUse(child, localId)),
            StructuredStatement.While loop =>
                HasArrayIndexUse(loop.Condition, localId) || loop.Body.Statements.Any(child => HasArrayIndexUse(child, localId)),
            StructuredStatement.DoWhile loop =>
                HasArrayIndexUse(loop.Condition, localId) || loop.Body.Statements.Any(child => HasArrayIndexUse(child, localId)),
            StructuredStatement.For loop =>
                HasArrayIndexUse(loop.Initializer.Target, localId)
                || HasArrayIndexUse(loop.Initializer.Value, localId)
                || (!loop.ExtraInitializers.IsDefaultOrEmpty && loop.ExtraInitializers.Any(e => HasArrayIndexUse(e.Target, localId) || HasArrayIndexUse(e.Value, localId)))
                || HasArrayIndexUse(loop.Condition, localId)
                || HasArrayIndexUse(loop.Iterator.Target, localId)
                || HasArrayIndexUse(loop.Iterator.Value, localId)
                || (!loop.ExtraIterators.IsDefaultOrEmpty && loop.ExtraIterators.Any(e => HasArrayIndexUse(e.Target, localId) || HasArrayIndexUse(e.Value, localId)))
                || loop.Body.Statements.Any(child => HasArrayIndexUse(child, localId)),
            StructuredStatement.ForEach loop =>
                HasArrayIndexUse(loop.Collection, localId) || loop.Body.Statements.Any(child => HasArrayIndexUse(child, localId)),
            StructuredStatement.Using scope =>
                HasArrayIndexUse(scope.Initializer, localId) || scope.Body.Statements.Any(child => HasArrayIndexUse(child, localId)),
            StructuredStatement.Switch selection =>
                HasArrayIndexUse(selection.Selector, localId)
                || selection.Cases.Any(c => c.Matches.Any(m => HasArrayIndexUse(m, localId)) || c.Body.Statements.Any(child => HasArrayIndexUse(child, localId)))
                || selection.Default.Statements.Any(child => HasArrayIndexUse(child, localId)),
            StructuredStatement.Try guarded =>
                guarded.AllBlocks().Any(b => b.Statements.Any(child => HasArrayIndexUse(child, localId)))
                || guarded.AllCatches().Any(c => c.Filter is { } f && HasArrayIndexUse(f, localId)),
            _ => false
        };

    private static bool HasArrayIndexUse(SemanticExpression expression, int localId) =>
        expression switch
        {
            SemanticExpression.ArrayElement element =>
                UsesLocal(element.Index, localId)
                || element.Second is { } trailing && UsesLocal(trailing, localId)
                || (!element.ExtraIndices.IsDefaultOrEmpty && element.ExtraIndices.Any(extra => UsesLocal(extra, localId)))
                || HasArrayIndexUse(element.Array, localId),
            SemanticExpression.Field { Receiver: not null } field =>
                HasArrayIndexUse(field.Receiver, localId),
            SemanticExpression.Binary binary =>
                HasArrayIndexUse(binary.Left, localId) || HasArrayIndexUse(binary.Right, localId),
            SemanticExpression.Call call =>
                call.Receiver is not null && HasArrayIndexUse(call.Receiver, localId)
                || call.Arguments.Any(argument => HasArrayIndexUse(argument, localId)),
            SemanticExpression.RuntimeIntrinsic intrinsic =>
                intrinsic.Arguments.Any(argument => HasArrayIndexUse(argument, localId)),
            _ => false
        };

    private static bool HasNonArrayIndexUse(StructuredStatement statement, int localId) =>
        statement switch
        {
            StructuredStatement.Semantic { Statement: SemanticStatement.Assign assign } =>
                HasNonArrayIndexUse(assign.Target, localId, false)
                || HasNonArrayIndexUse(assign.Value, localId, false),
            StructuredStatement.Semantic { Statement: SemanticStatement.Expression expression } =>
                HasNonArrayIndexUse(expression.Value, localId, false),
            StructuredStatement.Semantic { Statement: SemanticStatement.StoreIntrinsic store } =>
                store.Arguments.Any(argument => HasNonArrayIndexUse(argument, localId, false)),
            StructuredStatement.Block block =>
                block.Statements.Any(child => HasNonArrayIndexUse(child, localId)),
            StructuredStatement.If conditional =>
                HasNonArrayIndexUse(conditional.Condition, localId, false)
                || conditional.Then.Statements.Any(child => HasNonArrayIndexUse(child, localId))
                || conditional.Else is not null
                && conditional.Else.Statements.Any(child => HasNonArrayIndexUse(child, localId)),
            StructuredStatement.While loop =>
                HasNonArrayIndexUse(loop.Condition, localId, false) || loop.Body.Statements.Any(child => HasNonArrayIndexUse(child, localId)),
            StructuredStatement.DoWhile loop =>
                HasNonArrayIndexUse(loop.Condition, localId, false) || loop.Body.Statements.Any(child => HasNonArrayIndexUse(child, localId)),
            StructuredStatement.For loop =>
                HasNonArrayIndexUse(loop.Initializer.Target, localId, false)
                || HasNonArrayIndexUse(loop.Initializer.Value, localId, false)
                || (!loop.ExtraInitializers.IsDefaultOrEmpty && loop.ExtraInitializers.Any(e => HasNonArrayIndexUse(e.Target, localId, false) || HasNonArrayIndexUse(e.Value, localId, false)))
                || HasNonArrayIndexUse(loop.Condition, localId, false)
                || HasNonArrayIndexUse(loop.Iterator.Target, localId, false)
                || HasNonArrayIndexUse(loop.Iterator.Value, localId, false)
                || (!loop.ExtraIterators.IsDefaultOrEmpty && loop.ExtraIterators.Any(e => HasNonArrayIndexUse(e.Target, localId, false) || HasNonArrayIndexUse(e.Value, localId, false)))
                || loop.Body.Statements.Any(child => HasNonArrayIndexUse(child, localId)),
            StructuredStatement.ForEach loop =>
                (loop.Item is { Id: var itemId } && itemId == localId)
                || HasNonArrayIndexUse(loop.Collection, localId, false)
                || loop.Body.Statements.Any(child => HasNonArrayIndexUse(child, localId)),
            StructuredStatement.Using scope =>
                scope.Resource.Id == localId
                || HasNonArrayIndexUse(scope.Initializer, localId, false)
                || scope.Body.Statements.Any(child => HasNonArrayIndexUse(child, localId)),
            StructuredStatement.Switch selection =>
                HasNonArrayIndexUse(selection.Selector, localId, false)
                || selection.Cases.Any(c => c.Matches.Any(m => HasNonArrayIndexUse(m, localId, false)) || c.Body.Statements.Any(child => HasNonArrayIndexUse(child, localId)))
                || selection.Default.Statements.Any(child => HasNonArrayIndexUse(child, localId)),
            StructuredStatement.Try guarded =>
                guarded.AllBlocks().Any(b => b.Statements.Any(child => HasNonArrayIndexUse(child, localId)))
                || (guarded.Exception is { Id: var exId } && exId == localId)
                || guarded.AllCatches().Any(c => (c.Exception is { Id: var cexId } && cexId == localId) || (c.Filter is { } f && HasNonArrayIndexUse(f, localId, false))),
            _ => UsesLocal(statement, localId)
        };

    private static bool HasNonArrayIndexUse(
        SemanticExpression expression,
        int localId,
        bool inIndex) =>
        expression switch
        {
            SemanticExpression.Local local => local.Id == localId && !inIndex,
            SemanticExpression.ArrayElement element =>
                HasNonArrayIndexUse(element.Array, localId, false)
                || HasNonArrayIndexUse(element.Index, localId, true)
                || element.Second is { } trailing && HasNonArrayIndexUse(trailing, localId, true)
                || (!element.ExtraIndices.IsDefaultOrEmpty && element.ExtraIndices.Any(extra => HasNonArrayIndexUse(extra, localId, true))),
            SemanticExpression.Binary binary =>
                HasNonArrayIndexUse(binary.Left, localId, inIndex)
                || HasNonArrayIndexUse(binary.Right, localId, inIndex),
            SemanticExpression.Unary unary =>
                HasNonArrayIndexUse(unary.Operand, localId, inIndex),
            SemanticExpression.Call call =>
                call.Receiver is not null && HasNonArrayIndexUse(call.Receiver, localId, false)
                || call.Arguments.Any(argument => HasNonArrayIndexUse(argument, localId, false)),
            SemanticExpression.Field { Receiver: not null } field =>
                HasNonArrayIndexUse(field.Receiver, localId, inIndex),
            SemanticExpression.RuntimeIntrinsic intrinsic =>
                intrinsic.Arguments.Any(argument =>
                    HasNonArrayIndexUse(argument, localId, inIndex)),
            SemanticExpression.NewObject created =>
                created.Arguments.Any(argument => HasNonArrayIndexUse(argument, localId, false)),
            SemanticExpression.NewArray array =>
                array.Lengths.Concat(array.Elements.IsDefault ? [] : array.Elements)
                    .Any(item => HasNonArrayIndexUse(item, localId, false)),
            _ => false
        };

    private static bool UsesLocal(SemanticExpression expression, int localId) =>
        SemanticExpressionWalk.All(expression).Any(node => node is SemanticExpression.Local local && local.Id == localId);

    private static bool UsesLocal(StructuredStatement statement, int localId) =>
        StructuredExpressionWalk.All(statement).Any(node => node is SemanticExpression.Local local && local.Id == localId);

    private static bool IsPure(SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.Constant => true,
            SemanticExpression.Parameter { Type: not TypeConstraint.ManagedByRef } => true,
            SemanticExpression.Local { Type: not TypeConstraint.ManagedByRef } => true,
            SemanticExpression.Binary { Operator: "/" or "%" or "/u" or "%u" or "div" or "rem" or "udiv" or "urem" or "sdiv" or "srem" or "div.un" or "rem.un" } binary =>
                binary.Operator is "/" or "%" or "div" or "rem"
                && binary.Type is TypeConstraint.Float
                && IsPure(binary.Left)
                && IsPure(binary.Right),
            SemanticExpression.Binary binary =>
                IsPure(binary.Left) && IsPure(binary.Right),
            SemanticExpression.Unary unary =>
                !SemanticAliasing.IsMutatingUnary(unary)
                && !SemanticAliasing.IsAddressTakenUnary(unary)
                && unary.Operator is not ("cast" or "unbox" or "unbox_any" or "box" or "deref" or "*" or "checked_cast")
                && IsPure(unary.Operand),
            SemanticExpression.RuntimeIntrinsic intrinsic =>
                (intrinsic.Name.StartsWith("arm64.", StringComparison.Ordinal)
                    || intrinsic.Name.StartsWith("ssa.", StringComparison.Ordinal))
                && intrinsic.Arguments.All(IsPure),
            // 读字段与取元素没有副作用，而且它们要挪去的地方（循环条件）与原位置在每轮里
            // 是同一个时刻，求值次数和顺序都不变。循环条件里的 `arr.Length` 正是这么来的，
            // 不放开这一条，几乎每个 foreach/for 都只能停在 `while (true) + if break`。
            SemanticExpression.Field field =>
                field.Receiver is null || IsPure(field.Receiver),
            SemanticExpression.ArrayElement element =>
                IsPure(element.Array)
                && IsPure(element.Index)
                && (element.Second is null || IsPure(element.Second))
                && (element.ExtraIndices.IsDefaultOrEmpty || element.ExtraIndices.All(IsPure)),
            _ => false
        };

    /// <summary>按替换表一直代到不再变（最多几轮：表里的项互相引用时不会无穷代下去）。</summary>
    private static SemanticExpression SubstituteDeep(SemanticExpression expression, IReadOnlyDictionary<int, SemanticExpression> map)
    {
        for (var round = 0; round < 4; round++)
        {
            var next = Substitute(expression, map);
            if (StructuralEquality.Equal(next, expression))
            {
                return next;
            }

            expression = next;
        }

        return expression;
    }

    internal static SemanticExpression Substitute(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> substitutions) =>
        SemanticExpressionMap.Map(expression, node =>
            node is SemanticExpression.Local local
            && substitutions.TryGetValue(local.Id, out var replacement)
                ? replacement
                : node);

    /// <summary>
    /// while / do-while 里的 continue 跳过体末的步进；改成 for 之后 continue 先走步进。每个 continue 之前（同一句表里、
    /// 中间的语句都不碰 i）都有一份同样的步进拷贝时——结构化器给 continue 抄的循环尾巴就是这样，寄存器搬运可能把它往前挪过
    /// 几句——删掉这些拷贝，for 的 continue 正好补上同一次步进。有 continue 前没有拷贝就不改。外面套着 try、
    /// 拷贝与 continue 之间有可能抛出的语句时也不改：catch / finally 会看到少加的那一次。内层循环的 continue 归它自己。
    /// </summary>
    private bool TryStripContinueSteps(
        IEnumerable<StructuredStatement> body,
        SemanticStatement.Assign step,
        int iteratorId,
        out List<StructuredStatement> stripped)
    {
        var complete = true;
        stripped = Strip(body, tryDepth);
        return complete;

        List<StructuredStatement> Strip(IEnumerable<StructuredStatement> statements, int currentTryDepth)
        {
            var output = new List<StructuredStatement>();
            foreach (var statement in statements)
            {
                if (statement is not StructuredStatement.Continue)
                {
                    output.Add(Nested(statement, currentTryDepth));
                    continue;
                }

                var at = output.Count - 1;
                var mayThrow = false;
                while (at >= 0
                    && output[at] is StructuredStatement.Semantic { Statement: SemanticStatement.Assign or SemanticStatement.Expression }
                    && !Mentions(output[at], iteratorId))
                {
                    mayThrow |= !IsRegisterOnly(output[at]);
                    at--;
                }

                if (at >= 0 && IsStepCopy(output[at], step) && !(mayThrow && currentTryDepth > 0))
                {
                    output.RemoveAt(at);
                }
                else
                {
                    complete = false;
                }

                output.Add(statement);
            }

            return output;
        }

        StructuredStatement Nested(StructuredStatement statement, int currentTryDepth) =>
            statement switch
            {
                StructuredStatement.Block block => StructuredStatementFactory.Block(Strip(block.Statements, currentTryDepth)),
                StructuredStatement.If conditional => conditional with
                {
                    Then = StructuredStatementFactory.Block(Strip(conditional.Then.Statements, currentTryDepth)),
                    Else = conditional.Else is { } otherwise ? StructuredStatementFactory.Block(Strip(otherwise.Statements, currentTryDepth)) : null
                },
                StructuredStatement.Switch selection => selection with
                {
                    Cases = [.. selection.Cases.Select(item => item with { Body = StructuredStatementFactory.Block(Strip(item.Body.Statements, currentTryDepth)) })],
                    Default = StructuredStatementFactory.Block(Strip(selection.Default.Statements, currentTryDepth))
                },
                StructuredStatement.Try guarded => guarded with
                {
                    Body = StructuredStatementFactory.Block(Strip(guarded.Body.Statements, currentTryDepth + 1)),
                    Handler = guarded.IsFinally || guarded.IsFault
                        ? guarded.Handler
                        : StructuredStatementFactory.Block(Strip(guarded.Handler.Statements, currentTryDepth)),
                    Catches = guarded.Catches.IsDefault
                        ? guarded.Catches
                        : guarded.Catches.Select(c => c with { Body = StructuredStatementFactory.Block(Strip(c.Body.Statements, currentTryDepth)) }).ToImmutableArray()
                },
                StructuredStatement.Using scope => scope with { Body = StructuredStatementFactory.Block(Strip(scope.Body.Statements, currentTryDepth + 1)) },
                _ => statement
            };
    }

    /// <summary>与步进同一句（目标、值结构相同）。</summary>
    private static bool IsStepCopy(StructuredStatement statement, SemanticStatement.Assign step) =>
        statement is StructuredStatement.Semantic { Statement: SemanticStatement.Assign copy }
        && StructuralEquality.Equal(copy.Target, step.Target)
        && StructuralEquality.Equal(copy.Value, step.Value);

    private static bool Mentions(StructuredStatement statement, int localId) =>
        StructuredExpressionWalk.All(statement).Any(expression => expression is SemanticExpression.Local local && local.Id == localId);

    /// <summary>只在寄存器上算（常量、非 byref 局部、形参与它们的运算，整数除法与可抛出强转除外）：不读写内存、不调用，不会抛出。</summary>
    private static bool IsRegisterOnly(StructuredStatement statement) =>
        statement is StructuredStatement.Semantic { Statement: SemanticStatement.Assign or SemanticStatement.Expression }
        && StructuredExpressionWalk.All(statement).All(expression => expression switch
        {
            SemanticExpression.Constant => true,
            SemanticExpression.Local { Type: not TypeConstraint.ManagedByRef } => true,
            SemanticExpression.Parameter { Type: not TypeConstraint.ManagedByRef } => true,
            SemanticExpression.Binary { Operator: "/" or "%" or "/u" or "%u" or "div" or "rem" or "udiv" or "urem" or "sdiv" or "srem" or "div.un" or "rem.un" } div =>
                div.Operator is "/" or "%" or "div" or "rem" && div.Type is TypeConstraint.Float,
            SemanticExpression.Binary => true,
            SemanticExpression.Unary unary =>
                !SemanticAliasing.IsMutatingUnary(unary)
                && !SemanticAliasing.IsAddressTakenUnary(unary)
                && unary.Operator is not ("cast" or "unbox" or "unbox_any" or "box" or "deref" or "*" or "checked_cast"),
            _ => false
        });

    /// <summary>
    /// 初值代进条件之后两侧都是整数常量、比较为真：<c>for (i = 0; i &lt; 10; i++)</c> 改自 do-while 时首轮必跑。
    /// </summary>
    private static bool EntryHolds(StructuredStatement.For loop)
    {
        if (loop.Initializer is not { Target: SemanticExpression.Local iterator, Value: SemanticExpression.Constant initial })
        {
            return false;
        }

        var atEntry = Peel(Substitute(loop.Condition, new Dictionary<int, SemanticExpression> { [iterator.Id] = initial }));
        if (atEntry is not SemanticExpression.Binary { Left: var left, Right: var right } compare
            || Peel(left) is not SemanticExpression.Constant { Value: { } leftValue }
            || Peel(right) is not SemanticExpression.Constant { Value: { } rightValue }
            || !TryInteger(leftValue, out var a)
            || !TryInteger(rightValue, out var b))
        {
            return false;
        }

        return compare.Operator switch
        {
            "<" => a < b,
            "<=" => a <= b,
            ">" => a > b,
            ">=" => a >= b,
            "==" => a == b,
            "!=" => a != b,
            _ => false
        };
    }

    /// <summary>
    /// 首轮条件（初值代进 for 条件）被循环入口处已知成立的事实蕴含。事实有两处来源：外面 if 的守卫（else 臂取反），
    /// 和同一块里循环之前的早退 <c>if (c) { …; return; }</c> 的反面；合取式的每一项单独算一条，之后被改写了读的局部的不算。
    /// 比较都化成「上界 ≥ 常数」：同一个上界、事实给的常数不小于首轮要的常数（<c>n &gt; 5</c> 蕴含 <c>0 &lt; n</c>）。
    /// LLVM 旋转 for 时只在证得出首轮成立才去掉守卫，那份证明就落在这些事实里；源码真是 do-while、首轮可能不成立时证不出，保持 do-while。
    /// </summary>
    /// <summary>
    /// 先按原来的办法证；不成、守卫链上又有带调用的守卫时，越过它再证一遍，只用与堆无关的事实与代换
    /// （NativeAdsBehaviour：<c>array = new Vector3[4]; GetWorldCorners(array); if (mode() == 2 || mode() == 1) { i = 0; do … while (i &lt; array.Length); }</c>——
    /// 守卫里的调用改不了局部，新建数组的长度也不会变）。
    /// </summary>
    private static bool FactsProveEntry(EntryGuard? guard, IReadOnlyList<StructuredStatement> before, StructuredStatement.For loop) =>
        FactsProveEntry(guard, before, loop, acrossCalls: false)
        || HasCallingGuard(guard) && FactsProveEntry(guard, before, loop, acrossCalls: true);

    private static bool HasCallingGuard(EntryGuard? guard)
    {
        if (guard is not null
            && !IsPure(guard.Condition)
            && UnwrapNot(guard.Condition) is SemanticExpression.Call immediateCall
            && !Semantics.KnownPureCalls.CannotThrow(immediateCall)
            && !IsPureBound(immediateCall))
        {
            return false;
        }

        for (var current = guard; current is not null; current = current.Outer)
        {
            if (!IsPure(current.Condition))
            {
                return !WritesLocalsByReference(current.Condition);
            }
        }

        return false;

        static SemanticExpression UnwrapNot(SemanticExpression expression) =>
            expression is SemanticExpression.Unary { Operator: "!", Operand: var inner }
                ? UnwrapNot(inner)
                : expression;
    }

    /// <summary>
    /// 条件里的调用经 ref / out 实参能写局部：那就不能越过它。签名不明的调用，实参里有局部就当它可能是 out。
    /// </summary>
    private static bool WritesLocalsByReference(SemanticExpression condition) =>
        SemanticExpressionWalk.All(condition).Any(node => node is SemanticExpression.Call { ParameterTypes: var types } call
            && (types.IsDefaultOrEmpty
                ? call.Arguments.Any(argument => argument is SemanticExpression.Local)
                : types.Any(type => type is TypeConstraint.ManagedByRef)));

    /// <summary>
    /// 与堆无关：只读局部、形参、常量、新建数组，以及局部 / 形参 / 新建数组上的数组长度（数组长度不会变）与它们的运算。
    /// 越过带调用的守卫之后，事实与代换只能用这种——别的读可能已被那次调用改掉。
    /// </summary>
    private static bool HeapFree(SemanticExpression expression) =>
        SemanticExpressionWalk.All(expression).All(node => node switch
        {
            SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Constant
                or SemanticExpression.Binary or SemanticExpression.Unary or SemanticExpression.NewArray => true,
            SemanticExpression.Field { Key.Name: "Length", Receiver: SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.NewArray } length =>
                length.Key.DeclaringType is { Namespace: "System", Name: "Array" } || ManagedArrayType.RankOf(length.Key.DeclaringType.Name) >= 1,
            SemanticExpression.RuntimeIntrinsic intrinsic =>
                intrinsic.Name.StartsWith("arm64.", StringComparison.Ordinal) || intrinsic.Name.StartsWith("ssa.", StringComparison.Ordinal),
            SemanticExpression.Call call when Semantics.KnownPureCalls.CannotThrow(call) =>
                call.Arguments.All(HeapFree),
            _ => false
        });

    private static bool FactsProveEntry(EntryGuard? guard, IReadOnlyList<StructuredStatement> before, StructuredStatement.For loop, bool acrossCalls)
    {
        if (loop.Initializer is not { Target: SemanticExpression.Local iterator, Value: SemanticExpression.Constant initial })
        {
            return false;
        }

        // 循环前的直线：外层守卫之前的语句、……、这层守卫之前的语句、循环前这一块里的语句；守卫条件是纯的（不写局部）才往外接
        // （RFFade：`count = list.Count; if (count != 0) { …; if (count >= 1) { i = 0; do … while (i < list.Count); } }`，定义在两层守卫之外）。
        // 每层守卫在它之后那段直线上没被改写时是事实，直线上的退出 if 同样。事实与循环之间有标签：别的路径可以从那里汇进来，事实就不一定成立。
        var straight = new List<StructuredStatement>(before);
        var facts = new List<SemanticExpression>();
        for (var current = guard; current is not null; current = current.Outer)
        {
            if (!WrittenAfter(current.Condition, straight, 0) && !straight.Any(HasLabel))
            {
                facts.AddRange(Conjuncts(current.Condition));
            }

            if (!IsPure(current.Condition))
            {
                if (!acrossCalls || WritesLocalsByReference(current.Condition))
                {
                    break;
                }

                // 守卫条件本身也在这条直线上求值：作为一句表达式插进去，后面「中间有没有调用」的检查才看得见它。
                straight.Insert(0, new StructuredStatement.Semantic(new SemanticStatement.Expression(current.Condition, current.Condition.Evidence), current.Condition.Evidence));
            }

            straight.InsertRange(0, current.Preceding);
        }

        for (var index = 0; index < straight.Count; index++)
        {
            if (straight[index] is StructuredStatement.If { Else: null } exit
                && StructuredContinuation.EndsWithTransfer(exit.Then)
                && StructuredStatementFactory.Negate(exit.Condition) is var holds
                && !WrittenAfter(holds, straight, index + 1)
                && !straight.Skip(index + 1).Any(HasLabel))
            {
                facts.AddRange(Conjuncts(holds));
            }
        }

        // 等式事实 `l == E`（LanguageSourceData：`if (count != mTerms.Count) return false; if (count < 1) return true;`）：别的事实里的 l 换成 E 也成立。
        foreach (var equality in facts.OfType<SemanticExpression.Binary>().Where(fact => fact.Operator == "==").ToList())
        {
            var (local, value) = (Peel(equality.Left), Peel(equality.Right)) switch
            {
                (SemanticExpression.Local left, var right) when IsPureBound(right) && !ReadsLocal(right, left.Id) => (left, right),
                (var left, SemanticExpression.Local right) when IsPureBound(left) && !ReadsLocal(left, right.Id) => (right, left),
                _ => ((SemanticExpression.Local?)null, (SemanticExpression?)null)
            };
            if (local is not null && value is not null)
            {
                var substitution = new Dictionary<int, SemanticExpression> { [local.Id] = value };
                facts.AddRange(facts
                    .Where(fact => !ReferenceEquals(fact, equality) && ReadsLocal(fact, local.Id))
                    .Select(fact => Substitute(fact, substitution))
                    .ToList());
            }
        }
        // 符号位掩码事实：`((v & signMask) == 0)` ⇒ `v >= 0`、`((v & signMask) != 0)` ⇒ `v < 0`。
        foreach (var rawFact in facts.ToList())
        {
            if (TrySignMaskBound(rawFact) is { } maskBound)
            {
                facts.Add(maskBound);
            }
        }

        // `x >= 0` 与 `x != 0` 并存时推得 `x >= 1`（供 `zero_extend(x) != iter` 验证首轮 `0 < x`）。
        foreach (var neq in facts.OfType<SemanticExpression.Binary>().Where(b => b.Operator == "!=").ToList())
        {
            var nonZeroExpr = Peel(neq.Left) is SemanticExpression.Constant lc && IsInteger(lc, 0)
                ? Peel(neq.Right)
                : Peel(neq.Right) is SemanticExpression.Constant rc && IsInteger(rc, 0)
                    ? Peel(neq.Left)
                    : null;
            if (nonZeroExpr is not null
                && nonZeroExpr.Type is TypeConstraint.Integer { Signedness: Signedness.Signed } intType
                && facts.Any(f => f is SemanticExpression.Binary { Operator: ">=" } ge
                    && StructuralEquality.Equal(Peel(ge.Left), nonZeroExpr)
                    && Peel(ge.Right) is SemanticExpression.Constant zeroConst
                    && IsInteger(zeroConst, 0)))
            {
                facts.Add(new SemanticExpression.Binary(
                    ">=",
                    nonZeroExpr,
                    new SemanticExpression.Constant(1, intType, neq.Evidence),
                    new TypeConstraint.Integer(1, Signedness.Unsigned, neq.Evidence),
                    neq.Evidence));
            }
        }

        if (acrossCalls)
        {
            facts.RemoveAll(fact => !HeapFree(fact));
        }

        var map = new Dictionary<int, SemanticExpression>();
        CollectBoundSubstitutions(map, straight);
        if (acrossCalls)
        {
            foreach (var heap in map.Where(pair => !HeapFree(pair.Value)).Select(pair => pair.Key).ToList())
            {
                map.Remove(heap);
            }
        }

        map[iterator.Id] = initial;
        // 只用循环前这一块里的定义代的替换表（见下）。
        var sameBlock = new Dictionary<int, SemanticExpression>();
        CollectBoundSubstitutions(sameBlock, before);
        sameBlock[iterator.Id] = initial;
        foreach (var fact in facts)
        {
            // `i != n` 出口在事实 `c0 < n` 之下就是 `i < n`（<see cref="NotEqualExitAsLess"/>）。
            var condition = NotEqualExitAsLess(fact, loop, iterator.Id) ?? loop.Condition;
            if (TryAsBoundAtLeast(ForwardStores(Substitute(condition, map), straight), out var needed, out var neededAtLeast)
                && Implies(Substitute(fact, map), needed, neededAtLeast))
            {
                return true;
            }

            // 替换只走一层：条件的上界是守卫所测局部的加宽拷贝（MenuShop.RefreshShop：`x8 = arr.Length; if (x8 >= 1) { i = 0; x10 = sign_extend(x8);
            // do … while (i < x10); }`，循环比较是 64 位的）时，条件代成 `0 < sign_extend(x8)`，事实却被代成 `arr.Length >= 1`，对不上。
            // 事实读的局部在循环前这一块里没被写过时，只用这一块里的定义代条件：那些定义读到的正是事实里的那个值，事实原样比。
            if (!WrittenAfter(fact, before, 0)
                && TryAsBoundAtLeast(ForwardStores(Substitute(condition, sameBlock), straight), out var nearer, out var nearerAtLeast)
                && Implies(fact, nearer, nearerAtLeast))
            {
                return true;
            }

            // 两边各代一层会停在不同深度（BombManager.BombsNonUsedCount：`x8 = arr.Length; if (x8 < 1) return 0; i = 0; x10 = sign_extend(x8);
            // do … while (i < x10)`——条件代成 `0 < sign_extend(x8)`，事实却代成 `arr.Length >= 1`；x8 的定义在守卫之前，上面那条用不上）。
            // 替换表里每一项到循环入口都还成立（之后既不重写目标、也不重写它读的局部），代到底两边说的是同一个东西。
            if (TryAsBoundAtLeast(ForwardStores(SubstituteDeep(condition, map), straight), out var deep, out var deepAtLeast)
                && Implies(SubstituteDeep(fact, map), deep, deepAtLeast))
            {
                return true;
            }
        }

        // 首轮条件要算一步才看得出（`(0 - n) + 4 != 4` 在 n >= 1 之下、`0 < Math.Max(1, n)`）：事实给的上下界上做区间运算。
        // 条件读的局部若在循环前由一句顶层赋值定下、之后它和它读的局部都没再被写，代进它的值。定义可以在外层守卫之前
        // （TrackTerrain：`num = Math.Max(1, …); if (num != int.MaxValue) { i = 0; do { …; i++; } while (i != num + 1); }`）——
        // 守卫条件不写局部时，守卫之前的语句接着里面的语句算一条直线；中间有标签的不算（别的路径可以从那里汇进来）。
        var entry = ForwardStores(Substitute(loop.Condition, map), straight);
        var values = new Dictionary<int, SemanticExpression>();
        foreach (var local in SemanticExpressionWalk.All(entry).OfType<SemanticExpression.Local>().Select(item => item.Id).Distinct())
        {
            var at = -1;
            for (var index = straight.Count - 1; index >= 0; index--)
            {
                if (Writes(straight[index], local))
                {
                    at = index;
                    break;
                }
            }

            if (at >= 0
                && straight[at] is StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local, Value: var value } }
                && (!acrossCalls || HeapFree(value))
                && !WrittenAfter(value, straight, at + 1)
                && (at >= straight.Count - before.Count || !straight.Skip(at + 1).Any(HasLabel)))
            {
                values[local] = value;
            }
        }

        // 代进来的值里还有局部（`n = Math.Max(arr.Length, 0)` 的 arr）：事实套过同一张替换表，这里也套一遍，两边才说同一个东西。
        var substitutedFacts = facts.Select(fact => Substitute(fact, map)).ToList();
        var goal = Substitute(Substitute(entry, values), map);
        // 有符号 32 位值一旦被证明非负，`zero_extend(inner)` 与 `sign_extend(inner)` 数值完全相等。
        goal = SemanticExpressionMap.Map(goal, node =>
        {
            if (node is SemanticExpression.Unary { Operator: "zero_extend", Operand: var inner } zext
                && inner.Type is TypeConstraint.Integer { Width: < 64 and > 1, Signedness: Signedness.Signed }
                && IntegerIntervals.Proves(
                    new SemanticExpression.Binary(
                        ">=",
                        inner,
                        new SemanticExpression.Constant(0, inner.Type, inner.Evidence),
                        new TypeConstraint.Integer(1, Signedness.Unsigned, inner.Evidence),
                        inner.Evidence),
                    substitutedFacts))
            {
                var targetWidth = zext.Type is TypeConstraint.Integer { Width: > 0 and var w } ? w : 64;
                return zext with
                {
                    Operator = "sign_extend",
                    Type = new TypeConstraint.Integer(targetWidth, Signedness.Signed, zext.Evidence)
                };
            }

            return node;
        });
        return IntegerIntervals.Proves(goal, substitutedFacts);

        static SemanticExpression? TrySignMaskBound(SemanticExpression fact)
        {
            if (fact is not SemanticExpression.Binary { Operator: "==" or "!=" } compare)
            {
                return null;
            }

            SemanticExpression? maskedExpr = null;
            if (IsInteger(compare.Right, 0))
            {
                maskedExpr = compare.Left;
            }
            else if (IsInteger(compare.Left, 0))
            {
                maskedExpr = compare.Right;
            }

            if (maskedExpr is not SemanticExpression.Binary { Operator: "&" } bitAnd)
            {
                return null;
            }

            var (operand, maskExpr) = bitAnd.Right is SemanticExpression.Constant
                ? (bitAnd.Left, bitAnd.Right)
                : (bitAnd.Right, bitAnd.Left);
            if (maskExpr is not SemanticExpression.Constant { Value: { } maskRaw }
                || !Semantics.SemanticConstants.TryInt64(maskExpr, out var mask))
            {
                return null;
            }

            operand = Peel(operand);
            if (operand.Type is not TypeConstraint.Integer { Width: var width and >= 2 and <= 64, Signedness: not Signedness.Unsigned })
            {
                return null;
            }

            var matchesSignBit = width == 64
                ? mask == long.MinValue
                : unchecked((ulong)mask) == 1UL << (width - 1) || mask == -(1L << (width - 1));
            if (!matchesSignBit)
            {
                return null;
            }

            return new SemanticExpression.Binary(
                compare.Operator == "==" ? ">=" : "<",
                operand,
                new SemanticExpression.Constant(0, operand.Type, fact.Evidence),
                new TypeConstraint.Integer(1, Signedness.Unsigned, fact.Evidence),
                fact.Evidence);
        }

        static bool ReadsLocal(SemanticExpression expression, int id) =>
            SemanticExpressionWalk.All(expression).Any(node => node is SemanticExpression.Local { Id: var read } && read == id);

        static IEnumerable<SemanticExpression> Conjuncts(SemanticExpression expression) =>
            expression is SemanticExpression.Binary { Operator: "&&" } both
                ? Conjuncts(both.Left).Concat(Conjuncts(both.Right))
                : [expression];

        // 事实给的「同一个上界 ≥ 常数」不比首轮要的小。
        static bool Implies(SemanticExpression fact, SemanticExpression needed, long neededAtLeast) =>
            TryAsBoundAtLeast(fact, out var known, out var knownAtLeast)
            && knownAtLeast >= neededAtLeast
            && (SameBound(known, needed) || SameCountLike(known, needed));

        // 条件读的字段在前面这条直线上被存过（BombGen：`this.count = n; if (n >= 1) { i = 0; do … while (i < this.count); }`，
        // 守卫测的是存进去之前的那个寄存器值）：存之后到循环入口只有不调用、不写同名字段、不写存进去的值所读局部的赋值，中间没有标签时，
        // 入口处字段就是存进去的值。
        static SemanticExpression ForwardStores(SemanticExpression entry, IReadOnlyList<StructuredStatement> straight) =>
            SemanticExpressionRewrite.Expression(entry, node =>
            {
                if (node is not SemanticExpression.Field field)
                {
                    return node;
                }

                for (var index = straight.Count - 1; index >= 0; index--)
                {
                    if (straight[index] is StructuredStatement.Semantic
                        {
                            Statement: SemanticStatement.Assign { Target: SemanticExpression.Field stored, Value: var value }
                        }
                        && StructuralEquality.Equal(stored, field))
                    {
                        var after = straight.Skip(index + 1).ToList();
                        return IsPure(value)
                            && after.All(statement => statement is StructuredStatement.Semantic
                            {
                                Statement: SemanticStatement.Assign { Target: var target, Value: var assigned }
                            }
                                && IsPure(assigned)
                                && (target is SemanticExpression.Local || target is SemanticExpression.Field other && !Model.FieldKey.TokenCompatibleEquals(other.Key, field.Key)))
                            && !WrittenAfter(value, after, 0)
                            && (field.Receiver is null || !WrittenAfter(field.Receiver, after, 0))
                            ? value
                            : node;
                    }

                    // 中间不是简单赋值（调用、控制流、标签）：之前的存储看不清，不往前找。
                    if (straight[index] is not StructuredStatement.Semantic { Statement: SemanticStatement.Assign })
                    {
                        return node;
                    }
                }

                return node;
            });

        // 事实读的局部或形参在 statements[from..] 里又被写过：到循环入口时它说的已经不是现在的值。
        static bool WrittenAfter(SemanticExpression fact, IReadOnlyList<StructuredStatement> statements, int from)
        {
            var readLocals = SemanticExpressionWalk.All(fact).OfType<SemanticExpression.Local>().Select(local => local.Id).ToHashSet();
            var readParams = SemanticExpressionWalk.All(fact).OfType<SemanticExpression.Parameter>().Select(param => param.Index).ToHashSet();
            return statements.Skip(from).Any(statement =>
                readLocals.Any(id => Writes(statement, id))
                || readParams.Any(idx => WritesParameter(statement, idx)));
        }
    }

    private static bool WritesParameter(StructuredStatement statement, int parameterIndex) =>
        StructuredLocalWrites.Writes(statement, expr => expr is SemanticExpression.Parameter p && p.Index == parameterIndex);
}
