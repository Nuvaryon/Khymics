using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// LLVM 改写过的循环计数器写回一个计数器，后面的 do-while / for 识别才认得。循环旋转、LFTR、LSR 留下的都是同一件事的不同写法：
/// 每圈各走一个常数步长的几个局部（归纳变量）彼此是仿射关系，源码只有一个。这里按仿射式算，不按外形：
/// <list type="bullet">
/// <item><b>头部步进</b>：<c>i = -1; while (true) { i++; if (i &gt;= n) break; B }</c> 是 <c>for (i = 0; i &lt; n; i++) B</c>。continue 回到循环头就是走步进，
/// 两种写法每一步都一样。计数器只用来数圈（<c>c = 6; while (true) { c--; if (c == 0) break; B }</c>）时写成从 0 往上数。</item>
/// <item><b>第二计数器</b>：<c>j = n; i = 0; do { B(i); i++; j--; } while (j != 0)</c>。j 只在自己的步进和条件里出现、循环后不活，
/// 条件求值时两者都走了 k 步：j = j0 + b·k，i = i0 + a·k，<c>j op J</c> 就是 <c>i op' i0 + a(J - j0)/b</c>（除得尽才算）。
/// j0 读的东西循环里可能变时（读字段、循环里有存储）不代入，j 留作提到循环外的上界，那次读的就是那一次。</item>
/// <item><b>下一值拷贝</b>：<c>do { t = i - 3; B; i++; } while (t &lt; n)</c>，t 只是某个时刻 i 的仿射式，读 t 换成同一时刻的 i。
/// 写回的 <c>t = i + 1; …; i = t;</c> 先化成 <c>i = i + 1</c>。</item>
/// <item><b>条件前的纯读</b>：<c>do { B; m = this.count; i++; } while (i &lt; m)</c>，m 只给条件用、从读到条件之间没有存储和调用：读挪进条件。</item>
/// <item><b>Max 上界</b>：i 从 c 起往上走，每次测试时 i ≥ c，<c>i &lt; Max(c, n)</c> 恒等于 <c>i &lt; n</c>（SCEV 算出来的圈数）。</item>
/// </list>
/// 不看名字、类型或方法。循环里有标签 / goto（别处带着别的值跳进来）或 lambda 读写这些局部时不动。
/// </summary>
public sealed partial class StructuredLoopCounterPass(
    bool subscriptOffsetsOnly = false,
    bool includeLockstepCopies = false) : IStructuredResugaringPass
{
    public StructuredStatement.Block Rewrite(StructuredStatement.Block body, StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        var captured = CollectCapturedLocals(body, context);
        var handlerLocals = HandlerLocals(body);
        if (subscriptOffsetsOnly)
        {
            return SinkMidBodyInductionStepsAndWriteBackOffsets(body, context, captured, handlerLocals);
        }

        // 异常处理块里提到的局部：调用抛出时它们的值要是机器码那一刻的（步进下沉不碰它们）。
        body = new Rewriter(
            new StructuredLiveness(body),
            captured,
            StructuredExpressionWalk.CountLocals(body),
            handlerLocals,
            includeLockstepCopies).Block(body);
        return SinkMidBodyInductionStepsAndWriteBackOffsets(body, context, captured, HandlerLocals(body));
    }

    private static HashSet<int> HandlerLocals(StructuredStatement.Block body)
    {
        var found = new HashSet<int>();
        void Walk(StructuredStatement current)
        {
            if (current is StructuredStatement.Try guarded)
            {
                foreach (var expr in new[] { guarded.Exception }
                    .Concat(guarded.AllCatches().SelectMany(c => new[] { (SemanticExpression?)c.Exception, c.Filter }))
                    .Where(e => e is not null))
                {
                    foreach (var local in SemanticExpressionWalk.All(expr!).OfType<SemanticExpression.Local>())
                    {
                        found.Add(local.Id);
                    }
                }

                foreach (var handlerBlock in guarded.AllCatches().Select(c => c.Body)
                    .Append(guarded.Handler)
                    .Concat(guarded.EffectiveFinally is { } fin ? [fin] : Array.Empty<StructuredStatement.Block>()))
                {
                    foreach (var local in StructuredExpressionWalk.All(handlerBlock).OfType<SemanticExpression.Local>())
                    {
                        found.Add(local.Id);
                    }
                }
            }

            if (current is StructuredStatement.Block block)
            {
                foreach (var item in block.Statements)
                {
                    Walk(item);
                }

                return;
            }

            foreach (var child in StructuredBlocks.Children(current))
            {
                Walk(child);
            }
        }

        Walk(body);
        return found;
    }

    /// <summary>每圈在循环体顶层走一次的局部：<c>x = x + Step</c>，体里别处不写它。</summary>
    private readonly record struct Counter(SemanticExpression.Local Local, long Step, int Index);

    private sealed partial class Rewriter(
        StructuredLiveness liveness,
        IReadOnlySet<int> captured,
        IReadOnlyDictionary<int, int> counts,
        IReadOnlySet<int> inHandlers,
        bool includeLockstepCopies)
    {
        private const int Rounds = 8;

        /// <summary>循环改写挪到循环之后的语句：循环只从条件离开时，那一刻读到的值和循环后再算一次相同。</summary>
        private readonly List<StructuredStatement> _after = [];

        public StructuredStatement.Block Block(StructuredStatement.Block block)
        {
            var output = new List<StructuredStatement>(block.Statements.Length);
            var changed = false;
            foreach (var statement in block.Statements)
            {
                var nested = Nested(statement);
                _after.Clear();
                var current = Loop(nested, statement, output);
                changed |= !ReferenceEquals(current, statement);
                output.Add(current);
                output.AddRange(_after);
                changed |= _after.Count > 0;
            }

            return changed || output.Count != block.Statements.Length ? block with { Statements = [.. output] } : block;
        }

        private StructuredStatement Nested(StructuredStatement statement) =>
            StructuredRewrite.MapBlocks(statement, Block);

        private StructuredStatement Loop(StructuredStatement current, StructuredStatement original, List<StructuredStatement> output)
        {
            for (var round = 0; round < Rounds; round++)
            {
                StructuredStatement? next = current switch
                {
                    StructuredStatement.While { Condition: SemanticExpression.Constant { Value: true } } head => RedundantRestore(head)
                        ?? MergeInductionCopy(head, original, output)
                        ?? RewritePairedByteOffsetInduction(head, original, output)
                        ?? RewriteLockstepCopyCounter(head, original, output)
                        ?? SinkStep(head)
                        ?? HeadStep(head, original, output)
                        ?? TwoTrip(head, original, output),
                    StructuredStatement.While loop => RedundantRestore(loop)
                        ?? MergeInductionCopy(loop, original, output)
                        ?? RewritePairedByteOffsetInduction(loop, original, output)
                        ?? RewriteLockstepCopyCounter(loop, original, output)
                        ?? SinkStep(loop)
                        ?? SecondCounter(loop, loop.Condition, loop.Body, original, output)
                        ?? ScaledCounter(loop, original, output),
                    StructuredStatement.DoWhile loop => RedundantRestore(loop)
                        ?? MergeInductionCopy(loop, original, output)
                        ?? RewritePairedByteOffsetInduction(loop, original, output)
                        ?? RewriteLockstepCopyCounter(loop, original, output)
                        ?? SinkStep(loop)
                        ?? CopyBack(loop)
                        ?? NextValue(loop, original)
                        ?? ConditionRead(loop, original)
                        ?? SecondCounter(loop, loop.Condition, loop.Body, original, output),
                    StructuredStatement.For loop => MaxBound(loop, output)
                        ?? RewritePairedByteOffsetInduction(loop, original, output)
                        ?? RewriteLockstepCopyCounter(loop, original, output)
                        ?? ForSecondCounter(loop, original, output),
                    _ => null
                };
                if (next is null)
                {
                    break;
                }

                current = next;
            }

            return current;
        }

        /// <summary>离开循环之后还读得到这个局部：落出循环之后，或者循环里 goto 去的标签处。</summary>
        internal bool LiveOnExit(StructuredStatement original, int id) =>
            liveness.LiveAfter(original, id)
            || Gotos(StructuredEntryTestedDoWhilePass.Children(original)).Any(jump => liveness.LiveAtLabel(jump.TargetLabel, id));

        /// <summary>循环只从条件离开（return 不算，局部在那条路上没人读）。</summary>
        private static bool LeavesOnlyByCondition(IEnumerable<StructuredStatement> statements) =>
            !HasOwnBreak(statements) && !Gotos(statements).Any();

        /// <summary>头部步进：循环体以「步进 + 出口」开头，步进挪到 for 的迭代位，初值先走一步。</summary>
        private StructuredStatement? HeadStep(StructuredStatement.While loop, StructuredStatement original, List<StructuredStatement> output)
        {
            var statements = loop.Body.Statements;
            if (statements is not [StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local counter } step }, ..]
                || captured.Contains(counter.Id)
                || !IsInteger(counter)
                || StepOf(step.Value, counter.Id) is not { } delta)
            {
                return null;
            }

            // 步进和出口之间可以夹着条件要用的纯读（<c>i++; n = list.Count; if (i &gt;= n) break;</c>）：读挪进条件，循环后要用时再读一次。
            var testAt = 1;
            while (testAt < statements.Length
                && statements[testAt] is StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local, Value: var read } }
                && IsPureRead(read))
            {
                testAt++;
            }

            if (testAt >= statements.Length
                || statements[testAt] is not StructuredStatement.If { Else: null, Then.Statements: [StructuredStatement.Break] } exit)
            {
                return null;
            }

            var rest = statements.Skip(testAt + 1).ToList();
            if (HasLabels(rest)
                || rest.Any(statement => StructuredLocalWrites.Writes(statement, counter.Id))
                || (testAt > 1 && HasSideEffects(exit.Condition))
                || LastWrite(output, counter.Id) is not var (index, initial)
                || Affine.Of(initial) is not { } start
                || !start.IsConstant && index != output.Count - 1)
            {
                return null;
            }

            var test = exit.Condition;
            var after = new List<StructuredStatement>();
            for (var position = testAt - 1; position >= 1; position--)
            {
                var intervening = StructuredStatementFactory.Block(statements.Skip(position + 1).Take(testAt - position - 1).ToList());
                var interveningWrites = StructuredEntryTestedDoWhilePass.WritesOf(intervening);
                if (statements[position] is not StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local copy, Value: var value } }
                    || captured.Contains(copy.Id)
                    || rest.Any(statement => StructuredLiveness.Mentions(statement, copy.Id))
                    || LiveOnExit(original, copy.Id) && !LeavesOnlyByCondition(rest)
                    || !InUnconditionalSingleRead(test, copy.Id)
                    || (HasMemoryRead(value) && (interveningWrites.Memory || SemanticExpressionWalk.All(value).OfType<SemanticExpression.Local>().Any(l => interveningWrites.Locals.Contains(l.Id)))))
                {
                    return null;
                }

                test = SemanticExpressionMap.Map(test, node => node is SemanticExpression.Local { Id: var id } && id == copy.Id ? value : node);
                if (LiveOnExit(original, copy.Id))
                {
                    after.Insert(0, statements[position]);
                }
            }

            if (start.Plus(Affine.Constant(delta)) is not { } rawFirst)
            {
                return null;
            }

            _after.AddRange(after);
            exit = exit with { Condition = test };

            var evidence = loop.Evidence;
            var first = rawFirst.WrappedTo(counter.Type);
            var body = loop.Body with { Statements = [.. rest] };
            output.RemoveAt(index);
            // 计数器只用来数圈：从 0 往上数（源码的 for (int i = 0; i < 5; i++)，LSR 才把它倒过来）。
            if (delta == -1
                && counter.Type is not TypeConstraint.Integer { Signedness: Signedness.Unsigned }
                && first.IsConstant
                && first.Offset > 0
                && exit.Condition is SemanticExpression.Binary { Operator: "==" or "<=" } zero
                && Peel(zero.Left) is SemanticExpression.Local { Id: var tested }
                && tested == counter.Id
                && SemanticConstants.TryInt64(zero.Right, out var floor)
                && floor == 0
                && !rest.Any(statement => StructuredLiveness.Mentions(statement, counter.Id))
                && !LiveOnExit(original, counter.Id))
            {
                return new StructuredStatement.For(
                    step with { Value = new SemanticExpression.Constant(0L, counter.Type, evidence) },
                    new SemanticExpression.Binary("<", counter, new SemanticExpression.Constant(first.Offset, counter.Type, evidence), zero.Type, evidence),
                    step with { Value = new SemanticExpression.Binary("+", counter, new SemanticExpression.Constant(1L, counter.Type, evidence), counter.Type, evidence) },
                    body,
                    evidence);
            }

            return new StructuredStatement.For(
                step with { Value = first.Build(counter.Type, evidence) },
                StructuredStatementFactory.Negate(exit.Condition),
                step,
                body,
                evidence);
        }

        /// <summary>
        /// 两趟的计数循环：LLVM 把只取 c、c+1 两个值的计数器换成「是不是第一趟」的布尔标志
        /// （<c>f = true; i = 0; while (true) { B; if (!f) break; f = false; i = 1; }</c>，g2 Car.SpawnRocketVisuals / GetRocketMountTargets、
        /// bdg ByteUtil 的 <c>for (int i = 0; i &lt; 2; i++)</c>）。B 不写 f、i，没有本循环的 break / continue / 标签；f 只在初值、测试、回边三处出现；
        /// 循环后 i 不活（for 走完是 c+2，原来停在 c+1）。写回 <c>for (i = c; i &lt; c + 2; i++) B</c>，f 的初值随之去掉。
        /// </summary>
        private StructuredStatement? TwoTrip(StructuredStatement.While loop, StructuredStatement original, List<StructuredStatement> output)
        {
            // 回边也可能还是 `if (f) { 回边; continue; } else break;` 的形（体尾的 continue 还没收）。
            var (body, flag, latchA, latchB) = loop.Body.Statements switch
            {
                [.. var head, StructuredStatement.If { Else: null, Then.Statements: [StructuredStatement.Break] } exit, var a, var b]
                    when FirstPass(exit.Condition) is { } tested => (head, tested, a, b),
                [.. var head, StructuredStatement.If { Condition: SemanticExpression.Local tested, Then.Statements: [var a, var b, StructuredStatement.Continue], Else.Statements: [StructuredStatement.Break] }] =>
                    (head, tested, a, b),
                _ => ((ImmutableArray<StructuredStatement>)[], (SemanticExpression.Local?)null, (StructuredStatement?)null, (StructuredStatement?)null)
            };
            if (flag is null
                || latchA is null
                || latchB is null
                || captured.Contains(flag.Id)
                || Latch(latchA, latchB, flag.Id) is not var (counter, second)
                || captured.Contains(counter.Id)
                || !IsInteger(counter)
                || HasOwnBreak(body)
                || HasOwnContinue(body)
                || HasLabels(body)
                || body.Any(statement => StructuredLocalWrites.Writes(statement, flag.Id) || StructuredLocalWrites.Writes(statement, counter.Id) || StructuredLiveness.Mentions(statement, flag.Id))
                || LiveOnExit(original, counter.Id)
                || LiveOnExit(original, flag.Id)
                || counts.GetValueOrDefault(flag.Id) != 3
                || LastWrite(output, flag.Id) is not var (flagIndex, flagStart)
                || !IsTrue(flagStart)
                || LastWrite(output, counter.Id) is not var (counterIndex, counterStart)
                || !SemanticConstants.TryInt64(counterStart, out var from)
                || second != from + 1)
            {
                return null;
            }

            var evidence = loop.Evidence;
            var init = output[counterIndex];
            output.RemoveAt(Math.Max(flagIndex, counterIndex));
            output.RemoveAt(Math.Min(flagIndex, counterIndex));
            var initializer = init is StructuredStatement.Semantic { Statement: SemanticStatement.Assign assign } ? assign : new SemanticStatement.Assign(counter, counterStart, evidence);
            return new StructuredStatement.For(
                initializer,
                new SemanticExpression.Binary("<", counter, new SemanticExpression.Constant(from + 2, counter.Type, evidence), new TypeConstraint.Integer(1, Signedness.Unsigned, evidence), evidence),
                new SemanticStatement.Assign(counter, new SemanticExpression.Binary("+", counter, new SemanticExpression.Constant(1L, counter.Type, evidence), counter.Type, evidence), evidence),
                loop.Body with { Statements = [.. body] },
                evidence);

            static SemanticExpression.Local? FirstPass(SemanticExpression condition) =>
                condition switch
                {
                    SemanticExpression.Unary { Operator: "!", Operand: SemanticExpression.Local local } => local,
                    SemanticExpression.Binary { Operator: "==", Left: SemanticExpression.Local local, Right: var zero } when IsFalse(zero) => local,
                    _ => null
                };

            static (SemanticExpression.Local Counter, long Second)? Latch(StructuredStatement a, StructuredStatement b, int flagId)
            {
                foreach (var (cleared, stepped) in new[] { (a, b), (b, a) })
                {
                    if (cleared is StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var id }, Value: var off } }
                        && id == flagId
                        && IsFalse(off)
                        && stepped is StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local counter, Value: var next } }
                        && counter.Id != flagId
                        && SemanticConstants.TryInt64(next, out var value))
                    {
                        return (counter, value);
                    }
                }

                return null;
            }

            static bool IsFalse(SemanticExpression value) =>
                value is SemanticExpression.Constant { Value: false } || SemanticConstants.TryInt64(value, out var bits) && bits == 0;

            static bool IsTrue(SemanticExpression value) =>
                value is SemanticExpression.Constant { Value: true } || SemanticConstants.TryInt64(value, out var bits) && bits == 1;
        }

        /// <summary>第二计数器：条件里的 j 换成同一时刻的 i。</summary>
        private StructuredStatement? SecondCounter(
            StructuredStatement loop,
            SemanticExpression condition,
            StructuredStatement.Block body,
            StructuredStatement original,
            List<StructuredStatement> output)
        {
            if (condition is not SemanticExpression.Binary { Operator: "!=" or "<" or "<=" or ">" or ">=" } test
                || HasLabels(body.Statements)
                || HasOwnContinue(body.Statements))
            {
                return null;
            }

            var counters = Counters(body);
            if (counters.Count < 2)
            {
                return null;
            }

            foreach (var (side, bound, op) in new[] { (test.Left, test.Right, test.Operator), (test.Right, test.Left, Flip(test.Operator)) })
            {
                if (Peel(side) is not SemanticExpression.Local tested
                    || !counters.TryGetValue(tested.Id, out var second)
                    || Mentions(bound, tested.Id)
                    || body.Statements.Where((_, position) => position != second.Index).Any(statement => StructuredLiveness.Mentions(statement, tested.Id))
                    || LiveOnExit(original, tested.Id)
                    || Affine.Of(bound) is not { } limit
                    || LastWrite(output, tested.Id) is not var (secondIndex, secondStart))
                {
                    continue;
                }

                foreach (var first in counters.Values
                    .Where(counter => counter.Local.Id != tested.Id)
                    .OrderBy(counter => counter.Step == long.MinValue ? ulong.MaxValue : (ulong)Math.Abs(counter.Step)))
                {
                    if (second.Step == 1
                        && tested.Type is TypeConstraint.Integer { Width: 32, Signedness: not Signedness.Unsigned }
                        && first.Local.Type is TypeConstraint.Integer { Width: 64 }
                        && (first.Step == long.MinValue || Math.Abs(first.Step) > 1))
                    {
                        continue;
                    }

                    if (Mentions(bound, first.Local.Id)
                        || Mentions(secondStart, first.Local.Id)
                        || LastWrite(output, first.Local.Id) is not var (firstIndex, firstStart)
                        || Affine.Of(firstStart) is not { } from
                        || !Stable(from, output, firstIndex, loop))
                    {
                        continue;
                    }

                    // j0 读的东西到循环结束都不变：代入；否则 j 留作循环外读好的上界。
                    var inlined = Affine.Of(secondStart) is { } value && Stable(value, output, secondIndex, loop);
                    var origin = inlined ? Affine.Of(secondStart)! : Affine.Atom(tested);
                    if (limit.Minus(origin)?.Times(first.Step)?.DividedBy(second.Step) is not { } steps
                        || from.Plus(steps) is not { } newBound
                        || !FitsCounterBound(first.Local.Type, newBound))
                    {
                        continue;
                    }

                    var relation = second.Step < 0 ? Flip(op) : op;
                    relation = first.Step < 0 ? Flip(relation) : relation;
                    var rewritten = test with
                    {
                        Operator = relation,
                        Left = first.Local,
                        Right = newBound.Build(first.Local.Type, test.Evidence)
                    };
                    var kept = body with { Statements = body.Statements.RemoveAt(second.Index) };
                    if (inlined)
                    {
                        output.RemoveAt(secondIndex);
                        RemoveDeclaration(output, tested.Id);
                    }

                    return loop switch
                    {
                        StructuredStatement.DoWhile doWhile => doWhile with { Condition = rewritten, Body = kept },
                        StructuredStatement.While whileLoop => whileLoop with { Condition = rewritten, Body = kept },
                        _ => null
                    };
                }
            }

            return null;
        }

        /// <summary>
        /// 第二计数器已经被收成 for 的计数器：<c>i = 1; for (j = n - 1; j &gt; 0; j--) { B(i); i++; }</c>，j 只在循环头里。
        /// 换成 i 当 for 的计数器：<c>for (i = 1; i &lt; n; i++) B(i)</c>。
        /// </summary>
        private StructuredStatement? ForSecondCounter(StructuredStatement.For loop, StructuredStatement original, List<StructuredStatement> output)
        {
            if (loop.Initializer is not { Target: SemanticExpression.Local tested, Value: var start }
                || StepOf(loop.Iterator.Value, tested.Id) is not { } step
                || captured.Contains(tested.Id)
                || StructuredLiveness.Mentions(loop.Body, tested.Id)
                || LiveOnExit(original, tested.Id))
            {
                return null;
            }

            // 把初值摊回块里、步进放回循环体末尾，就是 while 形的第二计数器；只有换得成才算数。
            var extended = new List<StructuredStatement>(output) { new StructuredStatement.Semantic(loop.Initializer, loop.Evidence) };
            var body = loop.Body with { Statements = loop.Body.Statements.Add(new StructuredStatement.Semantic(loop.Iterator, loop.Evidence)) };
            if (SecondCounter(new StructuredStatement.While(loop.Condition, body, loop.Evidence), loop.Condition, body, original, extended)
                is not StructuredStatement.While { Condition: SemanticExpression.Binary { Left: SemanticExpression.Local first } condition, Body: var kept })
            {
                return null;
            }

            // 新计数器的步进从体里提到 for 的迭代位，初值也提上来。
            var position = kept.Statements.IndexOf(kept.Statements.FirstOrDefault(statement =>
                statement is StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var id }, Value: var value } }
                && id == first.Id
                && StepOf(value, first.Id) is not null)!);
            if (position < 0
                || position != kept.Statements.Length - 1
                || kept.Statements[position] is not StructuredStatement.Semantic { Statement: SemanticStatement.Assign iterator }
                || LastWrite(extended, first.Id) is not var (index, initial)
                || extended[index] is not StructuredStatement.Semantic { Statement: SemanticStatement.Assign initializer })
            {
                return null;
            }

            extended.RemoveAt(index);
            output.Clear();
            output.AddRange(extended);
            // j 的初值没有代入时它还留作上界：留在块里。
            return new StructuredStatement.For(
                initializer,
                condition,
                iterator,
                kept with { Statements = kept.Statements.RemoveAt(position) },
                loop.Evidence);
        }

        /// <summary>
        /// <c>t = x + d; …; x = t + s;</c>：写回的就是一次步进 <c>x = x + (d + s)</c>（中间没有别的写 x、t）。d、s 都可以是 0：
        /// 先写好下一值再抄回（<c>t = i + 1; …; i = t;</c>），或者先在循环顶抄一份、步进经那份写（<c>t = i; …; i = t + 1;</c>，
        /// bdg DynamicTail.Update 的 1 起计数器：<c>num2 = num; …; num = num2 + 1; while (num2 + 1 &lt; tailPoints)</c>）。
        /// </summary>
        private StructuredStatement.DoWhile? CopyBack(StructuredStatement.DoWhile loop)
        {
            var statements = loop.Body.Statements;
            for (var index = 0; index < statements.Length; index++)
            {
                if (statements[index] is not StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local counter, Value: var value } assign } semantic
                    || !IsInteger(counter)
                    || CopyPlus(value) is not ({ } copy, var tail)
                    || copy.Id == counter.Id
                    || captured.Contains(counter.Id)
                    || captured.Contains(copy.Id))
                {
                    continue;
                }

                for (var earlier = index - 1; earlier >= 0; earlier--)
                {
                    if (statements[earlier] is StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var id }, Value: var next } }
                        && id == copy.Id
                        && (Peel(next) is SemanticExpression.Local { Id: var same } && same == counter.Id ? 0L : StepOf(next, counter.Id)) is { } head
                        && head + tail is var delta and not 0
                        && !statements.Where((_, position) => position != index).Any(statement => StructuredLocalWrites.Writes(statement, counter.Id)))
                    {
                        var stepped = assign with
                        {
                            Value = new SemanticExpression.Binary(
                                "+",
                                counter,
                                new SemanticExpression.Constant(delta, counter.Type, assign.Evidence),
                                counter.Type,
                                assign.Evidence)
                        };
                        return loop with { Body = loop.Body with { Statements = statements.SetItem(index, semantic with { Statement = stepped }) } };
                    }

                    if (StructuredLocalWrites.Writes(statements[earlier], copy.Id))
                    {
                        break;
                    }
                }
            }

            return null;
        }

        /// <summary>
        /// 值不变的重赋：循环体顶层 <c>t = x + d; …; x = x + c; …; x = t + s;</c>，d + s = c，中间别处不写 x、t——最后一句写的正是 x 此刻的值，删掉。
        /// 迭代器恢复点上把提升字段读回局部常留下这一句（g2 StaticShadowMap.BakeRoutine：<c>int num = index; …; index++; …; yield return null; index = num + 1;</c>），
        /// x 有了两处写，计数器认不出，循环收不成 <c>while (index &lt; tileCenters.Count)</c>。循环里有标签（别处带着别的值跳进来）时不动。
        /// </summary>
        private StructuredStatement? RedundantRestore(StructuredStatement loop)
        {
            var body = loop switch
            {
                StructuredStatement.While whileLoop => whileLoop.Body,
                StructuredStatement.DoWhile doLoop => doLoop.Body,
                _ => null
            };
            if (body is null || HasLabels(body.Statements))
            {
                return null;
            }

            var statements = body.Statements;
            for (var index = 1; index < statements.Length; index++)
            {
                if (statements[index] is not StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value } }
                    || !IsInteger(target)
                    || captured.Contains(target.Id)
                    || CopyPlus(value) is not ({ } copy, var plus)
                    || copy.Id == target.Id
                    || captured.Contains(copy.Id))
                {
                    continue;
                }

                long? step = null;
                for (var earlier = index - 1; earlier >= 0; earlier--)
                {
                    var statement = statements[earlier];
                    if (statement is StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var copied }, Value: var source } }
                        && copied == copy.Id)
                    {
                        // t 的定义：t = x + d（d 可为 0）。
                        var head = Peel(source) is SemanticExpression.Local { Id: var same } && same == target.Id ? 0L : StepOf(source, target.Id);
                        // 中间没有步进时 x 没变（c = 0）：`t = x; …; x = t;` 同样是原值。
                        if (head is { } d && d + plus == (step ?? 0))
                        {
                            return loop switch
                            {
                                StructuredStatement.While whileLoop => whileLoop with { Body = body with { Statements = statements.RemoveAt(index) } },
                                StructuredStatement.DoWhile doLoop => doLoop with { Body = body with { Statements = statements.RemoveAt(index) } },
                                _ => null
                            };
                        }

                        break;
                    }

                    if (StructuredLocalWrites.Writes(statement, copy.Id))
                    {
                        break;
                    }

                    if (StructuredLocalWrites.Writes(statement, target.Id))
                    {
                        // 中间只许有一次顶层步进 x = x + c。
                        if (step is not null
                            || statement is not StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var stepped }, Value: var next } }
                            || stepped != target.Id
                            || StepOf(next, target.Id) is not { } amount)
                        {
                            break;
                        }

                        step = amount;
                    }
                }
            }

            return null;
        }

        /// <summary>
        /// 步进下沉：循环体顶层 <c>t = x; …; x = x + c; S…; F(t)</c>，S、F 不提到 x、不写 t、没有跳转（break / continue / return / goto / throw），
        /// t 只在循环体里、在这句之后被提到：步进挪到 F 之后，F 里读的 t 就是那一刻的 x（中间 x 没变），t 没人读了这句拷贝一并删掉。
        /// clang 把计数器的步进排在一串与它无关的调用前面（g2 StaticShadowMap.BakeRoutine：
        /// <c>int index2 = index; …; index++; …（相机、命令缓冲）…; _tiles[index2] = new Tile { … };</c>，源码是 <c>_tiles[index] = …; index++;</c>）。
        /// x 在异常处理块里被提到时不动：调用抛出时它的值要是步进之后的。循环里有标签时不动。
        /// </summary>
        private StructuredStatement? SinkStep(StructuredStatement loop)
        {
            var body = loop switch
            {
                StructuredStatement.While whileLoop => whileLoop.Body,
                StructuredStatement.DoWhile doLoop => doLoop.Body,
                _ => null
            };
            if (body is null || HasLabels(body.Statements))
            {
                return null;
            }

            var statements = body.Statements;
            var inBody = StructuredExpressionWalk.CountLocals(body);
            for (var position = 0; position < statements.Length; position++)
            {
                if (statements[position] is not StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local copy, Value: var value } }
                    || Peel(value) is not SemanticExpression.Local counter
                    || copy.Id == counter.Id
                    || !IsInteger(counter)
                    || captured.Contains(copy.Id)
                    || captured.Contains(counter.Id)
                    || inHandlers.Contains(counter.Id)
                    // t 只在循环体里被提到，而且是在这句之后。
                    || counts.GetValueOrDefault(copy.Id) != inBody.GetValueOrDefault(copy.Id)
                    || statements.Take(position).Any(statement => StructuredLiveness.Mentions(statement, copy.Id)))
                {
                    continue;
                }

                int? step = null;
                for (var index = position + 1; index < statements.Length; index++)
                {
                    if (StructuredLocalWrites.Writes(statements[index], copy.Id))
                    {
                        break;
                    }

                    if (StructuredLocalWrites.Writes(statements[index], counter.Id))
                    {
                        if (statements[index] is StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var stepped }, Value: var next } }
                            && stepped == counter.Id
                            && StepOf(next, counter.Id) is not null)
                        {
                            step = index;
                        }

                        break;
                    }
                }

                if (step is not { } at)
                {
                    continue;
                }

                var last = -1;
                for (var index = at + 1; index < statements.Length; index++)
                {
                    if (StructuredLiveness.Mentions(statements[index], copy.Id))
                    {
                        last = index;
                    }
                }

                if (last < 0
                    || statements[(at + 1)..(last + 1)].Any(statement =>
                        StructuredLiveness.Mentions(statement, counter.Id)
                        || StructuredLocalWrites.Writes(statement, copy.Id)
                        || ContainsExit(statement)))
                {
                    continue;
                }

                StructuredStatement Replace(StructuredStatement statement) =>
                    StructuredExpressionMap.Map(statement, node => node is SemanticExpression.Local { Id: var id } && id == copy.Id ? counter : node);
                var rebuilt = new List<StructuredStatement>(statements.Length);
                for (var index = 0; index < statements.Length; index++)
                {
                    if (index == at)
                    {
                        continue;
                    }

                    rebuilt.Add(index > at && index <= last ? Replace(statements[index]) : statements[index]);
                    if (index == last)
                    {
                        rebuilt.Add(statements[at]);
                    }
                }

                // 拷贝在步进之前也可能被读（`index2` 只在步进之后用时整句就没用了）。拷贝在步进之前，下标没变。
                if (!rebuilt.Where((_, index) => index != position).Any(item => StructuredLiveness.Mentions(item, copy.Id)))
                {
                    rebuilt.RemoveAt(position);
                }

                var newBody = body with { Statements = [.. rebuilt] };
                return loop switch
                {
                    StructuredStatement.While whileLoop => whileLoop with { Body = newBody },
                    StructuredStatement.DoWhile doLoop => doLoop with { Body = newBody },
                    _ => null
                };
            }

            return null;
        }

        private static bool ContainsExit(StructuredStatement statement) =>
            statement switch
            {
                StructuredStatement.Break or StructuredStatement.Continue or StructuredStatement.Goto => true,
                StructuredStatement.Semantic { Statement: SemanticStatement.Return or SemanticStatement.Throw } => true,
                StructuredStatement.Block block => block.Statements.Any(ContainsExit),
                _ => StructuredBlocks.Children(statement).Any(ContainsExit)
            };

        /// <summary><c>t</c> / <c>t + s</c> / <c>t - s</c> / <c>s + t</c>（可带位宽转换）：t 与 s。</summary>
        private static (SemanticExpression.Local Copy, long Plus)? CopyPlus(SemanticExpression value)
        {
            if (Peel(value) is SemanticExpression.Local bare)
            {
                return (bare, 0);
            }

            if (Peel(value) is SemanticExpression.Binary { Operator: "+" or "-" } step)
            {
                if (Peel(step.Left) is SemanticExpression.Local left && StepOf(value, left.Id) is { } plus)
                {
                    return (left, plus);
                }

                if (step.Operator == "+" && Peel(step.Right) is SemanticExpression.Local right && StepOf(value, right.Id) is { } added)
                {
                    return (right, added);
                }
            }

            return null;
        }

        /// <summary>下一值拷贝：<c>t = x + d</c> 之后读 t 都换成同一时刻的 x。</summary>
        private StructuredStatement.DoWhile? NextValue(StructuredStatement.DoWhile loop, StructuredStatement original)
        {
            if (HasLabels(loop.Body.Statements) || HasOwnContinue(loop.Body.Statements))
            {
                return null;
            }

            var statements = loop.Body.Statements;
            var counters = Counters(loop.Body);
            for (var position = 0; position < statements.Length; position++)
            {
                if (statements[position] is not StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local copy, Value: var value } }
                    || !IsInteger(copy)
                    || captured.Contains(copy.Id)
                    || counters.ContainsKey(copy.Id)
                    || Affine.Of(value) is not { Terms: [{ Atom: SemanticExpression.Local atom, Scale: 1 }], Offset: var offset }
                    || !counters.TryGetValue(atom.Id, out var counter)
                    || LiveOnExit(original, copy.Id) && !LeavesOnlyByCondition(statements)
                    || statements.Where((_, other) => other != position).Any(statement => StructuredLocalWrites.Writes(statement, copy.Id))
                    || statements.Take(position).Any(statement => StructuredLiveness.Mentions(statement, copy.Id))
                    || !Mentions(loop.Condition, copy.Id))
                {
                    continue;
                }

                var shiftedInt128 = (Int128)offset - (Int128)counter.Step;
                if (position < counter.Index && (shiftedInt128 < long.MinValue || shiftedInt128 > long.MaxValue))
                {
                    continue;
                }

                var shiftedBias = position < counter.Index ? (long)shiftedInt128 : offset;
                SemanticExpression Read(long bias) =>
                    (Affine.Atom(counter.Local).Plus(Affine.Constant(bias)) ?? Affine.Atom(counter.Local)).Build(copy.Type, copy.Evidence);
                SemanticExpression Replace(SemanticExpression expression, long bias) =>
                    SemanticExpressionMap.Map(expression, node => node is SemanticExpression.Local { Id: var id } && id == copy.Id ? Read(bias) : node);

                var kept = ImmutableArray.CreateBuilder<StructuredStatement>(statements.Length - 1);
                for (var index = 0; index < statements.Length; index++)
                {
                    if (index == position)
                    {
                        continue;
                    }

                    // 这一句时 x 比取值时多走了一步没有。
                    var bias = position < counter.Index && index > counter.Index ? shiftedBias : offset;
                    kept.Add(index > position
                        ? StructuredExpressionMap.Map(statements[index], node => node is SemanticExpression.Local { Id: var id } && id == copy.Id ? Read(bias) : node)
                        : statements[index]);
                }

                var bias2 = shiftedBias;
                if (LiveOnExit(original, copy.Id))
                {
                    _after.Add(statements[position] is StructuredStatement.Semantic { Statement: SemanticStatement.Assign assign } semantic
                        ? semantic with { Statement = assign with { Value = Read(bias2) } }
                        : statements[position]);
                }

                return loop with
                {
                    Body = loop.Body with { Statements = kept.ToImmutable() },
                    Condition = Replace(loop.Condition, bias2)
                };
            }

            return null;
        }

        /// <summary>条件前的纯读：只给条件用的局部，读挪进条件（读到条件之间没有存储和调用）。</summary>
        private StructuredStatement.DoWhile? ConditionRead(StructuredStatement.DoWhile loop, StructuredStatement original)
        {
            var statements = loop.Body.Statements;
            for (var position = statements.Length - 1; position >= 0; position--)
            {
                if (statements[position] is not StructuredStatement.Semantic { Statement: var semantic })
                {
                    return null;
                }

                if (semantic is SemanticStatement.Assign { Target: SemanticExpression.Local copy, Value: var value }
                    && !captured.Contains(copy.Id)
                    && IsPureRead(value)
                    && Mentions(loop.Condition, copy.Id)
                    && !Mentions(value, copy.Id)
                    && (!LiveOnExit(original, copy.Id) || LeavesOnlyByCondition(statements))
                    && !statements.Where((_, other) => other != position).Any(statement => StructuredLiveness.Mentions(statement, copy.Id))
                    && !SemanticExpressionWalk.All(value).OfType<SemanticExpression.Local>().Any(read => statements.Skip(position + 1).Any(statement => StructuredLocalWrites.Writes(statement, read.Id))))
                {
                    if (LiveOnExit(original, copy.Id))
                    {
                        _after.Add(statements[position]);
                    }

                    return loop with
                    {
                        Body = loop.Body with { Statements = statements.RemoveAt(position) },
                        Condition = SemanticExpressionMap.Map(loop.Condition, node => node is SemanticExpression.Local { Id: var id } && id == copy.Id ? value : node)
                    };
                }

                // 往回走只跨过局部算术：存储和调用之后的读不能挪到它们前面（这里是挪到后面，存储改的值挪后读到的不一样）。
                if (semantic is not SemanticStatement.Assign { Target: SemanticExpression.Local, Value: var local } || !IsLocalArithmetic(local))
                {
                    return null;
                }
            }

            return null;
        }

        /// <summary>
        /// Max 上界：测试时 i ≥ c，<c>i &lt; Max(c, n)</c> 就是 <c>i &lt; n</c>；步长是 1 时 <c>i != Max(c, n)</c> 也是（SCEV 算出来的 LFTR 上界）。
        /// 上界提到循环外时那个局部改存 n，还只读一次。
        /// </summary>
        private StructuredStatement? MaxBound(StructuredStatement.For loop, List<StructuredStatement> output)
        {
            if (loop.Initializer is not { Target: SemanticExpression.Local counter, Value: var start }
                || StepOf(loop.Iterator.Value, counter.Id) is not { } step
                || step <= 0
                || loop.Condition is not SemanticExpression.Binary { Operator: "<" or "!=" } test
                || test.Operator == "!=" && step != 1
                || StructuredLocalWrites.Writes(loop.Body, counter.Id))
            {
                return null;
            }

            SemanticExpression bound;
            if (Peel(test.Left) is SemanticExpression.Local { Id: var left } && left == counter.Id)
            {
                bound = test.Right;
            }
            else if (test.Operator == "!=" && Peel(test.Right) is SemanticExpression.Local { Id: var right } && right == counter.Id)
            {
                bound = test.Left;
            }
            else
            {
                return null;
            }

            if (Tail(bound, start) is { } direct)
            {
                return loop with { Condition = test with { Operator = "<", Left = counter, Right = direct } };
            }

            if (Peel(bound) is SemanticExpression.Local kept
                && counts.GetValueOrDefault(kept.Id) == 2
                && !captured.Contains(kept.Id)
                && LastWrite(output, kept.Id) is var (index, value)
                && Tail(value, start) is { } tail
                && output[index] is StructuredStatement.Semantic { Statement: SemanticStatement.Assign assign } semantic)
            {
                output[index] = semantic with { Statement = assign with { Value = tail } };
                return loop with { Condition = test with { Operator = "<", Left = counter, Right = kept } };
            }

            return null;

            static SemanticExpression? Tail(SemanticExpression expression, SemanticExpression floor)
            {
                if (Peel(expression) is not SemanticExpression.Call
                    {
                        Receiver: null,
                        DisplayName: "Max" or "max",
                        Arguments: [var left, var right],
                        Method.DeclaringType.Name: "Math" or "Mathf"
                    } maxCall
                    || maxCall.Type is TypeConstraint.Float or TypeConstraint.Integer { Signedness: Signedness.Unsigned }
                    || left.Type is TypeConstraint.Float or TypeConstraint.Integer { Signedness: Signedness.Unsigned }
                    || right.Type is TypeConstraint.Float or TypeConstraint.Integer { Signedness: Signedness.Unsigned })
                {
                    return null;
                }

                return AtMost(left, floor) ? right : AtMost(right, floor) ? left : null;
            }

            static bool AtMost(SemanticExpression value, SemanticExpression floor) =>
                SemanticConstants.TryInt64(value, out var a) && SemanticConstants.TryInt64(floor, out var b)
                    ? a <= b
                    : StructuralEquality.Equal(Peel(value), Peel(floor));
        }

        /// <summary>
        /// 块里最近一次提到这个局部的就是整颗赋值时给出它的位置和值（提到的是别的、或者隔着标签都不算）。
        /// </summary>
        private static (int Index, SemanticExpression Value)? LastWrite(List<StructuredStatement> output, int id)
        {
            for (var index = output.Count - 1; index >= 0; index--)
            {
                var statement = output[index];
                if (statement is StructuredStatement.Label)
                {
                    return null;
                }

                if (!StructuredLiveness.Mentions(statement, id))
                {
                    continue;
                }

                return statement is StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var target }, Value: var value } }
                    && target == id
                    && !Mentions(value, id)
                    && !IsPlaceholder(value)
                        ? (index, value)
                        : null;
            }

            return null;
        }

        /// <summary>赋值挪走之后剩下的声明占位（<c>int j;</c>）。别处还提到它时留着。</summary>
        private static void RemoveDeclaration(List<StructuredStatement> output, int id)
        {
            for (var index = output.Count - 1; index >= 0; index--)
            {
                if (!StructuredLiveness.Mentions(output[index], id))
                {
                    continue;
                }

                if (output[index] is StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var target }, Value: var value } }
                    && target == id
                    && IsPlaceholder(value))
                {
                    output.RemoveAt(index);
                }

                return;
            }
        }

        private StructuredStatement? ScaledCounter(StructuredStatement.While loop, StructuredStatement original, List<StructuredStatement> output)
        {
            if (StructuredLabels.ContainsJumpOrLabel(loop)
                || loop.Condition is not SemanticExpression.Binary { Operator: "<" or "<=" or "!=" or ">=" } cmp)
            {
                return null;
            }

            var counters = Counters(loop.Body);
            if (Peel(cmp.Left) is not SemanticExpression.Local counterLoc
                || !counters.TryGetValue(counterLoc.Id, out var counter)
                || counter.Step <= 1
                || counter.Local.Type is not TypeConstraint.Integer { Signedness: Signedness.Signed, Width: 32 or 64, IsCharacter: false }
                || LiveOnExit(original, counter.Local.Id)
                || HandlerLocals(loop.Body).Contains(counter.Local.Id))
            {
                return null;
            }

            var scale = counter.Step;
            if (LastWrite(output, counter.Local.Id) is not var (initIndex, initValue)
                || !SemanticConstants.TryInt64(initValue, out var initNum)
                || initNum % scale != 0)
            {
                return null;
            }

            var rawBound = Peel(cmp.Right);
            if (rawBound is not SemanticExpression.Binary { Operator: "*" } mul)
            {
                return null;
            }

            SemanticExpression? unscaledBound = null;
            if (SemanticConstants.TryInt64(mul.Right, out var mr) && mr == scale)
            {
                unscaledBound = Peel(mul.Left);
            }
            else if (SemanticConstants.TryInt64(mul.Left, out var ml) && ml == scale)
            {
                unscaledBound = Peel(mul.Right);
            }

            if (unscaledBound is null
                || unscaledBound.Type is not TypeConstraint.Integer { Signedness: Signedness.Signed, Width: 32 or 64, IsCharacter: false } boundInt
                || !Stable(new Affine([new AffineTerm(unscaledBound, 1)], 0), output, initIndex, loop))
            {
                return null;
            }

            // Every read of counter inside loop.Body other than its step statement must be `counter / scale`.
            var stepStmt = loop.Body.Statements[counter.Index];
            var validReads = true;
            void CheckExpr(SemanticExpression expr, bool insideValidDiv)
            {
                if (!validReads)
                {
                    return;
                }

                if (expr is SemanticExpression.Binary { Operator: "/", Left: var dl, Right: var dr }
                    && Peel(dl) is SemanticExpression.Local dLoc && dLoc.Id == counter.Local.Id
                    && SemanticConstants.TryInt64(dr, out var divBy) && divBy == scale
                    && expr.Type is not TypeConstraint.Integer { Signedness: Signedness.Unsigned })
                {
                    return;
                }

                if (expr is SemanticExpression.Local l && l.Id == counter.Local.Id && !insideValidDiv)
                {
                    validReads = false;
                    return;
                }

                foreach (var child in SemanticExpressionWalk.Children(expr))
                {
                    CheckExpr(child, false);
                }
            }

            for (var si = 0; si < loop.Body.Statements.Length && validReads; si++)
            {
                if (si == counter.Index)
                {
                    continue;
                }

                WalkNestedCheck(loop.Body.Statements[si]);
            }

            void WalkNestedCheck(StructuredStatement st)
            {
                if (!validReads || ReferenceEquals(st, stepStmt))
                {
                    return;
                }

                if (st is StructuredStatement.Block blk)
                {
                    foreach (var s in blk.Statements)
                    {
                        WalkNestedCheck(s);
                    }

                    return;
                }

                IEnumerable<SemanticExpression> headerRoots = st switch
                {
                    StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local t, Value: var v } } when t.Id != counter.Local.Id => [v],
                    StructuredStatement.Semantic sem => SemanticExpressionWalk.Roots(sem.Statement),
                    StructuredStatement.If iff => [iff.Condition],
                    StructuredStatement.While w => [w.Condition],
                    StructuredStatement.DoWhile dw => [dw.Condition],
                    StructuredStatement.For fl => [fl.Initializer.Target, fl.Initializer.Value, fl.Condition, fl.Iterator.Target, fl.Iterator.Value],
                    StructuredStatement.ForEach fe => [fe.Collection],
                    StructuredStatement.Using u => [u.Initializer],
                    StructuredStatement.Switch sw => sw.Cases.SelectMany(c => c.Matches).Prepend(sw.Selector),
                    StructuredStatement.GotoCase { CaseValue: { } cv } => [cv],
                    StructuredStatement.Try tr => tr.Catches.IsDefaultOrEmpty
                        ? []
                        : tr.Catches.Where(c => c.Filter is not null).Select(c => c.Filter!),
                    _ => []
                };
                foreach (var root in headerRoots)
                {
                    CheckExpr(root, false);
                }

                foreach (var ch in StructuredBlocks.Children(st))
                {
                    WalkNestedCheck(ch);
                }
            }

            if (!validReads)
            {
                return null;
            }

            var targetInt = boundInt.Width == 32
                ? new TypeConstraint.Integer(32, Signedness.Signed, counter.Local.Evidence)
                : (TypeConstraint.Integer)counter.Local.Type;
            var newCounter = counter.Local with { Type = targetInt };
            var unscaledInit = initNum / scale;
            if (targetInt.Width == 32 && unscaledInit is < int.MinValue or > int.MaxValue)
            {
                return null;
            }

            object initBoxed = targetInt.Width == 32 ? (int)unscaledInit : unscaledInit;
            object oneBoxed = targetInt.Width == 32 ? 1 : 1L;
            if (output[initIndex] is not StructuredStatement.Semantic { Statement: SemanticStatement.Assign initAssign } initSem)
            {
                return null;
            }

            output[initIndex] = initSem with
            {
                Statement = initAssign with
                {
                    Target = newCounter,
                    Value = new SemanticExpression.Constant(initBoxed, targetInt, initAssign.Value.Evidence)
                }
            };

            var bodyBuilder = loop.Body.Statements.ToBuilder();
            for (var si = 0; si < bodyBuilder.Count; si++)
            {
                if (si == counter.Index)
                {
                    var oldStep = (StructuredStatement.Semantic)bodyBuilder[si];
                    var oldAssign = (SemanticStatement.Assign)oldStep.Statement;
                    bodyBuilder[si] = oldStep with
                    {
                        Statement = oldAssign with
                        {
                            Target = newCounter,
                            Value = new SemanticExpression.Binary(
                                "+",
                                newCounter,
                                new SemanticExpression.Constant(oneBoxed, targetInt, oldAssign.Evidence),
                                targetInt,
                                oldAssign.Evidence)
                        }
                    };
                }
                else
                {
                    bodyBuilder[si] = StructuredExpressionMap.Map(
                        bodyBuilder[si],
                        expr =>
                        {
                            if (expr is SemanticExpression.Binary { Operator: "/", Left: var dl, Right: var dr } divExpr
                                && Peel(dl) is SemanticExpression.Local dLoc && dLoc.Id == counter.Local.Id
                                && SemanticConstants.TryInt64(dr, out var divBy) && divBy == scale)
                            {
                                return divExpr.Type is TypeConstraint.Integer { Width: 64 } wideTy && targetInt.Width == 32
                                    ? new SemanticExpression.Unary("sign_extend", newCounter, wideTy, divExpr.Evidence)
                                    : newCounter;
                            }

                            return expr;
                        });
                }
            }

            var newCond = cmp with
            {
                Left = newCounter,
                Right = unscaledBound
            };
            return loop with
            {
                Condition = newCond,
                Body = loop.Body with { Statements = bodyBuilder.ToImmutable() }
            };
        }

        /// <summary>式子读的东西从 <paramref name="from"/> 那句之后到循环结束都不变（读内存的原子要求这段没有存储和调用）。</summary>
        private static bool Stable(Affine value, List<StructuredStatement> output, int from, StructuredStatement loop)
        {
            var writes = StructuredEntryTestedDoWhilePass.WritesOf(new StructuredStatement.Block([.. output.Skip(from + 1), loop], loop.Evidence));
            return value.Terms.All(term => SemanticExpressionWalk.All(term.Atom).All(node => node switch
            {
                SemanticExpression.Local local => !writes.Locals.Contains(local.Id),
                SemanticExpression.Parameter parameter => !writes.Parameters.Contains(parameter.Index),
                SemanticExpression.Constant => true,
                // 数组长度不会变，数组局部不变就行。
                SemanticExpression.Call { DisplayName: "get_Length" or "Length", Receiver: { Type: var receiver } } when ManagedArrayType.IsArray(receiver) => true,
                SemanticExpression.Field { Key.Name: "Length" or "max_length", Receiver: { Type: var receiver } } when ManagedArrayType.IsArray(receiver) => true,
                // 托管内存：写数组元素改不了字段，写字段 f 改不了别的字段；getter 不知道读哪个字段，有字段写就不算。
                SemanticExpression.Field field => !writes.Unknown && !writes.Fields.Contains(field.Key.Name),
                SemanticExpression.Call => !writes.Unknown && writes.Fields.Count == 0,
                _ => !writes.Memory
            }));
        }

        private Dictionary<int, Counter> Counters(StructuredStatement.Block body)
        {
            var found = new Dictionary<int, Counter>();
            var statements = body.Statements;
            for (var index = 0; index < statements.Length; index++)
            {
                if (statements[index] is StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local local, Value: var value } }
                    && IsInteger(local)
                    && !captured.Contains(local.Id)
                    && StepOf(value, local.Id) is { } step and not 0
                    && !statements.Where((_, other) => other != index).Any(statement => StructuredLocalWrites.Writes(statement, local.Id)))
                {
                    found[local.Id] = new Counter(local, step, index);
                }
            }

            return found;
        }
    }

    /// <summary><c>x + k</c> / <c>k + x</c> / <c>x - k</c>（可带位宽转换）里的 k。</summary>
    private static long? StepOf(SemanticExpression value, int id)
    {
        if (Peel(value) is not SemanticExpression.Binary { Operator: "+" or "-" } step)
        {
            return null;
        }

        if (Peel(step.Left) is SemanticExpression.Local { Id: var left } && left == id && SemanticConstants.TryInt64(step.Right, out var amount))
        {
            if (step.Operator == "-" && amount == long.MinValue)
            {
                return null;
            }

            return step.Operator == "+" ? amount : -amount;
        }

        return step.Operator == "+"
            && Peel(step.Right) is SemanticExpression.Local { Id: var right }
            && right == id
            && SemanticConstants.TryInt64(step.Left, out amount)
                ? amount
                : null;
    }

    private static string Flip(string op) => op switch
    {
        "<" => ">",
        "<=" => ">=",
        ">" => "<",
        ">=" => "<=",
        _ => op
    };

    /// <summary>位宽转换不改计数器的值（只剥离非窄化、保持符号的转换）。</summary>
    private static SemanticExpression Peel(SemanticExpression expression)
    {
        while (expression is SemanticExpression.Unary
            {
                Operator: "cast" or "int_convert" or "uint_convert" or "sign_extend" or "zero_extend" or "truncate",
                Operand: var inner,
                Type: TypeConstraint.Integer { Width: >= 32, IsCharacter: false } dst
            } unary
            && inner.Type is not TypeConstraint.Float
            && !IsNarrowingOrSignMismatch(unary, dst))
        {
            expression = inner;
        }

        return expression;
    }

    private static bool IsNarrowingOrSignMismatch(SemanticExpression.Unary unary, TypeConstraint.Integer dst)
    {
        if (unary.Operand.Type is TypeConstraint.Integer src)
        {
            if (src.IsCharacter || dst.Width < src.Width)
            {
                return true;
            }

            if (dst.Width == src.Width && dst.Signedness != src.Signedness)
            {
                return true;
            }

            if (unary.Operator == "zero_extend" && src.Signedness != Signedness.Unsigned)
            {
                return true;
            }

            if (unary.Operator == "sign_extend" && src.Signedness == Signedness.Unsigned)
            {
                return true;
            }
        }

        return unary.Operator == "truncate" && unary.Operand.Type is TypeConstraint.Integer { Width: var w } && w > dst.Width;
    }

    private static bool HasMemoryRead(SemanticExpression value) =>
        SemanticExpressionWalk.All(value).Any(node => node is SemanticExpression.Field or SemanticExpression.Call);

    private static bool HasSideEffects(SemanticExpression expression) =>
        SemanticExpressionWalk.All(expression).Any(node =>
            node is SemanticExpression.Call or SemanticExpression.NewObject or SemanticExpression.NewArray
                or SemanticExpression.Await or SemanticExpression.Lambda or SemanticExpression.Dereference
                or SemanticExpression.AddressOf or SemanticExpression.StackAlloc
            || node is SemanticExpression.Unary u && (SemanticAliasing.IsMutatingUnary(u) || SemanticAliasing.IsAddressTakenUnary(u)));

    private static bool InUnconditionalSingleRead(SemanticExpression condition, int id)
    {
        if (SemanticExpressionWalk.All(condition).Count(node => node is SemanticExpression.Local l && l.Id == id) != 1)
        {
            return false;
        }

        return PrefixNodes(condition).Any(node => node is SemanticExpression.Local l && l.Id == id);

        static IEnumerable<SemanticExpression> PrefixNodes(SemanticExpression expr) => expr switch
        {
            SemanticExpression.Binary { Operator: "&&" or "||" or "??" } b => PrefixNodes(b.Left),
            SemanticExpression.Unary { Operator: "!" } u => PrefixNodes(u.Operand),
            SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "select" or "cselect", Arguments: [var t, ..] } => PrefixNodes(t),
            _ => SemanticExpressionWalk.All(expr)
        };
    }

    private static bool IsInteger(SemanticExpression expression) =>
        expression.Type is TypeConstraint.Integer { Width: >= 32, IsCharacter: false };

    private static bool Mentions(SemanticExpression expression, int id) =>
        SemanticExpressionWalk.All(expression).Any(node => node is SemanticExpression.Local { Id: var local } && local == id);

    private static bool IsPlaceholder(SemanticExpression value) =>
        value is SemanticExpression.RuntimeIntrinsic { Name: "Uninitialized" or "Default" } || SemanticAbi.IsPlaceholder(value);

    /// <summary>循环里有标签（别处带着别的值跳进来）。跳出去的 goto 和 break 一样不碍事，只要标签处不读这些局部（见 <see cref="Rewriter.LiveOnExit"/>）。</summary>
    private static bool HasLabels(IEnumerable<StructuredStatement> statements) =>
        statements.Any(statement => statement is StructuredStatement.Label
            || HasLabels(StructuredEntryTestedDoWhilePass.Children(statement)));

    private static IEnumerable<StructuredStatement.Goto> Gotos(IEnumerable<StructuredStatement> statements) =>
        statements.SelectMany(statement => statement is StructuredStatement.Goto jump
            ? [jump]
            : Gotos(StructuredEntryTestedDoWhilePass.Children(statement)));

    /// <summary>属于这个循环的 continue（内层循环里的不算）。</summary>
    private static bool HasOwnContinue(IEnumerable<StructuredStatement> statements) =>
        statements.Any(statement => statement is StructuredStatement.Continue
            || statement is not (StructuredStatement.While or StructuredStatement.DoWhile or StructuredStatement.For or StructuredStatement.ForEach)
                && HasOwnContinue(StructuredEntryTestedDoWhilePass.Children(statement)));

    /// <summary>属于这个循环的 break（内层循环、switch 里的不算）。</summary>
    private static bool HasOwnBreak(IEnumerable<StructuredStatement> statements) =>
        statements.Any(statement => statement is StructuredStatement.Break
            || statement is not (StructuredStatement.While or StructuredStatement.DoWhile or StructuredStatement.For or StructuredStatement.ForEach or StructuredStatement.Switch)
                && HasOwnBreak(StructuredEntryTestedDoWhilePass.Children(statement)));

    /// <summary>读它没有副作用、读几次都一样：局部、形参、常量、实例字段链（非静态/非可变）、内联 getter。</summary>
    private static bool IsPureRead(SemanticExpression value) =>
        SemanticExpressionWalk.All(value).All(node => node switch
        {
            SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Constant => true,
            SemanticExpression.Field { IsStatic: false, Receiver: not null } => true,
            SemanticExpression.Call call => InlinedAccessorPurity.IsPureLoad(call),
            SemanticExpression.Unary unary =>
                unary.Operator is "-" or "~" or "sign_extend" or "zero_extend" or "int_convert" or "uint_convert" or "truncate" or "float_convert"
                || (unary.Operator == "cast" && unary.Type is TypeConstraint.Integer or TypeConstraint.Float && unary.Operand.Type is TypeConstraint.Integer or TypeConstraint.Float),
            _ => false
        });

    private static bool IsLocalArithmetic(SemanticExpression value) =>
        SemanticExpressionWalk.All(value).All(node =>
            node is SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Constant
            || node is SemanticExpression.Unary unary
                && !SemanticAliasing.IsMutatingUnary(unary)
                && !SemanticAliasing.IsAddressTakenUnary(unary)
                && unary.Operator is not ("*" or "deref" or "unbox" or "unbox_any" or "checked_cast" or "box")
                && (unary.Operator != "cast" || unary.Type is TypeConstraint.Integer or TypeConstraint.Float && unary.Operand.Type is TypeConstraint.Integer or TypeConstraint.Float)
            || node is SemanticExpression.Binary { Operator: not ("/" or "%" or "/u" or "%u" or "sdiv" or "udiv" or "srem" or "urem" or "div.un" or "rem.un") });

    /// <summary>Σ 系数·原子 + 常数。原子是不再往下拆的纯表达式，按结构比。</summary>
    private sealed record Affine(ImmutableList<AffineTerm> Terms, long Offset)
    {
        public bool IsConstant => Terms.IsEmpty;

        public static Affine Constant(long value) => new([], value);

        public static Affine Atom(SemanticExpression atom) => new([new AffineTerm(atom, 1)], 0);

        public static Affine? Of(SemanticExpression expression, int depth = 0)
        {
            if (depth > 8 || expression.Type is TypeConstraint.Float)
            {
                return null;
            }

            if (SemanticConstants.TryInt64(expression, out var constant))
            {
                return Constant(constant);
            }

            var peeled = Peel(expression);
            if (!ReferenceEquals(peeled, expression))
            {
                return Of(peeled, depth + 1);
            }

            switch (expression)
            {
                case SemanticExpression.Binary { Operator: "+" or "-" } sum
                    when Of(sum.Left, depth + 1) is { } left && Of(sum.Right, depth + 1) is { } right:
                    return sum.Operator == "+" ? left.Plus(right) : left.Minus(right);
                case SemanticExpression.Binary { Operator: "*" } product
                    when SemanticConstants.TryInt64(product.Right, out var factor) && Of(product.Left, depth + 1) is { } scaled:
                    return scaled.Times(factor);
                case SemanticExpression.Binary { Operator: "*" } product
                    when SemanticConstants.TryInt64(product.Left, out var factor) && Of(product.Right, depth + 1) is { } scaled:
                    return scaled.Times(factor);
                case SemanticExpression.Binary { Operator: "<<" } shift
                    when SemanticConstants.TryInt64(shift.Right, out var amount) && amount is > 0 and < 32 && Of(shift.Left, depth + 1) is { } shifted:
                    return shifted.Times(1L << (int)amount);
                case SemanticExpression.RuntimeIntrinsic { Name: "arm64.add", Arguments: [var augend, var addend] }
                    when Of(augend, depth + 1) is { } left && Of(addend, depth + 1) is { } right:
                    return left.Plus(right);
                case SemanticExpression.RuntimeIntrinsic { Name: "arm64.sub", Arguments: [var minuend, var subtrahend] }
                    when Of(minuend, depth + 1) is { } left && Of(subtrahend, depth + 1) is { } right:
                    return left.Minus(right);
                case SemanticExpression.Unary { Operator: "-" or "neg", Operand: var negated } when Of(negated, depth + 1) is { } inner:
                    return inner.Times(-1);
                case SemanticExpression.Local or SemanticExpression.Parameter:
                case SemanticExpression.Field:
                    return Atom(expression);
                case SemanticExpression.Call call when InlinedAccessorPurity.IsPureLoad(call):
                    return Atom(expression);
                default:
                    return null;
            }
        }

        private static bool FitsLong(Int128 value) =>
            value >= long.MinValue && value <= long.MaxValue;

        public Affine? Plus(Affine? other)
        {
            if (other is null)
            {
                return null;
            }

            var nextOffset = (Int128)Offset + (Int128)other.Offset;
            if (!FitsLong(nextOffset))
            {
                return null;
            }

            var terms = Terms;
            foreach (var term in other.Terms)
            {
                var at = terms.FindIndex(item => StructuralEquality.Equal(item.Atom, term.Atom));
                if (at < 0)
                {
                    terms = terms.Add(term);
                }
                else
                {
                    var nextScale = (Int128)terms[at].Scale + (Int128)term.Scale;
                    if (!FitsLong(nextScale))
                    {
                        return null;
                    }

                    terms = nextScale == 0
                        ? terms.RemoveAt(at)
                        : terms.SetItem(at, terms[at] with { Scale = (long)nextScale });
                }
            }

            return new Affine(terms, (long)nextOffset);
        }

        public Affine? Minus(Affine? other) => other is null ? null : Plus(other.Times(-1));

        /// <summary>常数按类型的宽度回绕（32 位的 -1 可能记成 4294967295）。</summary>
        public Affine WrappedTo(TypeConstraint type) =>
            type is TypeConstraint.Integer { Width: 32, Signedness: not Signedness.Unsigned } ? this with { Offset = unchecked((int)Offset) } : this;

        public Affine? Times(long factor)
        {
            if (factor == 0)
            {
                return Constant(0);
            }

            var nextOffset = (Int128)Offset * (Int128)factor;
            if (!FitsLong(nextOffset))
            {
                return null;
            }

            var builder = ImmutableList.CreateBuilder<AffineTerm>();
            foreach (var term in Terms)
            {
                var nextScale = (Int128)term.Scale * (Int128)factor;
                if (!FitsLong(nextScale))
                {
                    return null;
                }

                builder.Add(term with { Scale = (long)nextScale });
            }

            return new Affine(builder.ToImmutable(), (long)nextOffset);
        }

        /// <summary>每项都除得尽时的商；除不尽（圈数不是整数）或溢出为空。</summary>
        public Affine? DividedBy(long divisor)
        {
            if (divisor == 0)
            {
                return null;
            }

            var divOffset = (Int128)Offset / (Int128)divisor;
            if ((Int128)Offset % (Int128)divisor != 0 || !FitsLong(divOffset))
            {
                return null;
            }

            var builder = ImmutableList.CreateBuilder<AffineTerm>();
            foreach (var term in Terms)
            {
                if ((Int128)term.Scale % (Int128)divisor != 0)
                {
                    return null;
                }

                var divScale = (Int128)term.Scale / (Int128)divisor;
                if (!FitsLong(divScale))
                {
                    return null;
                }

                builder.Add(term with { Scale = (long)divScale });
            }

            return new Affine(builder.ToImmutable(), (long)divOffset);
        }

        public SemanticExpression Build(TypeConstraint type, EvidenceSet evidence)
        {
            SemanticExpression? built = null;
            foreach (var term in Terms.OrderBy(term => term.Scale < 0 ? 1 : 0))
            {
                if (term.Scale == long.MinValue)
                {
                    var minScaled = new SemanticExpression.Binary("*", term.Atom, new SemanticExpression.Constant(long.MinValue, type, evidence), type, evidence);
                    built = built is null ? minScaled : new SemanticExpression.Binary("+", built, minScaled, type, evidence);
                    continue;
                }

                var magnitude = Math.Abs(term.Scale);
                var factor = magnitude == 1
                    ? term.Atom
                    : new SemanticExpression.Binary("*", term.Atom, new SemanticExpression.Constant(magnitude, type, evidence), type, evidence);
                built = built is null
                    ? term.Scale < 0 ? new SemanticExpression.Unary("-", factor, type, evidence) : factor
                    : new SemanticExpression.Binary(term.Scale < 0 ? "-" : "+", built, factor, type, evidence);
            }

            if (built is null)
            {
                return new SemanticExpression.Constant(Offset, type, evidence);
            }

            if (Offset == 0)
            {
                return built;
            }

            if (Offset == long.MinValue)
            {
                return new SemanticExpression.Binary(
                    "+",
                    built,
                    new SemanticExpression.Constant(long.MinValue, type, evidence),
                    type,
                    evidence);
            }

            return new SemanticExpression.Binary(
                Offset < 0 ? "-" : "+",
                built,
                new SemanticExpression.Constant(Math.Abs(Offset), type, evidence),
                type,
                evidence);
        }
    }

    private static bool FitsCounterBound(TypeConstraint type, Affine bound)
    {
        if (!bound.IsConstant)
        {
            return true;
        }

        return type switch
        {
            TypeConstraint.Integer { Width: 32, Signedness: Signedness.Unsigned } => bound.Offset is >= 0 and <= uint.MaxValue,
            TypeConstraint.Integer { Width: 32 } => bound.Offset is >= int.MinValue and <= int.MaxValue,
            _ => true
        };
    }

    private sealed record AffineTerm(SemanticExpression Atom, long Scale);
}
