using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 合并掉的返回拆回去：源码 <c>for (i = 0; i &lt; n; i++) { if (P(i)) return true; } return false;</c>，clang 把两个
/// 返回块并成一个、返回值并成出口测试顺手算出的布尔（<c>flag = i &lt; n</c>），两条出口边都跳到 <c>return flag</c>。
/// 结构化出来是 <c>while (true) { flag = i &lt; n; if (i &gt;= n || P(i)) break; i++; } return flag;</c>
/// （SafeAreaFailTrigger.IsInsideAnySafeArea、UIButton.IsPointerInsideButton、Level / SlotMachineObject / DailyRewardsManager……）。
///
/// 每个 break 处 flag 的值都由路径上的测试定下时拆回源码的形状：第一个直接写在体里的 <c>if (c) break;</c> 仍是出口、
/// 循环后返回它那里的值，其余出口就地 <c>return</c> 各自的常量；flag 的赋值删掉。定值只用三样：
/// 测 flag 本身、测赋给它的那个比较（或其反面）、已经走过的这些测试的反面。<c>if (a || b) break;</c> 整体定不下时
/// 拆成两个出口（短路求值次序不变）。删赋值的前提：值只读寄存器；或者它紧挨着的那次读 flag 换成它本身（求值挪过去，
/// 不多不少）；或者紧挨着的条件第一个求值的就是同一个比较、里面的调用 / 访存出自同一条机器指令（降层把一次比较复制给了
/// cset 和分支）。flag 在别处出现、某个出口定不下、体里有 goto / 标签 / try 都不动。判据只看数据流与路径条件，
/// 不绑类型名、方法名或 Unity 版本。
/// </summary>
public sealed class StructuredMergedReturnSplitPass : IStructuredResugaringPass
{
    public StructuredStatement.Block Rewrite(StructuredStatement.Block body, StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        return Block(body, StructuredExpressionWalk.CountLocals(body));
    }

    private static StructuredStatement.Block Block(StructuredStatement.Block block, IReadOnlyDictionary<int, int> counts)
    {
        var changed = false;
        var output = new List<StructuredStatement>(block.Statements.Length);
        for (var index = 0; index < block.Statements.Length; index++)
        {
            var statement = Statement(block.Statements[index], counts);
            changed |= !ReferenceEquals(statement, block.Statements[index]);
            var next = index + 1;
            while (next < block.Statements.Length && StructuredContinuation.IsInvisible(block.Statements[next]))
            {
                next++;
            }

            if (statement is StructuredStatement.While { Condition: SemanticExpression.Constant { Value: true } } loop
                && next < block.Statements.Length
                && block.Statements[next] is StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Return { Value: SemanticExpression.Local flag } returned
                } exit
                && counts.GetValueOrDefault(flag.Id) == StructuredExpressionWalk.CountLocals(loop).GetValueOrDefault(flag.Id) + 1
                && new Splitter(flag.Id).TrySplit(loop, out var split, out var exitValue))
            {
                output.Add(split);
                output.AddRange(block.Statements.Skip(index + 1).Take(next - index - 1));
                output.Add(exit with { Statement = returned with { Value = exitValue } });
                index = next;
                changed = true;
                continue;
            }

            output.Add(statement);
        }

        return changed ? block with { Statements = [.. output] } : block;
    }

    private static StructuredStatement Statement(StructuredStatement statement, IReadOnlyDictionary<int, int> counts)
    {
        switch (statement)
        {
            case StructuredStatement.Block nested:
                return Block(nested, counts);
            case StructuredStatement.If conditional:
            {
                var then = Block(conditional.Then, counts);
                var otherwise = conditional.Else is { } elseBlock ? Block(elseBlock, counts) : null;
                return ReferenceEquals(then, conditional.Then) && ReferenceEquals(otherwise, conditional.Else)
                    ? conditional
                    : conditional with { Then = then, Else = otherwise };
            }
            case StructuredStatement.While loop when Block(loop.Body, counts) is var body && !ReferenceEquals(body, loop.Body):
                return loop with { Body = body };
            case StructuredStatement.DoWhile loop when Block(loop.Body, counts) is var body && !ReferenceEquals(body, loop.Body):
                return loop with { Body = body };
            case StructuredStatement.For loop when Block(loop.Body, counts) is var body && !ReferenceEquals(body, loop.Body):
                return loop with { Body = body };
            case StructuredStatement.ForEach loop when Block(loop.Body, counts) is var body && !ReferenceEquals(body, loop.Body):
                return loop with { Body = body };
            case StructuredStatement.Using scope when Block(scope.Body, counts) is var body && !ReferenceEquals(body, scope.Body):
                return scope with { Body = body };
            case StructuredStatement.Switch selection:
            {
                var cases = selection.Cases.Select(item => (Item: item, Body: Block(item.Body, counts))).ToList();
                var fallback = Block(selection.Default, counts);
                return cases.All(pair => ReferenceEquals(pair.Body, pair.Item.Body)) && ReferenceEquals(fallback, selection.Default)
                    ? selection
                    : selection with { Cases = [.. cases.Select(pair => pair.Item with { Body = pair.Body })], Default = fallback };
            }
            case StructuredStatement.Try guarded:
            {
                var body = Block(guarded.Body, counts);
                var handler = Block(guarded.Handler, counts);
                return ReferenceEquals(body, guarded.Body) && ReferenceEquals(handler, guarded.Handler)
                    ? guarded
                    : guarded with { Body = body, Handler = handler };
            }
            default:
                return statement;
        }
    }

    /// <summary>
    /// 走到某一点时对 flag 知道的：<paramref name="Known"/> 是它的值；<paramref name="Same"/> 是最近一次赋给它、
    /// 此刻再算还是同一个值的表达式（读的局部被写、或它要访存而中间有副作用就作废）；<paramref name="Fresh"/>：
    /// 那次赋值之后还没走过别的语句；<paramref name="Pending"/>：那次赋值还没找到删掉的理由。
    /// </summary>
    private readonly record struct State(bool? Known, SemanticExpression? Same, bool Fresh, bool Pending)
    {
        public static State Unknown => new(null, null, false, false);
    }

    private sealed class Splitter(int flag)
    {
        private readonly Dictionary<StructuredStatement, bool> exits = new(ReferenceEqualityComparer.Instance);
        private StructuredStatement? first;
        private int handled;
        private bool failed;

        public bool TrySplit(StructuredStatement.While loop, out StructuredStatement.While split, out SemanticExpression exitValue)
        {
            split = loop;
            exitValue = null!;
            var state = State.Unknown;
            var body = Statements(loop.Body.Statements, ref state, out _);
            if (failed
                || state.Pending
                || first is null
                || handled != StructuredExpressionWalk.CountLocals(loop).GetValueOrDefault(flag))
            {
                return false;
            }

            // 出口：第一个直接写在体里的 `if (c) break;`（循环条件那一处），没有就取第一个 break。
            var main = body
                .OfType<StructuredStatement.If>()
                .Where(item => item.Else is null && item.Then.Statements is [var only] && exits.ContainsKey(only))
                .Select(item => item.Then.Statements[0])
                .FirstOrDefault()
                ?? first;
            var mainValue = exits[main];
            split = loop with { Body = loop.Body with { Statements = [.. body.Select(item => Exits(item, main))] } };
            exitValue = Bool(mainValue, loop.Evidence);
            return true;
        }

        private static SemanticExpression Bool(bool value, EvidenceSet evidence) =>
            new SemanticExpression.Constant(value, new TypeConstraint.Integer(1, Signedness.Unsigned, evidence), evidence);

        /// <summary>出口之外的 break 换成 <c>return 常量</c>。</summary>
        private StructuredStatement Exits(StructuredStatement statement, StructuredStatement main) =>
            statement switch
            {
                _ when exits.TryGetValue(statement, out var value) && !ReferenceEquals(statement, main) =>
                    new StructuredStatement.Semantic(new SemanticStatement.Return(Bool(value, statement.Evidence), statement.Evidence), statement.Evidence),
                StructuredStatement.Block block => block with { Statements = [.. block.Statements.Select(item => Exits(item, main))] },
                StructuredStatement.If conditional => conditional with
                {
                    Then = (StructuredStatement.Block)Exits(conditional.Then, main),
                    Else = conditional.Else is { } otherwise ? (StructuredStatement.Block)Exits(otherwise, main) : null
                },
                _ => statement
            };

        private List<StructuredStatement> Statements(IEnumerable<StructuredStatement> statements, ref State state, out bool fallsThrough)
        {
            var output = new List<StructuredStatement>();
            fallsThrough = true;
            foreach (var statement in statements)
            {
                if (failed)
                {
                    return output;
                }

                if (!fallsThrough || StructuredContinuation.IsInvisible(statement))
                {
                    output.Add(statement);
                    continue;
                }

                fallsThrough = Statement(statement, ref state, output);
            }

            return output;
        }

        /// <summary>处理一句，改写结果追加到 <paramref name="output"/>；返回它走完之后会不会落到下一句。</summary>
        private bool Statement(StructuredStatement statement, ref State state, List<StructuredStatement> output)
        {
            switch (statement)
            {
                case StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value } }
                    when target.Id == flag:
                    if (Mentions(value) || state.Pending)
                    {
                        return Fail();
                    }

                    handled++;
                    state = new State(
                        value is SemanticExpression.Constant { Value: bool constant } ? constant : null,
                        value,
                        true,
                        !RegisterOnly(value));
                    return true;
                case StructuredStatement.Break:
                {
                    if (state.Known is not { } known || state.Pending)
                    {
                        return Fail();
                    }

                    output.Add(Exit(statement.Evidence, known));
                    return false;
                }
                case StructuredStatement.Continue:
                    if (state.Pending)
                    {
                        return Fail();
                    }

                    output.Add(statement);
                    return false;
                case StructuredStatement.If { Else: null, Then.Statements: [StructuredStatement.Break] } guard:
                    Guard(guard.Condition, guard, ref state, output);
                    return true;
                case StructuredStatement.If conditional:
                {
                    var thenKnown = Decide(conditional.Condition, true, state.Same) ?? state.Known;
                    var elseKnown = Decide(conditional.Condition, false, state.Same) ?? state.Known;
                    var condition = Read(conditional.Condition, ref state);
                    state = AfterCondition(state, conditional.Condition);
                    var then = state with { Known = thenKnown };
                    var otherwise = state with { Known = elseKnown };
                    var thenBody = Statements(conditional.Then.Statements, ref then, out var thenFalls);
                    var elseFalls = true;
                    List<StructuredStatement>? elseBody = null;
                    if (conditional.Else is { } elseBlock)
                    {
                        elseBody = Statements(elseBlock.Statements, ref otherwise, out elseFalls);
                    }

                    output.Add(conditional with
                    {
                        Condition = condition,
                        Then = conditional.Then with { Statements = [.. thenBody] },
                        Else = elseBody is null ? null : conditional.Else! with { Statements = [.. elseBody] }
                    });
                    state = (thenFalls, elseFalls) switch
                    {
                        (true, true) => Merge(then, otherwise),
                        (true, false) => then,
                        (false, true) => otherwise,
                        _ => state
                    };
                    return thenFalls || elseFalls;
                }
                case StructuredStatement.Block block:
                {
                    var nested = Statements(block.Statements, ref state, out var falls);
                    output.Add(block with { Statements = [.. nested] });
                    return falls;
                }
                // 嵌套循环 / switch 里的 break 属于它们自己；只要不碰 flag，当一句不透明的语句。
                case StructuredStatement.While or StructuredStatement.DoWhile or StructuredStatement.For
                    or StructuredStatement.ForEach or StructuredStatement.Switch
                    when !Mentions(statement) && !HasJumps(statement):
                    Opaque(statement, ref state, output);
                    return true;
                case StructuredStatement.Semantic semantic when !Mentions(statement):
                    Opaque(statement, ref state, output);
                    return !StructuredContinuation.AlwaysTransfers(semantic);
                default:
                    // goto / 标签 / try / using / 碰 flag 的其它写法：不动。
                    return Fail();
            }
        }

        /// <summary>
        /// <c>if (c) break;</c>：c 成立时 flag 的值就是这个出口的返回值，之后 c 不成立。整体定不下而 c 是 <c>a || b</c> 时，
        /// 拆成 <c>if (a) break; if (b) break;</c> 分别定（短路时 b 本来就只在 a 不成立时求值）。
        /// </summary>
        private void Guard(SemanticExpression condition, StructuredStatement.If guard, ref State state, List<StructuredStatement> output)
        {
            var value = Decide(condition, true, state.Same) ?? state.Known;
            if (value is null)
            {
                if (condition is SemanticExpression.Binary { Operator: "||" } either)
                {
                    Guard(either.Left, guard, ref state, output);
                    if (!failed)
                    {
                        Guard(either.Right, guard, ref state, output);
                    }

                    return;
                }

                Fail();
                return;
            }

            var after = Decide(condition, false, state.Same) ?? state.Known;
            var rewritten = Read(condition, ref state);
            if (failed)
            {
                return;
            }

            output.Add(guard with { Condition = rewritten, Then = guard.Then with { Statements = [Exit(guard.Then.Statements[0].Evidence, value.Value)] } });
            state = AfterCondition(state with { Known = after }, condition);
        }

        /// <summary>新的 break（按引用记下它那里 flag 的值）。</summary>
        private StructuredStatement.Break Exit(EvidenceSet evidence, bool value)
        {
            var marker = new StructuredStatement.Break(evidence);
            exits[marker] = value;
            first ??= marker;
            return marker;
        }

        /// <summary>条件求过值之后：里面有调用等副作用，要访存的 same 就不再可信。</summary>
        private static State AfterCondition(State state, SemanticExpression condition) =>
            state with
            {
                Fresh = false,
                Same = state.Same is { } same && !RegisterOnly(same) && HasSideEffects(condition) ? null : state.Same
            };

        /// <summary>
        /// 条件求值：读 flag 的地方换成赋给它的值（flag 要删）。值只读寄存器、此刻仍有效时随处可换；要访存的只能换在
        /// 紧挨赋值的那一读（求值挪过去）。条件不读 flag 而赋值还没理由删时，看条件第一个求值的是不是同一次比较的复制。
        /// </summary>
        private SemanticExpression Read(SemanticExpression condition, ref State state)
        {
            if (Mentions(condition))
            {
                if (state.Same is not { } same || !RegisterOnly(same) && !state.Fresh)
                {
                    Fail();
                    return condition;
                }

                handled += SemanticExpressionWalk.All(condition).Count(item => item is SemanticExpression.Local local && local.Id == flag);
                var substituted = SemanticExpressionMap.Map(condition, item => item is SemanticExpression.Local local && local.Id == flag ? same : item);
                // 要访存的值换进来就是在这里求值：再读 flag 会多求一次。
                state = state with { Pending = false, Fresh = false, Same = RegisterOnly(same) ? same : null };
                return substituted;
            }

            if (state.Pending)
            {
                if (!state.Fresh || state.Same is not { } same || !DuplicatesFirstOperand(condition, same))
                {
                    Fail();
                    return condition;
                }

                state = state with { Pending = false };
            }

            state = state with { Fresh = false };
            return condition;
        }

        private void Opaque(StructuredStatement statement, ref State state, List<StructuredStatement> output)
        {
            if (state.Pending)
            {
                Fail();
                return;
            }

            output.Add(statement);
            var same = state.Same;
            if (same is not null
                && (SemanticExpressionWalk.All(same).OfType<SemanticExpression.Local>().Any(local => Writes(statement, local.Id))
                    || !RegisterOnly(same) && HasSideEffects(statement)))
            {
                same = null;
            }

            state = state with { Same = same, Fresh = false };
        }

        private static State Merge(State left, State right) =>
            new(
                left.Known == right.Known ? left.Known : null,
                left.Same is not null && right.Same is not null && ReferenceEquals(left.Same, right.Same) ? left.Same : null,
                false,
                left.Pending || right.Pending);

        /// <summary>
        /// <paramref name="condition"/> 取 <paramref name="holds"/> 时 flag 的值：测的是 flag 本身，或是赋给它的
        /// <paramref name="same"/>（或其反面）；<c>&amp;&amp;</c> 成立 / <c>||</c> 不成立时两项都知道，任一项定得下即可；
        /// 反过来只知道至少一项，两种情形要定出同一个值。定不下返回 null。
        /// </summary>
        private bool? Decide(SemanticExpression condition, bool holds, SemanticExpression? same)
        {
            switch (condition)
            {
                case SemanticExpression.Local local when local.Id == flag:
                    return holds;
                case SemanticExpression.Unary { Operator: "!" } not:
                    return Decide(not.Operand, !holds, same);
                case SemanticExpression.Binary { Operator: "&&" or "||" } logical:
                {
                    // 右项在左项之后求值：左项有副作用、same 又要访存时，右项那一刻 same 已不可信。
                    var right = HasSideEffects(logical.Left) && same is not null && !RegisterOnly(same) ? null : same;
                    if ((logical.Operator == "&&") == holds)
                    {
                        return Decide(logical.Left, holds, same) ?? Decide(logical.Right, holds, right);
                    }

                    var first = Decide(logical.Left, holds, same);
                    var second = Decide(logical.Right, holds, right) ?? Decide(logical.Left, !holds, same);
                    return first is not null && first == second ? first : null;
                }
            }

            if (same is null)
            {
                return null;
            }

            if (StructuralEquality.Equal(condition, same))
            {
                return holds;
            }

            return StructuralEquality.Equal(StructuredStatementFactory.Negate(condition), same) ? !holds : null;
        }

        /// <summary>
        /// 条件第一个求值的操作数就是 <paramref name="same"/>（或其反面），而且里面每处调用 / 访存都出自同一条机器指令：
        /// 这是降层把一次比较复制给了 cset 和分支，删掉赋值那份不少算任何东西。
        /// </summary>
        private static bool DuplicatesFirstOperand(SemanticExpression condition, SemanticExpression same)
        {
            var first = condition;
            while (first is SemanticExpression.Binary { Operator: "&&" or "||" } logical)
            {
                first = logical.Left;
            }

            var candidate = StructuralEquality.Equal(first, same)
                ? first
                : StructuralEquality.Equal(StructuredStatementFactory.Negate(first), same)
                    ? StructuredStatementFactory.Negate(first)
                    : null;
            if (candidate is null)
            {
                return false;
            }

            var left = SemanticExpressionWalk.All(candidate).ToList();
            var right = SemanticExpressionWalk.All(same).ToList();
            return left.Count == right.Count
                && left.Zip(right).All(pair => RegisterOnlyNode(pair.First)
                    || pair.First.GetType() == pair.Second.GetType() && SiteOf(pair.First) is { } site && site == SiteOf(pair.Second));
        }

        private static string? SiteOf(SemanticExpression expression)
        {
            var sites = expression.Evidence.Items
                .Where(item => item.SourceKind == EvidenceSourceKind.Instruction && item.AddressStart is not null)
                .Select(item => item.AddressStart!.Value)
                .Distinct()
                .Order()
                .ToArray();
            return sites.Length == 0 ? null : string.Join(",", sites);
        }

        private bool Mentions(SemanticExpression expression) =>
            SemanticExpressionWalk.All(expression).Any(item => item is SemanticExpression.Local local && local.Id == flag);

        private bool Mentions(StructuredStatement statement) =>
            StructuredExpressionWalk.All(statement).Any(item => item is SemanticExpression.Local local && local.Id == flag);

        private bool Fail()
        {
            failed = true;
            return false;
        }

        private static bool RegisterOnly(SemanticExpression expression) =>
            SemanticExpressionWalk.All(expression).All(RegisterOnlyNode);

        private static bool RegisterOnlyNode(SemanticExpression expression) =>
            expression is SemanticExpression.Constant or SemanticExpression.Local or SemanticExpression.Parameter
                or SemanticExpression.Binary
                || expression is SemanticExpression.Unary { Operator: not ("&" or "ref" or "out" or "*" or "cast") };

        private static bool HasSideEffects(SemanticExpression expression) =>
            SemanticExpressionWalk.All(expression).Any(IsEffect);

        private static bool HasSideEffects(StructuredStatement statement) =>
            StructuredExpressionWalk.All(statement).Any(IsEffect)
            || Statements(statement).Any(item => item is SemanticStatement.Assign { Target: not SemanticExpression.Local }
                or SemanticStatement.StoreIntrinsic or SemanticStatement.Throw);

        private static bool IsEffect(SemanticExpression expression) =>
            expression is SemanticExpression.Call or SemanticExpression.NewObject or SemanticExpression.NewArray
                or SemanticExpression.Await or SemanticExpression.RuntimeIntrinsic or SemanticExpression.Unknown
                or SemanticExpression.Lambda;

        private static bool HasJumps(StructuredStatement statement) =>
            statement switch
            {
                StructuredStatement.Goto or StructuredStatement.Label or StructuredStatement.Try or StructuredStatement.Using => true,
                StructuredStatement.Block block => block.Statements.Any(HasJumps),
                StructuredStatement.If conditional => HasJumps(conditional.Then) || conditional.Else is { } otherwise && HasJumps(otherwise),
                StructuredStatement.While loop => HasJumps(loop.Body),
                StructuredStatement.DoWhile loop => HasJumps(loop.Body),
                StructuredStatement.For loop => HasJumps(loop.Body),
                StructuredStatement.ForEach loop => HasJumps(loop.Body),
                StructuredStatement.Switch selection => selection.Cases.Any(item => HasJumps(item.Body)) || HasJumps(selection.Default),
                _ => false
            };

        /// <summary>语句（含嵌套）会不会改写局部 <paramref name="id"/>：赋值目标、for / foreach 的变量、取了地址。</summary>
        private static bool Writes(StructuredStatement statement, int id) =>
            Statements(statement).Any(item => item is SemanticStatement.Assign { Target: SemanticExpression.Local target } && target.Id == id)
            || StructuredExpressionWalk.All(statement).Any(item =>
                item is SemanticExpression.Unary { Operator: "&" or "ref" or "out", Operand: SemanticExpression.Local taken } && taken.Id == id)
            || Loops(statement).Any(loop => loop.Item is SemanticExpression.Local item && item.Id == id);

        private static IEnumerable<StructuredStatement.ForEach> Loops(StructuredStatement statement) =>
            (statement is StructuredStatement.ForEach loop ? [loop] : Enumerable.Empty<StructuredStatement.ForEach>())
                .Concat(Children(statement).SelectMany(Loops));

        private static IEnumerable<SemanticStatement> Statements(StructuredStatement statement) =>
            statement switch
            {
                StructuredStatement.Semantic semantic => [semantic.Statement],
                StructuredStatement.For loop => [loop.Initializer, loop.Iterator, .. Statements(loop.Body)],
                StructuredStatement.ForEach loop => Statements(loop.Body),
                _ => Children(statement).SelectMany(Statements)
            };

        private static IEnumerable<StructuredStatement> Children(StructuredStatement statement) =>
            statement switch
            {
                StructuredStatement.Block block => block.Statements,
                StructuredStatement.If conditional => conditional.Else is { } otherwise ? [conditional.Then, otherwise] : [conditional.Then],
                StructuredStatement.While loop => [loop.Body],
                StructuredStatement.DoWhile loop => [loop.Body],
                StructuredStatement.For loop => [loop.Body],
                StructuredStatement.ForEach loop => [loop.Body],
                StructuredStatement.Switch selection => [.. selection.Cases.Select(item => item.Body), selection.Default],
                _ => []
            };
    }
}
