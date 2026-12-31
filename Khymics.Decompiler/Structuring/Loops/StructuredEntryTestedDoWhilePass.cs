using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 首轮测试在入口处必定成立的 do-while 就是 while：<c>if (worldsMaxCount &lt; 1) return; do { Load(num); num++; } while (num &lt; worldsMaxCount);</c>
/// （LevelManager.LoadAllWorlds，num 初值 0）→ <c>while (num &lt; worldsMaxCount) { … }</c>，后面的 for 识别再收成 for、零次守卫再去掉；
/// <c>if (segments &gt;= midEndIdx) { int k = 0; do { …; k++; } while (k &lt;= num30); }</c>（RopeVisual，num30 = segments - midEndIdx）、
/// <c>if (length &gt;= 1) { do { …; i--; } while (i + 1 &gt; 0); }</c>（Car，i = length - 1）同理。LLVM 旋转循环时把首轮测试提成了守卫
/// （或证明了它必过），循环本身只剩体末的测试。
/// <para>
/// 判据：沿结构树收集此处成立的事实——外层 if 的条件在 then 臂成立、取反后在 else 臂成立；<c>if (c) { …离开 }</c>（then 臂落不出、没有 else）之后的同块语句里 ¬c 成立；
/// 被写即失效；循环体从循环不变的事实开始（循环里写过的局部 / 形参、有调用或存储时读内存的原子去掉），switch、try 从空集开始，标签处清空。
/// 同块里的局部赋值记下值（按赋值之前的状态展开）；<c>L = Math.Max(a, b)</c> / <c>Math.Min(a, b)</c>（有符号整数）记下 L 与两个实参的大小关系。
/// 有符号整数的比较写成线性式 L ≥ 0（局部、形参、字段读、内联 getter 是原子，整数常数系数），局部有已知值时展开。
/// do-while 的条件在此处（就是入口）被某条事实推出（同一线性式、常数不小于它），或展开后是成立的常量，就写成 while。
/// 推理与 clang 生成守卫时一样不考虑有符号溢出。while 在入口多求值一次条件：被推出的只有可线性化的比较（没有调用；<c>||</c> 推出一边就短路，另一边不求值），
/// 其中的字段 / getter 原子必定出现在某条事实或局部值里——那次读已在这条路上先求值过、接收者此后没变，多求值一次不会多抛异常。
/// 无符号比较、浮点比较不认。不按类型名、方法名或 Unity 版本。
/// </para>
/// <para>
/// 守卫与首轮测试说的是同一件事（化成同一个线性式，因此也没有调用）、then 臂只剩纯的局部赋值和这个循环、那些局部在 if 外不出现时，
/// 守卫不成立的那条路上循环一圈也不跑、那几句赋值也没人看：去掉 if，初值与循环落进同一块，for 识别才收得成 for
/// （<c>if (length &gt;= 1) { do … while (i + 1 &gt; 0); }</c>，i = length - 1）。
/// </para>
/// </summary>
public sealed class StructuredEntryTestedDoWhilePass : IStructuredResugaringPass
{
    /// <summary>整个方法体里每个局部出现的次数：守卫里那几句赋值的局部在 if 外还有没有人用。</summary>
    private Dictionary<int, int>? mentions;

    public StructuredStatement.Block Rewrite(StructuredStatement.Block body, StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        return new StructuredEntryTestedDoWhilePass { mentions = StructuredExpressionWalk.CountLocals(body) }
            .Block(body, State.Empty, tail: true).Block;
    }

    /// <summary>Σ 系数·原子 + 常数。原子按结构写成的键（局部 L 编号、形参 P 下标、字段 / getter 带接收者链）。</summary>
    private sealed record Linear(ImmutableSortedDictionary<string, long> Terms, long Constant)
    {
        /// <summary>这条事实说的是 L ≠ 0，不是 L ≥ 0。</summary>
        public bool NonZero { get; init; }

        public static Linear Of(long constant) => new(ImmutableSortedDictionary<string, long>.Empty, constant);

        public static Linear Atom(string key) => new(ImmutableSortedDictionary<string, long>.Empty.Add(key, 1), 0);

        public Linear? TryPlus(Linear other, long scale = 1)
        {
            try
            {
                var terms = Terms.ToBuilder();
                foreach (var (key, coefficient) in other.Terms)
                {
                    var sum = checked(terms.GetValueOrDefault(key) + scale * coefficient);
                    if (sum == 0)
                    {
                        terms.Remove(key);
                    }
                    else
                    {
                        terms[key] = sum;
                    }
                }

                return new Linear(terms.ToImmutable(), checked(Constant + scale * other.Constant));
            }
            catch (OverflowException)
            {
                return null;
            }
        }

        public Linear Plus(Linear other, long scale = 1) =>
            TryPlus(other, scale) ?? this;

        public Linear? TryScale(long factor)
        {
            if (factor == 0)
            {
                return Of(0);
            }

            try
            {
                return new Linear(Terms.ToImmutableSortedDictionary(entry => entry.Key, entry => checked(entry.Value * factor)), checked(Constant * factor));
            }
            catch (OverflowException)
            {
                return null;
            }
        }

        public Linear Scale(long factor) =>
            TryScale(factor) ?? this;

        public bool SameTerms(Linear other) =>
            Terms.Count == other.Terms.Count && Terms.All(entry => other.Terms.TryGetValue(entry.Key, out var value) && value == entry.Value);
    }

    /// <summary>此处成立的事实（每条是 L ≥ 0）与同块里还有效的局部值。</summary>
    private sealed record State(ImmutableList<Linear> Facts, ImmutableDictionary<int, Linear> Values)
    {
        public static State Empty { get; } = new(ImmutableList<Linear>.Empty, ImmutableDictionary<int, Linear>.Empty);

        /// <summary>成立的 L ≠ 0。整数上 L ≥ 0 且 L ≠ 0 就是 L - 1 ≥ 0（<c>n &gt;= 1</c> 且 <c>n != 1</c> 推出 <c>n &gt;= 2</c>）。</summary>
        public ImmutableList<Linear> Distinct { get; init; } = ImmutableList<Linear>.Empty;

        /// <summary>L = Min(a, b)（局部的原子键）：a、b 都不小于 c 时 L 也不小于 c。</summary>
        public ImmutableDictionary<string, (Linear First, Linear Second)> Minimums { get; init; } = ImmutableDictionary<string, (Linear, Linear)>.Empty;

        public State With(IEnumerable<Linear> facts)
        {
            var added = facts.ToList();
            var distinct = Distinct.AddRange(added.Where(fact => fact.NonZero));
            var known = Facts.AddRange(added.Where(fact => !fact.NonZero));
            if (distinct.Count > 0)
            {
                foreach (var fact in known.ToList())
                {
                    if (distinct.Any(item => fact.SameTerms(item) && fact.Constant == item.Constant
                            || fact.SameTerms(item.Scale(-1)) && fact.Constant == -item.Constant))
                    {
                        known = known.Add(fact.Plus(Of(-1)));
                    }
                }
            }

            return this with { Facts = known, Distinct = distinct };
        }

        private static Linear Of(long constant) => Linear.Of(constant);

        /// <summary>写了这些局部 / 形参（以及可能改了内存）之后：提到它们的事实、读到它们的值作废。</summary>
        public State Kill(Writes writes)
        {
            var kept = Rebind(writes);
            bool Stale(Linear linear) => Touches(writes, linear);
            return new State(
                kept.Facts.RemoveAll(Stale),
                kept.Values.Where(entry => !writes.Locals.Contains(entry.Key) && !Stale(entry.Value)).ToImmutableDictionary())
            {
                Distinct = kept.Distinct.RemoveAll(Stale),
                Minimums = kept.Minimums
                    .Where(entry => !Stale(Linear.Atom(entry.Key)) && !Stale(entry.Value.First) && !Stale(entry.Value.Second))
                    .ToImmutableDictionary()
            };
        }

        /// <summary>
        /// 作废之前：正好装着某个要作废的原子的局部（<c>n = this.count</c>、<c>a = b</c> 之后 n、a 没被改写）替那个原子留下事实——
        /// 改的是内存 / b，n、a 里还是那次读到的值，按它们说的事实照样成立（<c>n = this.count; if (n &lt; 1) return; Refresh(); for (i = 0; i != n; i++)</c>）。
        /// </summary>
        private State Rebind(Writes writes)
        {
            var holders = new Dictionary<string, string>(StringComparer.Ordinal);
            foreach (var (id, value) in Values)
            {
                if (value is { Constant: 0, Terms.Count: 1 }
                    && value.Terms.First() is { Value: 1, Key: var key }
                    && Touches(writes, Linear.Atom(key)))
                {
                    holders.TryAdd(key, "L" + id);
                }
            }

            if (holders.Count == 0)
            {
                return this;
            }

            Linear Rename(Linear linear)
            {
                if (!linear.Terms.Keys.Any(holders.ContainsKey))
                {
                    return linear;
                }

                var renamed = Linear.Of(linear.Constant);
                foreach (var (key, coefficient) in linear.Terms)
                {
                    renamed = renamed.Plus(Linear.Atom(holders.GetValueOrDefault(key, key)), coefficient);
                }

                return renamed;
            }

            var held = holders.Values.ToHashSet(StringComparer.Ordinal);
            return new State(
                Facts.Select(Rename).ToImmutableList(),
                Values.Where(entry => !held.Contains("L" + entry.Key)).ToImmutableDictionary(entry => entry.Key, entry => Rename(entry.Value)))
            {
                Distinct = Distinct,
                Minimums = Minimums
            };
        }
    }

    /// <summary>一段语句写到的局部、形参，与有没有可能改内存（调用、存储、分配）。</summary>
    internal sealed record Writes(HashSet<int> Locals, HashSet<int> Parameters, bool Memory)
    {
        public bool None => Locals.Count == 0 && Parameters.Count == 0 && !Memory;

        /// <summary>有调用或别的说不清写了什么的东西。没有时内存只被下面这些字段写和数组元素写改过（托管内存：写数组元素改不了字段，写字段 f 改不了别的字段）。</summary>
        public bool Unknown { get; init; }

        /// <summary>写过的字段名（值类型字段链上的每一层都算）。</summary>
        public HashSet<string> Fields { get; init; } = [];
    }

    /// <summary>线性式读到了被写的东西：提到被写的局部 / 形参，或者改了内存时读内存的原子。</summary>
    private static bool Touches(Writes writes, Linear linear) => linear.Terms.Keys.Any(key =>
        Mentions(key, writes.Locals)
        || MentionsParameter(key, writes.Parameters)
        || writes.Memory && IsMemory(key) && (writes.Unknown || ReadsField(key, writes.Fields)));

    private static bool MentionsParameter(string key, IReadOnlySet<int> parameters)
    {
        if (parameters.Count == 0 || !key.StartsWith('P') || key.Length < 2 || !char.IsDigit(key[1]))
        {
            return false;
        }

        var end = 1;
        while (end < key.Length && char.IsDigit(key[end]))
        {
            end++;
        }

        return int.TryParse(key.AsSpan(1, end - 1), out var index) && parameters.Contains(index);
    }

    /// <summary>原子键按 <c>.</c> 分段：段名是写过的字段，或者是 getter（不知道读哪个字段，有字段写就算）。</summary>
    private static bool ReadsField(string key, HashSet<string> fields) =>
        fields.Count > 0 && key.Split('.').Any(part => part.EndsWith("()", StringComparison.Ordinal) || fields.Contains(part));

    private static bool Mentions(string key, IReadOnlySet<int> locals) =>
        locals.Count > 0 && LocalIds(key).Any(locals.Contains);

    /// <summary>原子键里提到的局部编号（L 后跟编号，字段 / getter 的接收者链里也可能有）。</summary>
    private static IEnumerable<int> LocalIds(string key)
    {
        for (var index = 0; index < key.Length; index++)
        {
            if (key[index] != 'L' || index + 1 >= key.Length || !char.IsDigit(key[index + 1]) || index > 0 && char.IsLetterOrDigit(key[index - 1]))
            {
                continue;
            }

            var end = index + 1;
            while (end < key.Length && char.IsDigit(key[end]))
            {
                end++;
            }

            if (int.TryParse(key.AsSpan(index + 1, end - index - 1), out var id))
            {
                yield return id;
            }

            index = end - 1;
        }
    }

    /// <summary>读内存的原子（字段、getter）：调用 / 存储之后作废。数组长度不会变，接收者局部没被改写就还成立。</summary>
    private static bool IsMemory(string key) => key.Contains('.', StringComparison.Ordinal) && !IsArrayLengthOfLocal(key);

    private const string ArrayLengthAtom = "#Length";

    private static bool IsArrayLengthOfLocal(string key) =>
        key.EndsWith("." + ArrayLengthAtom, StringComparison.Ordinal) && key.IndexOf('.', StringComparison.Ordinal) == key.Length - ArrayLengthAtom.Length - 1;

    /// <param name="tail">落出这一块就到方法结束（方法体本身；尾位置 if 的两臂；后面紧跟 <c>return;</c> 的 if 的两臂）。</param>
    private (StructuredStatement.Block Block, State After) Block(StructuredStatement.Block block, State state, bool tail = false)
    {
        var changed = false;
        var statements = ImmutableArray.CreateBuilder<StructuredStatement>(block.Statements.Length);
        for (var index = 0; index < block.Statements.Length; index++)
        {
            var statement = block.Statements[index];
            // 尾位置：块的末句（块本身在尾位置），或者后面紧跟一句不带值的 return。
            var atTail = index == block.Statements.Length - 1
                ? tail
                : block.Statements[index + 1] is StructuredStatement.Semantic { Statement: SemanticStatement.Return { Value: null } };
            var (rewritten, after) = Statement(statement, state, atTail);
            changed |= !ReferenceEquals(rewritten, statement);
            // 去掉的守卫：臂里的语句摊回这一块。
            if (statement is StructuredStatement.If && rewritten is StructuredStatement.Block hoisted)
            {
                statements.AddRange(hoisted.Statements);
            }
            else
            {
                statements.Add(rewritten);
            }

            state = after;
        }

        return (changed ? block with { Statements = statements.ToImmutable() } : block, state);
    }

    private (StructuredStatement Statement, State After) Statement(StructuredStatement statement, State state, bool tail = false)
    {
        switch (statement)
        {
            case StructuredStatement.Label:
                return (statement, State.Empty);
            case StructuredStatement.Semantic semantic:
                return (statement, Semantic(semantic.Statement, state));
            case StructuredStatement.Block nested:
                return Block(nested, state, tail);
            case StructuredStatement.If conditional:
            {
                var (then, _) = Block(conditional.Then, state.With(Facts(conditional.Condition, negated: false, state.Values)), tail);
                StructuredStatement.Block? otherwise = conditional.Else is { } elseBlock
                    ? Block(elseBlock, state.With(Facts(conditional.Condition, negated: true, state.Values)), tail).Block
                    : null;
                if (otherwise is null && Unguarded(conditional.Condition, then, state) is { } hoisted)
                {
                    return (hoisted, Killed(state, conditional));
                }

                var rewritten = ReferenceEquals(then, conditional.Then) && ReferenceEquals(otherwise, conditional.Else)
                    ? conditional
                    : conditional with { Then = then, Else = otherwise };
                // then 臂落不出、没有 else：之后的同块语句只经由 ¬c 到达，状态就是 if 之前的（then 臂的写到不了这里）。
                if (conditional.Else is null && !FallsThrough(conditional.Then))
                {
                    return (rewritten, state.With(Facts(conditional.Condition, negated: true, state.Values)));
                }

                return (rewritten, Killed(state, conditional));
            }
            // 循环体从循环不变的事实开始：提到循环里（体、条件、初始化 / 迭代）写过的局部 / 形参，循环里有调用或存储时还有读内存的原子，
            // 这些事实与值去掉，剩下的在每一圈开头都成立（TrackTerrain.BuildMesh：外层循环里的内层 do-while 用到外层之前的 `num7 = Math.Max(1, num4)`）。
            case StructuredStatement.DoWhile loop:
            {
                var body = Block(loop.Body, Killed(state, loop)).Block;
                StructuredStatement rewritten = Implied(loop.Condition, state)
                    ? new StructuredStatement.While(loop.Condition, body, loop.Evidence)
                    : ReferenceEquals(body, loop.Body) ? loop : loop with { Body = body };
                return (rewritten, Killed(state, loop));
            }
            // while / for 的体只在条件刚测过成立时进入：体的开头除了循环不变的事实还有条件本身（SeaWaterPlane.AddGridIndices：
            // `for (i = 0; i < num; i++) { int j = 0; do { … j++; } while (num != j); }`，入口处由 i < num 与 i ≥ 0 推得 num ≠ 0）。
            case StructuredStatement.While loop:
            {
                var entry = Killed(state, loop);
                var body = Block(loop.Body, entry.With(Facts(loop.Condition, negated: false, entry.Values))).Block;
                var rewritten = ReferenceEquals(body, loop.Body) ? loop : loop with { Body = body };
                return (BottomTested(rewritten, state, tail) ?? rewritten, Killed(state, loop));
            }
            case StructuredStatement.For loop:
            {
                var entry = Killed(state, loop);
                var exit = ExactExit(loop, state);
                var inside = entry.With(Facts(exit ?? loop.Condition, negated: false, entry.Values));
                // 只往一个方向走的计数器（`i = e; …; i += c`，c > 0，体里不写 i，e 在循环里不变）：每一圈开头 i ≥ e（递减时 i ≤ e）。
                if (Step(loop) is { } step
                    && Linearize(loop.Initializer.Value, state.Values, 0) is { } initial
                    && !Touches(WritesOf(loop), initial))
                {
                    var counter = Linear.Atom("L" + step.Counter.Id);
                    inside = inside.With([step.Delta > 0 ? counter.Plus(initial, -1) : initial.Plus(counter, -1)]);
                }

                var body = Block(loop.Body, inside).Block;
                var rewritten = ReferenceEquals(body, loop.Body) ? loop : loop with { Body = body };
                return (exit is null ? rewritten : rewritten with { Condition = exit }, Killed(state, loop));
            }
            case StructuredStatement.ForEach loop:
            {
                var body = Block(loop.Body, Killed(state, loop)).Block;
                return (ReferenceEquals(body, loop.Body) ? loop : loop with { Body = body }, Killed(state, loop));
            }
            case StructuredStatement.Using scope:
            {
                var body = Block(scope.Body, State.Empty).Block;
                return (ReferenceEquals(body, scope.Body) ? scope : scope with { Body = body }, Killed(state, scope));
            }
            case StructuredStatement.Switch selection:
                return (selection with
                {
                    Cases = [.. selection.Cases.Select(item => item with { Body = Block(item.Body, State.Empty).Block })],
                    Default = Block(selection.Default, State.Empty).Block
                }, Killed(state, selection));
            case StructuredStatement.Try guarded:
                return (guarded with
                {
                    Body = Block(guarded.Body, State.Empty).Block,
                    Handler = Block(guarded.Handler, State.Empty).Block,
                    Catches = guarded.Catches.IsDefault
                        ? guarded.Catches
                        : [.. guarded.Catches.Select(c => c with { Body = Block(c.Body, State.Empty).Block })],
                    Finally = guarded.Finally is { } fin ? Block(fin, State.Empty).Block : null
                }, Killed(state, guarded));
            default:
                return (statement, Killed(state, statement));
        }
    }

    /// <summary>
    /// <c>if (G) { Q; while (C) B }</c>（没有 else）：G 与 C 在入口处（Q 之后）化成同一个线性式，Q 只是纯的局部赋值、它们的局部在 if 外不出现——
    /// 去掉 if 不改行为（G 不成立时 C 也不成立，循环不跑，Q 的结果没人看；G 读的东西 C 在入口照样读）。返回摊开后的块，否则 null。
    /// </summary>
    private StructuredStatement.Block? Unguarded(SemanticExpression guard, StructuredStatement.Block then, State state)
    {
        if (then.Statements is not [.. var prefix, StructuredStatement.While loop]
            || guard is not SemanticExpression.Binary { Operator: "<" or "<=" or ">" or ">=" } relation
            || loop.Condition is not SemanticExpression.Binary { Operator: "<" or "<=" or ">" or ">=" } test
            || Relation(relation.Left, relation.Operator, relation.Right, state.Values) is not { } expected)
        {
            return null;
        }

        var inside = state.With([expected]);
        foreach (var statement in prefix)
        {
            if (statement is not StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value } } assign
                || !PureValue(value)
                || mentions is null
                || StructuredExpressionWalk.All(then).Count(node => node is SemanticExpression.Local { Id: var id } && id == target.Id) != mentions.GetValueOrDefault(target.Id))
            {
                return null;
            }

            inside = Semantic(assign.Statement, inside);
        }

        return Relation(test.Left, test.Operator, test.Right, inside.Values) is { } entry
            && entry.SameTerms(expected)
            && entry.Constant == expected.Constant
                ? then
                : null;
    }

    /// <summary>
    /// 出口测试在体末的 <c>while (true)</c> 写成顶部测试：<c>while (true) { 体; if (C) 出口; v = v + d; }</c>，或两个寄存器的写法
    /// <c>while (true) { w = v + d; 体; if (C) 出口; v = w; }</c>（CoinsScreen.StepGemParticles：<c>num = count - 1; …; if (num &lt;= 0) return; count = num;</c>，
    /// 源码 <c>for (int i = gemParticles.Count - 1; i &gt;= 0; i--)</c>）。第 j 圈跑当且仅当上一圈的 C 不成立，上一圈的 v 是 j - d（w 就是 j），
    /// 所以顶部条件 T(j) = ¬C[v := j - d, w := j]。两种写法之间只差 v 的那一次更新，C 在两处读到的别的量一样。
    /// 顶部在入口多求一次：入口处 T 要由事实推出，推得出的线性比较里的字段 / getter 原子在这条路上已经读过（不会多抛异常），
    /// 调用推不出、只可能落在短路掉的另一支里（入口不求值）；以后每圈的 T 与原来的 C 之间只隔 v 的那次更新，读到的都一样。
    /// 判据：体里不写 v、w（除了 w 的那句定义），没有 continue、标签与 goto；
    /// 出口是 break，或是 return 且体里没有跳出这个循环的 break（return 挪到循环之后；循环在方法尾时不带值的 return 不用补）；入口处推得出 T(v)。
    /// 更新写成 <c>v = v + d</c>，后面的 for 识别才收得住。
    /// </summary>
    private StructuredStatement? BottomTested(StructuredStatement.While loop, State state, bool tail)
    {
        var statements = loop.Body.Statements;
        if (!IsTrue(loop.Condition)
            || statements.Length < 2
            || statements[^1] is not StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local counter, Value: var update } }
            || statements[^2] is not StructuredStatement.If { Else: null, Condition: var exitTest, Then.Statements: [var exit] } test
            || exit is not (StructuredStatement.Break or StructuredStatement.Semantic { Statement: SemanticStatement.Return }))
        {
            return null;
        }

        // 步长：v = v ± k，或 v = w 而体的第一句是 w = v ± k。
        SemanticExpression.Local? next = null;
        long? delta = Offset(update, counter.Id);
        if (delta is null
            && update is SemanticExpression.Local copied
            && statements[0] is StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local defined, Value: var step } }
            && defined.Id == copied.Id
            && defined.Id != counter.Id)
        {
            next = defined;
            delta = Offset(step, counter.Id);
        }

        if (delta is not { } d || d == long.MinValue)
        {
            return null;
        }

        var inner = StructuredStatementFactory.Block(statements[(next is null ? 0 : 1)..^2]);
        var writes = WritesOf(inner);
        if (writes.Locals.Contains(counter.Id)
            || next is not null && writes.Locals.Contains(next.Id)
            || LeavesBody(inner, exit is StructuredStatement.Break))
        {
            return null;
        }

        // 旋成顶部测试后，退出前会多跑一次 counter = counter + d：
        // - 若 exit 本身读 counter（如 `if (v <= 1) return v;`），多跑一次会让返回值差 d！
        // - 若 exit 是 break，循环结束后 counter 仍可能在后续语句或外层循环中被读到；
        //   仅当方法尾（不再落到后续语句）或 counter 除本循环与单次前驱赋值外不被读时才安全。
        if (StructuredExpressionWalk.All(exit).OfType<SemanticExpression.Local>().Any(l => l.Id == counter.Id || (next is not null && l.Id == next.Id)))
        {
            return null;
        }

        if (exit is StructuredStatement.Break && !tail)
        {
            return null;
        }

        var substitutions = new Dictionary<int, SemanticExpression> { [counter.Id] = Shifted(counter, -d) };
        if (next is not null)
        {
            substitutions[next.Id] = counter;
        }

        var top = Simplified(StructuredStatementFactory.Negate(ForLoopResugaringPass.Substitute(exitTest, substitutions)));
        if (!Implied(top, state))
        {
            return null;
        }

        var stepped = new SemanticStatement.Assign(counter, Shifted(counter, d), test.Evidence);
        var body = StructuredStatementFactory.Block(
            [.. statements[..^2], new StructuredStatement.Semantic(stepped, test.Evidence)]);
        var rotated = new StructuredStatement.While(top, body, loop.Evidence);
        // 循环在方法尾、出口是不带值的 return：落出循环就到方法结束，不另补 return（入口守卫才认得出是同一个条件、可以去掉）。
        return exit is StructuredStatement.Break
            || tail && exit is StructuredStatement.Semantic { Statement: SemanticStatement.Return { Value: null } }
                ? rotated
                : StructuredStatementFactory.Block([rotated, exit]);
    }

    private static bool IsTrue(SemanticExpression condition) =>
        condition is SemanticExpression.Constant { Value: true }
        || SemanticConstants.TryInt64(condition, out var value) && value != 0 && condition.Type is not TypeConstraint.Float;

    /// <summary>v = v ± k / v = k + v 的带符号步长（k 是非零整数常数）。</summary>
    private static long? Offset(SemanticExpression value, int counter) =>
        value switch
        {
            SemanticExpression.Binary { Operator: "+", Left: SemanticExpression.Local { Id: var id }, Right: var amount }
                when id == counter && IntegerConstant(amount) is { } k and not 0 => k,
            SemanticExpression.Binary { Operator: "-", Left: SemanticExpression.Local { Id: var id }, Right: var amount }
                when id == counter && IntegerConstant(amount) is { } k and not 0 => -k,
            SemanticExpression.Binary { Operator: "+", Left: var amount, Right: SemanticExpression.Local { Id: var id } }
                when id == counter && IntegerConstant(amount) is { } k and not 0 => k,
            _ => null
        };

    private static SemanticExpression Shifted(SemanticExpression.Local counter, long delta) =>
        delta == 0
            ? counter
            : delta == long.MinValue
                ? new SemanticExpression.Binary(
                    "+",
                    counter,
                    new SemanticExpression.Constant(counter.Type is TypeConstraint.Integer { Width: 64 } ? long.MinValue : (object)int.MinValue, counter.Type, counter.Evidence),
                    counter.Type,
                    counter.Evidence)
                : new SemanticExpression.Binary(
                    delta > 0 ? "+" : "-",
                    counter,
                    new SemanticExpression.Constant(counter.Type is TypeConstraint.Integer { Width: 64 } ? Math.Abs(delta) : (object)(int)Math.Abs(delta), counter.Type, counter.Evidence),
                    counter.Type,
                    counter.Evidence);

    /// <summary><c>(v ± c1) op c2</c> → <c>v op (c2 ∓ c1)</c>；<c>v &gt; -1</c> → <c>v &gt;= 0</c>。别的形状原样。</summary>
    private static SemanticExpression Simplified(SemanticExpression condition)
    {
        if (condition is not SemanticExpression.Binary { Operator: "<" or "<=" or ">" or ">=" or "==" or "!=" } compare
            || IsUnsigned(compare.Left)
            || IsUnsigned(compare.Right)
            || IntegerConstant(compare.Right) is not { } right
            || compare.Right is not SemanticExpression.Constant constant)
        {
            return condition;
        }

        SemanticExpression left;
        long bound;
        if (compare.Left is SemanticExpression.Binary { Operator: "+" or "-", Left: SemanticExpression.Local local, Right: var amount } shift
            && !IsUnsigned(local)
            && IntegerConstant(amount) is { } k)
        {
            try
            {
                bound = checked(right - (shift.Operator == "+" ? k : -k));
            }
            catch (OverflowException)
            {
                return condition;
            }

            if (local.Type is TypeConstraint.Integer { Width: 32 } && (bound < int.MinValue || bound > int.MaxValue))
            {
                return condition;
            }

            left = local;
        }
        else
        {
            left = compare.Left;
            bound = right;
        }
        var op = compare.Operator;
        if (op == ">" && bound == -1)
        {
            (op, bound) = (">=", 0);
        }

        return ReferenceEquals(left, compare.Left) && bound == right && op == compare.Operator
            ? condition
            : compare with { Operator = op, Left = left, Right = constant with { Value = constant.Value is long ? bound : (object)(int)bound } };
    }

    /// <summary>体里有跳出这个循环的 continue（以及有 return 出口时的 break）、标签或 goto：顶部测试的写法改变它们的去向。</summary>
    private static bool LeavesBody(StructuredStatement statement, bool breakAllowed) =>
        statement switch
        {
            StructuredStatement.Continue or StructuredStatement.Label or StructuredStatement.Goto => true,
            StructuredStatement.Break => !breakAllowed,
            StructuredStatement.Block block => block.Statements.Any(child => LeavesBody(child, breakAllowed)),
            StructuredStatement.If conditional => LeavesBody(conditional.Then, breakAllowed)
                || conditional.Else is { } otherwise && LeavesBody(otherwise, breakAllowed),
            StructuredStatement.Try guarded => LeavesBody(guarded.Body, breakAllowed)
                || (!guarded.Handler.Statements.IsDefaultOrEmpty && LeavesBody(guarded.Handler, breakAllowed))
                || guarded.AllCatches().Any(clause => LeavesBody(clause.Body, breakAllowed))
                || guarded.EffectiveFinally is { } @finally && LeavesBody(@finally, breakAllowed),
            StructuredStatement.Using scope => LeavesBody(scope.Body, breakAllowed),
            // 内层循环 / switch 里的 break、continue 是它们自己的；标签与 goto 照样不认。
            StructuredStatement.While or StructuredStatement.DoWhile or StructuredStatement.For or StructuredStatement.ForEach or StructuredStatement.Switch =>
                HasLabelOrGoto(statement),
            _ => false
        };

    private static bool HasLabelOrGoto(StructuredStatement statement) =>
        statement is StructuredStatement.Label or StructuredStatement.Goto
        || (statement is StructuredStatement.Block block
            ? block.Statements.Any(HasLabelOrGoto)
            : StructuredBlocks.Children(statement).Any(HasLabelOrGoto));

    /// <summary>for 的计数器与步长：初值写给局部 i、步进是 <c>i = i ± c</c> / <c>i = c + i</c>（c 是非零整数常数）、体里不写 i。</summary>
    private static (SemanticExpression.Local Counter, long Delta)? Step(StructuredStatement.For loop)
    {
        if (loop.Initializer.Target is not SemanticExpression.Local counter
            || loop.Iterator.Target is not SemanticExpression.Local { Id: var stepped }
            || stepped != counter.Id)
        {
            return null;
        }

        long? delta = loop.Iterator.Value switch
        {
            SemanticExpression.Binary { Operator: "+", Left: SemanticExpression.Local { Id: var id }, Right: var amount }
                when id == counter.Id && IntegerConstant(amount) is { } value => value,
            SemanticExpression.Binary { Operator: "-", Left: SemanticExpression.Local { Id: var id }, Right: var amount }
                when id == counter.Id && IntegerConstant(amount) is { } value => -value,
            SemanticExpression.Binary { Operator: "+", Left: var amount, Right: SemanticExpression.Local { Id: var id } }
                when id == counter.Id && IntegerConstant(amount) is { } value => value,
            _ => null
        };
        return delta is { } step and not 0 && !WritesOf(loop.Body).Locals.Contains(counter.Id)
            ? (counter, step)
            : null;
    }

    private static long? IntegerConstant(SemanticExpression expression) =>
        expression.Type is not TypeConstraint.Float && SemanticConstants.TryInt64(expression, out var value) ? value : null;

    /// <summary>
    /// LFTR 写成的出口 <c>i != B</c> 写回源码的 <c>i &lt; B</c>（递减时 <c>i &gt; B</c>）。LLVM 只在算得出趟数时把 <c>i &lt; B</c> 换成
    /// <c>i != B</c>（IndVarSimplify 的 LFTR），那时首轮就有 i ≤ B。步长是 ±1、体里不写 i、B 在循环里不变（可线性化：只有局部、形参、
    /// 字段与纯 getter 读，循环里改了内存时字段读不算不变）时，每一圈开头都有 i ≤ B，两种写法逐圈同真同假。
    /// 判据：循环入口（初值代进去之后）推得出 B - i ≥ 0（递减时 i - B ≥ 0）。计数器写在左边（<c>num != j</c> → <c>j &lt; num</c>）。
    /// </summary>
    private static SemanticExpression? ExactExit(StructuredStatement.For loop, State before)
    {
        if (Step(loop) is not { Delta: 1 or -1 } step
            || loop.Condition is not SemanticExpression.Binary { Operator: "!=" } test)
        {
            return null;
        }

        var bound = test.Left is SemanticExpression.Local { Id: var left } && left == step.Counter.Id
            ? test.Right
            : test.Right is SemanticExpression.Local { Id: var right } && right == step.Counter.Id
                ? test.Left
                : null;
        var writes = WritesOf(loop);
        var killed = Killed(before, loop);
        if (bound is SemanticExpression.Unary { Operator: "zero_extend", Operand: var inner }
            && !IsUnsigned(inner)
            && !IsFloat(inner)
            && Linearize(inner, killed.Values, 0, killed) is { } innerLinear
            && Proved(innerLinear, killed, killed.Minimums))
        {
            bound = inner;
        }

        var start = Semantic(loop.Initializer, before);
        if (bound is null
            || SemanticExpressionWalk.All(bound).Any(node => node is SemanticExpression.Local { Id: var id } && id == step.Counter.Id)
            || Linearize(bound, killed.Values, 0, killed) is not { } limit
            || Touches(writes, limit)
            || !ImpliedRelation(step.Counter, step.Delta > 0 ? "<=" : ">=", bound, start))
        {
            return null;
        }

        // 倒数到 -1 为止就是源码惯用的 i >= 0（i > -1 与它等价）。
        return step.Delta < 0 && bound is SemanticExpression.Constant { Value: int or long } minusOne && IntegerConstant(bound) == -1
            ? test with { Operator = ">=", Left = step.Counter, Right = minusOne with { Value = minusOne.Value is int ? 0 : 0L } }
            : test with { Operator = step.Delta > 0 ? "<" : ">", Left = step.Counter, Right = bound };
    }

    /// <summary>不抛异常、没有副作用的值：局部、形参、常量、this / 常量静态字段与它们的（非除法、非自增）运算。</summary>
    private static bool PureValue(SemanticExpression value) =>
        SemanticExpressionWalk.All(value).All(node => node switch
        {
            SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Constant => true,
            SemanticExpression.Binary binary => binary.Operator is not ("/" or "%" or "/u" or "%u"),
            SemanticExpression.Unary unary => unary.Operator is not ("pre_inc" or "post_inc" or "pre_dec" or "post_dec" or "cast" or "unbox" or "box"),
            SemanticExpression.Field { IsStatic: true, Receiver: null } field => KnownPureCalls.IsConstantField(field),
            SemanticExpression.Field { Receiver: SemanticExpression.Parameter { Index: -1 } } => true,
            _ => false
        });

    /// <summary>一句语义语句之后：赋给局部的记下值（按赋值之前的状态展开），写到的局部与（调用 / 存储时）内存作废。</summary>
    private static State Semantic(SemanticStatement statement, State state)
    {
        var after = Killed(state, new StructuredStatement.Semantic(statement, statement.Evidence));
        if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value }
            && Linearize(value, state.Values, 0) is { } known)
        {
            after = after with { Values = after.Values.SetItem(target.Id, known) };
        }

        // Math.Max(a, b) 不小于 a、b，Math.Min(a, b) 不大于 a、b（System.Math 的整数重载）：记成此处成立的事实
        // （TrackTerrain.BuildMesh 的 `num7 = Math.Max(1, num4); … do { … num12++; } while (num7 != num12);` 入口处推得出 0 < num7）。
        // 实参按赋值之前的状态展开（它们在写 L 之前求值）。
        if (statement is SemanticStatement.Assign
            {
                Target: SemanticExpression.Local bounded,
                Value: SemanticExpression.Call
                {
                    Method: { DeclaringType: { Namespace: "System", Name: "Math" }, Name: var name },
                    Arguments: [var first, var second]
                }
            }
            && name is "Max" or "Min"
            && bounded.Type is TypeConstraint.Integer { Width: > 1, Signedness: not Signedness.Unsigned }
            && Linearize(bounded, after.Values, 0) is { } result)
        {
            foreach (var argument in new[] { first, second })
            {
                if (Linearize(argument, state.Values, 0) is { } bound)
                {
                    after = after.With([name == "Max" ? result.Plus(bound, -1) : bound.Plus(result, -1)]);
                }
            }

            if (name == "Min"
                && result is { Constant: 0, Terms.Count: 1 }
                && result.Terms.First() is { Value: 1, Key: var minimum }
                && Linearize(first, state.Values, 0) is { } low
                && Linearize(second, state.Values, 0) is { } high)
            {
                after = after with { Minimums = after.Minimums.SetItem(minimum, (low, high)) };
            }
        }

        // new T[n] 的长度就是 n，之后不会变。
        if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local array, Value: SemanticExpression.NewArray { Rank: 1, Length: var length } }
            && Linearize(length, state.Values, 0) is { } size)
        {
            var atom = Linear.Atom("L" + array.Id + "." + ArrayLengthAtom);
            after = after.With([atom.Plus(size, -1), size.Plus(atom, -1)]);
        }

        return after;
    }

    private static State Killed(State state, StructuredStatement statement)
    {
        var writes = WritesOf(statement);
        return writes.None ? state : state.Kill(writes);
    }

    internal static Writes WritesOf(StructuredStatement statement)
    {
        var written = new HashSet<int>();
        var parameters = new HashSet<int>();
        var fields = new HashSet<string>(StringComparer.Ordinal);
        var unknown = false;
        var elements = false;
        // 零值占位（Default / Uninitialized：作用域提升补的声明、结构体清零）只是个值，不碰内存；分配出来的新数组也碰不到已有的东西。
        foreach (var node in StructuredExpressionWalk.All(statement))
        {
            unknown |= node is SemanticExpression.Call call && !InlinedAccessorPurity.IsPureLoad(call) && !ValueFunctionTemplates.IsMath(call)
                || node is SemanticExpression.NewObject
                || node is SemanticExpression.RuntimeIntrinsic intrinsic
                    && !intrinsic.Name.StartsWith("arm64.", StringComparison.Ordinal)
                    && !intrinsic.Name.StartsWith("ssa.", StringComparison.Ordinal)
                    && intrinsic.Name is not ("Default" or "Uninitialized");
        }

        Collect(statement, written, parameters, fields, ref unknown, ref elements);
        return new Writes(written, parameters, unknown || elements || fields.Count > 0) { Unknown = unknown, Fields = fields };
    }

    /// <summary>写到的局部与形参（整句赋值、按引用传出、循环 / using / catch 声明的变量）与有没有存储（字段 / 元素 / 未知存储）。</summary>
    private static void Collect(StructuredStatement statement, HashSet<int> written, HashSet<int> parameters, HashSet<string> fields, ref bool unknown, ref bool elements)
    {
        foreach (var node in StructuredExpressionWalk.All(statement))
        {
            if (node is SemanticExpression.Call call)
            {
                if (call.StructureReturn is { } callSret)
                {
                    if (AnyRoot(callSret) is SemanticExpression.Local sretLocal)
                    {
                        written.Add(sretLocal.Id);
                    }
                    else if (AnyRoot(callSret) is SemanticExpression.Parameter { Index: >= 0 } sretParam)
                    {
                        parameters.Add(sretParam.Index);
                    }
                }

                var unresolved = call.Method is null && call.ParameterTypes.IsDefaultOrEmpty;
                for (var index = 0; index < call.Arguments.Length; index++)
                {
                    if (!unresolved
                        && (call.ParameterTypes.IsDefaultOrEmpty
                            || index >= call.ParameterTypes.Length
                            || call.ParameterTypes[index] is not TypeConstraint.ManagedByRef))
                    {
                        continue;
                    }

                    if (AnyRoot(call.Arguments[index]) is SemanticExpression.Local passed)
                    {
                        written.Add(passed.Id);
                    }
                    else if (AnyRoot(call.Arguments[index]) is SemanticExpression.Parameter { Index: >= 0 } passedParameter)
                    {
                        parameters.Add(passedParameter.Index);
                    }
                }
            }
            else if (node is SemanticExpression.NewObject created)
            {
                for (var index = 0; index < created.Arguments.Length; index++)
                {
                    var isByRef = !created.ParameterTypes.IsDefaultOrEmpty && index < created.ParameterTypes.Length
                        ? created.ParameterTypes[index] is TypeConstraint.ManagedByRef
                        : created.Arguments[index].Type is TypeConstraint.ManagedByRef;
                    if (!isByRef)
                    {
                        continue;
                    }

                    if (AnyRoot(created.Arguments[index]) is SemanticExpression.Local passed)
                    {
                        written.Add(passed.Id);
                    }
                    else if (AnyRoot(created.Arguments[index]) is SemanticExpression.Parameter { Index: >= 0 } passedParameter)
                    {
                        parameters.Add(passedParameter.Index);
                    }
                }
            }
            else if (node is SemanticExpression.Unary unary
                && (SemanticAliasing.IsMutatingUnary(unary) || SemanticAliasing.IsAddressTakenUnary(unary)))
            {
                if (AnyRoot(unary.Operand) is SemanticExpression.Local incLocal)
                {
                    written.Add(incLocal.Id);
                }
                else if (AnyRoot(unary.Operand) is SemanticExpression.Parameter { Index: >= 0 } incParam)
                {
                    parameters.Add(incParam.Index);
                }
                else
                {
                    unknown = true;
                }
            }
            else if (node is SemanticExpression.AddressOf addr)
            {
                if (AnyRoot(addr.Target) is SemanticExpression.Local addrLocal)
                {
                    written.Add(addrLocal.Id);
                }
                else if (AnyRoot(addr.Target) is SemanticExpression.Parameter { Index: >= 0 } addrParam)
                {
                    parameters.Add(addrParam.Index);
                }

                unknown = true;
            }
            else if (node is SemanticExpression.RuntimeIntrinsic intrinsic
                && (intrinsic.Name == "address_of" || intrinsic.Name.StartsWith("atomic.", StringComparison.Ordinal) || intrinsic.Name.StartsWith("store.", StringComparison.Ordinal)))
            {
                foreach (var arg in intrinsic.Arguments)
                {
                    if (AnyRoot(arg) is SemanticExpression.Local intLocal)
                    {
                        written.Add(intLocal.Id);
                    }
                    else if (AnyRoot(arg) is SemanticExpression.Parameter { Index: >= 0 } intParam)
                    {
                        parameters.Add(intParam.Index);
                    }
                }

                unknown = true;
            }
            else if (node is SemanticExpression.Lambda lambda)
            {
                foreach (var captured in SemanticExpressionWalk.All(lambda))
                {
                    if (captured is SemanticExpression.Local capLocal)
                    {
                        written.Add(capLocal.Id);
                    }
                    else if (captured is SemanticExpression.Parameter { Index: >= 0 } capParam)
                    {
                        parameters.Add(capParam.Index);
                    }
                }
            }
        }

        foreach (var semantic in Semantics(statement))
        {
            switch (semantic)
            {
                case SemanticStatement.Assign { Target: SemanticExpression.Local local }:
                    written.Add(local.Id);
                    break;
                case SemanticStatement.Assign { Target: SemanticExpression.Parameter { Index: >= 0 } parameter }:
                    parameters.Add(parameter.Index);
                    break;
                case SemanticStatement.Assign { Target: var target }:
                    for (var path = target; ; path = ((SemanticExpression.Field)path).Receiver!)
                    {
                        if (path is SemanticExpression.ArrayElement)
                        {
                            elements = true;
                            break;
                        }

                        if (path is not SemanticExpression.Field { Receiver: not null } field)
                        {
                            if (path is SemanticExpression.Field { Key.Name: var staticField })
                            {
                                fields.Add(staticField);
                            }
                            else if (path is not (SemanticExpression.Local or SemanticExpression.Parameter))
                            {
                                unknown = true;
                            }

                            break;
                        }

                        fields.Add(field.Key.Name);
                    }

                    break;
                case SemanticStatement.StoreIntrinsic:
                    unknown = true;
                    break;
            }
        }

        switch (statement)
        {
            case StructuredStatement.ForEach { Item: { } item }:
                written.Add(item.Id);
                break;
            case StructuredStatement.Using scope:
                written.Add(scope.Resource.Id);
                break;
            case StructuredStatement.Try guarded:
                if (guarded.Exception is { } exception)
                {
                    written.Add(exception.Id);
                }

                if (!guarded.Catches.IsDefaultOrEmpty)
                {
                    foreach (var clause in guarded.Catches)
                    {
                        if (clause.Exception is { } clauseEx)
                        {
                            written.Add(clauseEx.Id);
                        }
                    }
                }

                break;
        }

        foreach (var child in Children(statement))
        {
            Collect(child, written, parameters, fields, ref unknown, ref elements);
        }
    }

    private static IEnumerable<SemanticStatement> Semantics(StructuredStatement statement) =>
        statement switch
        {
            StructuredStatement.Semantic semantic => [semantic.Statement],
            StructuredStatement.For loop => ForSemantics(loop),
            _ => []
        };

    private static IEnumerable<SemanticStatement> ForSemantics(StructuredStatement.For loop)
    {
        yield return loop.Initializer;
        if (!loop.ExtraInitializers.IsDefaultOrEmpty)
        {
            foreach (var extra in loop.ExtraInitializers)
            {
                yield return extra;
            }
        }

        yield return loop.Iterator;
        if (!loop.ExtraIterators.IsDefaultOrEmpty)
        {
            foreach (var extra in loop.ExtraIterators)
            {
                yield return extra;
            }
        }
    }

    internal static IEnumerable<StructuredStatement> Children(StructuredStatement statement) =>
        statement switch
        {
            StructuredStatement.Block block => block.Statements,
            StructuredStatement.If conditional => conditional.Else is { } otherwise ? [conditional.Then, otherwise] : [conditional.Then],
            StructuredStatement.While loop => [loop.Body],
            StructuredStatement.DoWhile loop => [loop.Body],
            StructuredStatement.For loop => [loop.Body],
            StructuredStatement.ForEach loop => [loop.Body],
            StructuredStatement.Using scope => [scope.Body],
            StructuredStatement.Switch selection => [.. selection.Cases.Select(item => (StructuredStatement)item.Body), selection.Default],
            StructuredStatement.Try guarded => TryChildren(guarded),
            _ => []
        };

    private static SemanticExpression? AnyRoot(SemanticExpression? expression) =>
        SemanticAliasing.UnwrapAddressRoot(expression) is SemanticExpression.Parameter { Index: < 0 }
            ? null
            : SemanticAliasing.UnwrapAddressRoot(expression);

    private static IEnumerable<StructuredStatement> TryChildren(StructuredStatement.Try guarded)
    {
        yield return guarded.Body;
        if (!guarded.Catches.IsDefaultOrEmpty)
        {
            foreach (var clause in guarded.Catches)
            {
                yield return clause.Body;
            }
        }

        if (!guarded.Handler.Statements.IsDefaultOrEmpty)
        {
            yield return guarded.Handler;
        }

        if (guarded.Finally is { } fin && !ReferenceEquals(fin, guarded.Handler))
        {
            yield return fin;
        }
    }

    /// <summary>条件在 c 成立（<paramref name="negated"/> 为假）或不成立时给出的事实。</summary>
    private static IEnumerable<Linear> Facts(SemanticExpression condition, bool negated, ImmutableDictionary<int, Linear> values)
    {
        switch (condition)
        {
            case SemanticExpression.Unary { Operator: "!", Operand: var operand }:
                return Facts(operand, !negated, values);
            case SemanticExpression.Binary { Operator: "&&" } both when !negated:
                return Facts(both.Left, false, values).Concat(Facts(both.Right, false, values));
            case SemanticExpression.Binary { Operator: "||" } either when negated:
                return Facts(either.Left, true, values).Concat(Facts(either.Right, true, values));
            case SemanticExpression.Binary { Operator: "==" or "!=" } equality
                when equality.Operator == "==" != negated
                    && Relation(equality.Left, ">=", equality.Right, values) is { } atLeast
                    && Relation(equality.Left, "<=", equality.Right, values) is { } atMost:
                return [atLeast, atMost];
            case SemanticExpression.Binary { Operator: "==" or "!=" } inequality
                when inequality.Operator == "==" == negated
                    && Relation(inequality.Left, ">=", inequality.Right, values) is { } difference:
                return [difference with { NonZero = true }];
            case SemanticExpression.Binary { Operator: "<" or "<=" or ">" or ">=" } relation
                when Relation(relation.Left, negated ? Negate(relation.Operator) : relation.Operator, relation.Right, values) is { } fact:
                return [fact];
            default:
                return [];
        }
    }

    private static string Negate(string op) => op switch
    {
        "<" => ">=",
        "<=" => ">",
        ">" => "<=",
        _ => "<"
    };

    /// <summary><c>a op b</c>（有符号整数）写成 L ≥ 0：<c>a &lt; b</c> ⇔ <c>b - a - 1 ≥ 0</c>，余类推。</summary>
    private static Linear? Relation(SemanticExpression left, string op, SemanticExpression right, ImmutableDictionary<int, Linear> values, State? state = null)
    {
        if (IsUnsigned(left) || IsUnsigned(right) || IsFloat(left) || IsFloat(right)
            || Linearize(left, values, 0, state) is not { } a
            || Linearize(right, values, 0, state) is not { } b)
        {
            return null;
        }

        return op switch
        {
            "<" => b.TryPlus(a, -1)?.TryPlus(Linear.Of(-1)),
            "<=" => b.TryPlus(a, -1),
            ">" => a.TryPlus(b, -1)?.TryPlus(Linear.Of(-1)),
            ">=" => a.TryPlus(b, -1),
            _ => null
        };
    }

    /// <summary>
    /// 此处（循环入口）条件必定成立：每个合取项都被某条事实推出，或展开后是成立的常量。LFTR 写成的 <c>i != n</c> 出口，
    /// 入口处推得出 <c>i &lt; n</c> 或 <c>i &gt; n</c> 就成立（<c>if (n &lt; 1) return; i = 0; do … while (i != n)</c>）。
    /// </summary>
    private static bool Implied(SemanticExpression condition, State state) =>
        condition switch
        {
            SemanticExpression.Binary { Operator: "&&" } both => Implied(both.Left, state) && Implied(both.Right, state),
            SemanticExpression.Binary { Operator: "||" } either => Implied(either.Left, state) || Implied(either.Right, state),
            SemanticExpression.Binary { Operator: "<" or "<=" or ">" or ">=" } relation =>
                ImpliedRelation(relation.Left, relation.Operator, relation.Right, state),
            SemanticExpression.Binary { Operator: "!=" } distinct =>
                ImpliedRelation(distinct.Left, "<", distinct.Right, state) || ImpliedRelation(distinct.Left, ">", distinct.Right, state),
            _ => false
        };

    private static bool ImpliedRelation(SemanticExpression left, string op, SemanticExpression right, State state) =>
        Relation(left, op, right, state.Values, state) is { } goal && Proved(goal, state, state.Minimums);

    private static bool Proved(Linear goal, State state, ImmutableDictionary<string, (Linear First, Linear Second)> minimums)
    {
        if (goal.Terms.Count == 0)
        {
            return goal.Constant >= 0;
        }

        if (Covers(goal, state.Facts))
        {
            return true;
        }

        // 要 Min(a, b) 不小于什么，a、b 都不小于它就够了（<c>num = Min(8, count); if (count &gt;= 1) … while (i != num)</c>）。
        foreach (var (key, (first, second)) in minimums)
        {
            if (goal.Terms.GetValueOrDefault(key) == 1)
            {
                var rest = goal.Plus(Linear.Atom(key), -1);
                var others = minimums.Remove(key);
                return Proved(rest.Plus(first), state, others) && Proved(rest.Plus(second), state, others);
            }
        }

        return false;
    }

    /// <summary>
    /// 某条事实、或两条事实之和与目标是同一线性式且常数不大于目标的常数（F ≥ 0、F1 + F2 ≥ 0 都推出 F + d ≥ 0，d ≥ 0）：
    /// 外层 for 的 <c>i &lt; num</c>（num - i - 1 ≥ 0）与 <c>i ≥ 0</c> 加起来就是 num - 1 ≥ 0。
    /// </summary>
    private static bool Covers(Linear goal, ImmutableList<Linear> facts)
    {
        if (facts.Any(fact => fact.SameTerms(goal) && goal.Constant >= fact.Constant))
        {
            return true;
        }

        for (var first = 0; first < facts.Count; first++)
        {
            for (var second = first + 1; second < facts.Count; second++)
            {
                if (facts[first].TryPlus(facts[second]) is { } sum
                    && sum.SameTerms(goal)
                    && goal.Constant >= sum.Constant)
                {
                    return true;
                }
            }
        }

        return false;
    }

    private static Linear? Linearize(
        SemanticExpression expression,
        ImmutableDictionary<int, Linear> values,
        int depth,
        State? state = null)
    {
        if (depth > 8)
        {
            return null;
        }

        if (SemanticConstants.TryInt64(expression, out var constant) && expression.Type is not TypeConstraint.Float)
        {
            return Linear.Of(constant);
        }

        switch (expression)
        {
            case SemanticExpression.Local local:
                return values.TryGetValue(local.Id, out var known) ? known : IsInteger(local) ? Linear.Atom("L" + local.Id) : null;
            case SemanticExpression.Parameter { Index: >= 0 } parameter when IsInteger(parameter):
                return Linear.Atom("P" + parameter.Index);
            case SemanticExpression.Unary { Operator: "sign_extend" or "int_convert" or "cast", Operand: var inner } unary
                when unary.Type is TypeConstraint.Integer { Signedness: not Signedness.Unsigned } dstInt
                    && !IsUnsigned(inner)
                    && !IsFloat(inner)
                    && (inner.Type is not TypeConstraint.Integer srcInt || (!srcInt.IsCharacter && dstInt.Width >= srcInt.Width)):
                return Linearize(inner, values, depth + 1, state);
            case SemanticExpression.Unary { Operator: "zero_extend", Operand: var inner }
                when (inner.Type is TypeConstraint.Integer { Width: < 32, Signedness: Signedness.Unsigned, IsCharacter: false }
                        or TypeConstraint.Integer { Width: 16, IsCharacter: true })
                    || (state is not null
                        && !IsUnsigned(inner)
                        && !IsFloat(inner)
                        && Linearize(inner, state.Values, depth + 1, state) is { } innerLinear
                        && Proved(innerLinear, state, state.Minimums)):
                return Linearize(inner, values, depth + 1, state);
            // 数组长度按 64 位读进来再截成 int（<c>(int)arr.Length</c>）：值不变。
            case SemanticExpression.Unary { Operator: "truncate", Operand: var length, Type: TypeConstraint.Integer { Width: >= 32, Signedness: not Signedness.Unsigned } } when IsArrayLength(length):
                return Linearize(length, values, depth + 1, state);
            case SemanticExpression.Unary { Operator: "-" or "neg", Operand: var negated }:
                return Linearize(negated, values, depth + 1, state)?.TryScale(-1);
            case SemanticExpression.Binary { Operator: "+" or "-" } sum
                when Linearize(sum.Left, values, depth + 1, state) is { } left && Linearize(sum.Right, values, depth + 1, state) is { } right:
                return left.TryPlus(right, sum.Operator == "+" ? 1 : -1);
            case SemanticExpression.Binary { Operator: "*" } product
                when SemanticConstants.TryInt64(product.Right, out var factor) && Linearize(product.Left, values, depth + 1, state) is { } scaled:
                return scaled.TryScale(factor);
            case SemanticExpression.Binary { Operator: "*" } product
                when SemanticConstants.TryInt64(product.Left, out var factor) && Linearize(product.Right, values, depth + 1, state) is { } scaled:
                return scaled.TryScale(factor);
            case SemanticExpression.Field or SemanticExpression.Call when IsInteger(expression) && AtomKey(expression) is { } key:
                return Linear.Atom(key);
            default:
                return null;
        }
    }

    /// <summary>字段读与内联 getter 的原子键：接收者链按结构写（局部 L 编号、形参 P 下标、this、静态声明类型）。</summary>
    private static string? AtomKey(SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.Local local => "L" + local.Id,
            SemanticExpression.Parameter { Index: -1 } => "this",
            SemanticExpression.Parameter parameter => "P" + parameter.Index,
            SemanticExpression.Field { IsStatic: true, Receiver: null } field => "S:" + field.Key.DeclaringType.Namespace + "." + field.Key.DeclaringType.Name + "." + field.Key.Name,
            SemanticExpression.Field { Key.Name: "Length", Receiver: { } receiver } when ManagedArrayType.IsArray(receiver.Type) && AtomKey(receiver) is { } array => array + "." + ArrayLengthAtom,
            SemanticExpression.Field { Receiver: { } receiver } field when AtomKey(receiver) is { } owner => owner + "." + field.Key.Name,
            SemanticExpression.Call { Receiver: { } receiver } call when InlinedAccessorPurity.IsPureLoad(call) && AtomKey(receiver) is { } owner =>
                owner + "." + (call.Method?.Name ?? call.DisplayName) + "()",
            _ => null
        };

    private static bool IsInteger(SemanticExpression expression) =>
        expression.Type is TypeConstraint.Integer { Width: > 1 };

    /// <summary>常数的类型只是立即数的写法（<c>cmp w8, #2</c> 的 2 常定成无符号）：比较有没有符号看运算符和另一边。</summary>
    private static bool IsUnsigned(SemanticExpression expression) =>
        expression is not SemanticExpression.Constant
        && !IsArrayLength(expression)
        && expression.Type is TypeConstraint.Integer { Signedness: Signedness.Unsigned };

    /// <summary>数组长度按 uint 读进来（max_length），值是非负的 int。</summary>
    private static bool IsArrayLength(SemanticExpression expression) =>
        expression is SemanticExpression.Field { Key.Name: "Length", Receiver: { } receiver } && ManagedArrayType.IsArray(receiver.Type);

    private static bool IsFloat(SemanticExpression expression) =>
        expression.Type is TypeConstraint.Float || expression is SemanticExpression.Constant { Value: float or double };

    /// <summary>块能不能正常落出。</summary>
    private static bool FallsThrough(StructuredStatement.Block block) =>
        StructuredContinuation.CanCompleteNormally(block);
}
