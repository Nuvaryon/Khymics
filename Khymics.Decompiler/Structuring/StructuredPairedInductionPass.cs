using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 与下标并行走的字节偏移写回下标。LLVM 的强度削弱给 <c>arr[i]</c> 另起一个每圈加一个元素宽的偏移 p，下标 i 只留给循环条件：
/// CardsObject 的 <c>p = 32; i = -1; while (true) { i++; if (i &gt;= _cards.Length) break; OpenCard(_cards[(int)((p - 32) / 24)].CardObject); p += 24; }</c>，
/// 源码 <c>for (int i = 0; i &lt; _cards.Length; i++) OpenCard(_cards[i].CardObject);</c>。
///
/// p 与 i 在循环里各只在顶层写一次（<c>p = p + a</c>、<c>i = i ± 1</c>，常数步长），循环前同一块里最近的写是常数初值，循环里没有
/// 标签（别处带着别的值跳进来），continue 不跳过步进（它所在那句之后没有步进；for 的步进照走），也没有 lambda 读它们。
/// goto 只会跳出（里面没有标签），与 break 一样不碍事。于是每圈同一位置上两者走过的步数只差这一圈里谁先走：
/// 第 u 句里 n_p = n_i + [p 的步进在 u 之前] − [i 的步进在 u 之前]（条件在每圈开头或结尾求值，差为 0），
/// <c>(p − c) / |a|</c>（|a| 是 2 的幂时也写成 <c>&gt;&gt;</c>）就是 i 的仿射式 <c>±i + K</c>——初值之差 p0 − c 被 |a| 整除时才算，
/// 那样每一圈 p − c 都是 |a| 的整数倍，除法是精确的。与常数比相等的 <c>p == K</c>（LSR 把 <c>i == 0</c> 也改成了比偏移）同样写成比 i。写回之后 p 只剩初值和步进时一并删掉。判据只看初值、步长、语句次序和用法，不看名字。
/// <para>
/// 同步走的拷贝计数器 d 同理：与 i 步长相同、各在顶层走一次，进循环时 d − i 是循环里不变的 K（循环前 <c>d = i + E</c>，或 <c>d = E</c> 而 i 的初值是常数 c，
/// K = E − c；E 只读常量、形参与循环里不写的局部），第 u 句处 d 就是 <c>i + K + a·Δ(u)</c>。CameraBloom 的
/// <c>num5 = num4 + 1; while (num4 &gt;= 0) { num6 = num5; num5--; …; num4--; }</c> 成 <c>num6 = num4 + 1</c>（源码 <c>bloomPyramid[i + 1]</c>），
/// 高半字计数器写回之后的 TMP_TextSelector_A <c>index = first; for (i = 0; …; i++) { …info[index]…; index++; }</c> 成 <c>info[first + i]</c>。
/// </para>
/// </summary>
public sealed class StructuredPairedInductionPass : IStructuredResugaringPass
{
    public StructuredStatement.Block Rewrite(StructuredStatement.Block body, StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        var rewriter = new Rewriter();
        var rewritten = rewriter.Block(body);
        if (rewriter.Cursors.Count == 0)
        {
            return body;
        }

        // 偏移只剩初值和步进（每个循环各写一次初值、写一次步进、步进里再读一次；尾部复制出的副本各算一份）：整个删掉。
        var counts = StructuredExpressionWalk.CountLocals(rewritten);
        var dead = rewriter.Cursors
            .GroupBy(cursor => cursor.Id)
            .Where(group => counts.GetValueOrDefault(group.Key) == 3 * group.Count())
            .SelectMany(group => group.SelectMany(cursor => new[] { cursor.Initial, cursor.Step }))
            .ToHashSet(ReferenceEqualityComparer.Instance);
        return dead.Count == 0 ? rewritten : Remove(rewritten, dead);
    }

    private sealed record Cursor(int Id, StructuredStatement Initial, StructuredStatement Step);

    /// <summary>一圈里的顶层语句（for 的步进算最后一句）与条件在圈里的位置。</summary>
    private sealed record Iteration(ImmutableArray<StructuredStatement> Items, SemanticExpression Condition, int ConditionAt);

    private sealed class Rewriter
    {
        public List<Cursor> Cursors { get; } = [];

        public StructuredStatement.Block Block(StructuredStatement.Block block)
        {
            var statements = block.Statements.Select(Statement).ToImmutableArray();
            for (var index = 0; index < statements.Length; index++)
            {
                if (Pair(statements, index) is { } paired)
                {
                    statements = statements.SetItem(index, paired);
                }
            }

            return statements.SequenceEqual(block.Statements) ? block : block with { Statements = statements };
        }

        private StructuredStatement Statement(StructuredStatement statement) =>
            statement switch
            {
                StructuredStatement.Block block => Block(block),
                StructuredStatement.If conditional => conditional with
                {
                    Then = Block(conditional.Then),
                    Else = conditional.Else is { } otherwise ? Block(otherwise) : null
                },
                StructuredStatement.While loop => loop with { Body = Block(loop.Body) },
                StructuredStatement.DoWhile loop => loop with { Body = Block(loop.Body) },
                StructuredStatement.For loop => loop with { Body = Block(loop.Body) },
                StructuredStatement.ForEach loop => loop with { Body = Block(loop.Body) },
                StructuredStatement.Using scope => scope with { Body = Block(scope.Body) },
                StructuredStatement.Switch selection => selection with
                {
                    Cases = [.. selection.Cases.Select(item => item with { Body = Block(item.Body) })],
                    Default = Block(selection.Default)
                },
                StructuredStatement.Try guarded => guarded with
                {
                    Body = Block(guarded.Body),
                    Handler = Block(guarded.Handler)
                },
                _ => statement
            };

        private StructuredStatement? Pair(ImmutableArray<StructuredStatement> statements, int index)
        {
            var loop = statements[index];
            if (IterationOf(loop) is not { } iteration || Entries(loop))
            {
                return null;
            }

            // continue 跳过它所在那句之后的步进（for 的步进照走）；两个步进都在它前面时不受影响。
            var continues = iteration.Items
                .Select((item, position) => (item, position))
                .Where(item => ContinuesIn(item.item))
                .Select(item => item.position)
                .ToList();
            var forStep = loop is StructuredStatement.For ? iteration.Items.Length - 1 : -1;
            bool Survives(int stepAt) => stepAt == forStep || continues.All(at => stepAt < at);

            var steps = new Dictionary<int, (int Position, long Amount, SemanticExpression.Local Local)>();
            var repeated = new HashSet<int>();
            for (var position = 0; position < iteration.Items.Length; position++)
            {
                if (Step(iteration.Items[position]) is not { } step)
                {
                    continue;
                }

                if (!steps.TryAdd(step.Local.Id, (position, step.Amount, step.Local)))
                {
                    repeated.Add(step.Local.Id);
                }
            }

            // 步进之外一圈里再有写（含按引用传出）、有 lambda 读它，就不是规则的归纳变量。for 的初始化在圈外，不算。
            var regular = steps
                .Where(item => !repeated.Contains(item.Key)
                    && iteration.Items.Sum(statement => Writes(statement, item.Key)) == 1
                    && !iteration.Items.Any(statement => LambdaReads(statement, item.Key)))
                .ToDictionary(item => item.Key, item => item.Value);
            var initial = loop is StructuredStatement.For { Initializer: { Target: SemanticExpression.Local declared, Value: var start } }
                && SemanticConstants.TryInt64(start, out var declaredStart)
                && start is SemanticExpression.Constant
                    ? (declared.Id, declaredStart)
                    : ((int Id, long Value)?)null;
            foreach (var (cursorId, cursor) in regular)
            {
                // 偏移的步进是 for 的步进时删不掉它，也不动。
                if (Math.Abs(cursor.Amount) < 2
                    || cursor.Position == forStep
                    || !Survives(cursor.Position)
                    || Initial(statements, index, cursorId) is not { } cursorStart)
                {
                    continue;
                }

                foreach (var (indexId, counter) in regular)
                {
                    if (indexId == cursorId
                        || counter.Amount == 0
                        || !Survives(counter.Position)
                        || (initial is { } own && own.Id == indexId
                            ? own.Value
                            : Initial(statements, index, indexId)?.Value) is not { } indexStart)
                    {
                        continue;
                    }

                    var relation = new Relation(cursorId, cursorStart.Value, cursor.Amount, cursor.Position, counter.Local, indexStart, counter.Amount, counter.Position);
                    if (Rewrite(loop, iteration, cursor.Position, counter.Position, relation.Substitute) is { } rewritten)
                    {
                        Cursors.Add(new Cursor(cursorId, cursorStart.Statement, iteration.Items[cursor.Position]));
                        return rewritten;
                    }
                }
            }

            // 同步走的拷贝计数器：步长与 i 相同（逐个走），读处写成 i 加上进循环时的差。
            foreach (var (copyId, copy) in regular)
            {
                if (copy.Position == forStep || !Survives(copy.Position))
                {
                    continue;
                }

                foreach (var (indexId, counter) in regular)
                {
                    if (indexId == copyId
                        || counter.Amount != copy.Amount
                        || !Survives(counter.Position)
                        || Difference(statements, index, loop, copy.Local, counter.Local, initial) is not var (difference, origin))
                    {
                        continue;
                    }

                    var relation = new Lockstep(copyId, copy.Position, counter.Local, counter.Position, copy.Amount, difference);
                    if (Rewrite(loop, iteration, copy.Position, counter.Position, relation.Substitute) is { } rewritten)
                    {
                        Cursors.Add(new Cursor(copyId, origin, iteration.Items[copy.Position]));
                        return rewritten;
                    }
                }
            }

            return null;
        }

        /// <summary>
        /// 进循环时拷贝计数器 d 与 i 的差 K：循环前同一块里最近一次写 d 是 <c>d = i</c> / <c>d = i + E</c> / <c>d = E + i</c> / <c>d = i - c</c>（那之后到循环 i 不再被写），
        /// 或 <c>d = E</c> 而 i 的初值是常数 c（K = E − c）。E 只读常量、形参与循环里、初值之后都不写的局部，运算不会抛——读处每圈重新求值它。
        /// i 不比 d 窄：关系在 d 的宽度上（模 2^w）成立，i 更宽时取它的低位也一样（高半字计数器收窄成 int 之后，LLVM 的循环变量常还是 64 位）；
        /// d 更宽时 i 会先回绕，不收。给回 K 与那句初值。
        /// </summary>
        private static (SemanticExpression Difference, StructuredStatement Statement)? Difference(
            ImmutableArray<StructuredStatement> statements,
            int at,
            StructuredStatement loop,
            SemanticExpression.Local copy,
            SemanticExpression.Local index,
            (int Id, long Value)? initial)
        {
            if (copy.Type is not TypeConstraint.Integer { Width: var width } || index.Type is not TypeConstraint.Integer { Width: var other } || width > other)
            {
                return null;
            }

            var position = at - 1;
            for (; position >= 0; position--)
            {
                if (statements[position] is StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local target } }
                    && target.Id == copy.Id)
                {
                    break;
                }

                if (Entries(statements[position]) || Writes(statements[position], copy.Id) > 0)
                {
                    return null;
                }
            }

            if (position < 0)
            {
                return null;
            }

            var statement = statements[position];
            var value = ((SemanticStatement.Assign)((StructuredStatement.Semantic)statement).Statement).Value;
            var between = statements.Skip(position + 1).Take(at - position - 1).ToList();
            bool Unchanged(SemanticExpression expression) =>
                Invariant(expression)
                && SemanticExpressionWalk.All(expression).OfType<SemanticExpression.Local>()
                    .All(local => Writes(loop, local.Id) == 0 && between.All(item => Writes(item, local.Id) == 0));
            SemanticExpression? difference = value switch
            {
                SemanticExpression.Local same when same.Id == index.Id => Constant(0),
                SemanticExpression.Binary { Operator: "+", Left: SemanticExpression.Local left } sum when left.Id == index.Id && Unchanged(sum.Right) => sum.Right,
                SemanticExpression.Binary { Operator: "-", Left: SemanticExpression.Local left, Right: SemanticExpression.Constant } sum
                    when left.Id == index.Id && SemanticConstants.TryInt64(sum.Right, out var subtracted) => Constant(-subtracted),
                SemanticExpression.Binary { Operator: "+", Right: SemanticExpression.Local right } sum when right.Id == index.Id && Unchanged(sum.Left) => sum.Left,
                _ => null
            };
            if (difference is not null)
            {
                // 初值读的是 i 当时的值：那之后到循环 i 不再被写（for 的初始化也不重置它；中间的标签上面已经挡住）。
                return between.All(item => Writes(item, index.Id) == 0)
                    && !(loop is StructuredStatement.For { Initializer.Target: SemanticExpression.Local reset } && reset.Id == index.Id)
                        ? (difference, statement)
                        : null;
            }

            var start = initial is { } own && own.Id == index.Id ? own.Value : Initial(statements, at, index.Id)?.Value;
            // 读到 i 的初值（`d = i * 2`）过不了 Unchanged：i 在循环里有步进。
            if (start is not { } constant || !Unchanged(value))
            {
                return null;
            }

            if (constant == 0)
            {
                return (value, statement);
            }

            return value is SemanticExpression.Constant && SemanticConstants.TryInt64(value, out var number)
                ? (Constant(number - constant), statement)
                : (new SemanticExpression.Binary(constant > 0 ? "-" : "+", value, Constant(Math.Abs(constant)), copy.Type, value.Evidence), statement);

            SemanticExpression Constant(long number) =>
                new SemanticExpression.Constant(width <= 32 ? (object)(int)number : number, copy.Type, value.Evidence);
        }

        /// <summary>只读常量、形参、局部，二元运算不会抛（整数除法 / 取余除外）：每圈重新求值看不出差别。</summary>
        private static bool Invariant(SemanticExpression expression) =>
            expression switch
            {
                SemanticExpression.Constant or SemanticExpression.Parameter or SemanticExpression.Local => true,
                SemanticExpression.Binary binary => binary.Operator is not ("/" or "%" or "/u" or "%u") && Invariant(binary.Left) && Invariant(binary.Right),
                _ => false
            };

        private delegate SemanticExpression Substitution(SemanticExpression expression, int position, ref bool found);

        /// <summary>按语句位置改写（两个步进那两句不动）；一处都没写就返回 null。</summary>
        private static StructuredStatement? Rewrite(StructuredStatement loop, Iteration iteration, int cursorAt, int indexAt, Substitution substitute)
        {
            var found = false;
            StructuredStatement Item(StructuredStatement item, int position) =>
                position == cursorAt || position == indexAt
                    ? item
                    : StructuredExpressionMap.Map(item, expression => substitute(expression, position, ref found));
            SemanticExpression Condition(SemanticExpression condition) =>
                SemanticExpressionMap.Map(condition, expression => substitute(expression, iteration.ConditionAt, ref found));

            StructuredStatement.Block Body(StructuredStatement.Block body) =>
                body with { Statements = [.. body.Statements.Select(Item)] };
            StructuredStatement rewritten = loop switch
            {
                StructuredStatement.While whileLoop => whileLoop with { Condition = Condition(whileLoop.Condition), Body = Body(whileLoop.Body) },
                StructuredStatement.DoWhile doLoop => doLoop with { Condition = Condition(doLoop.Condition), Body = Body(doLoop.Body) },
                StructuredStatement.For forLoop => forLoop with { Condition = Condition(forLoop.Condition), Body = Body(forLoop.Body) },
                _ => loop
            };
            return found ? rewritten : null;
        }

        private static Iteration? IterationOf(StructuredStatement loop) =>
            loop switch
            {
                StructuredStatement.While whileLoop => new Iteration(whileLoop.Body.Statements, whileLoop.Condition, -1),
                StructuredStatement.DoWhile doLoop => new Iteration(doLoop.Body.Statements, doLoop.Condition, doLoop.Body.Statements.Length),
                StructuredStatement.For forLoop => new Iteration(
                    forLoop.Body.Statements.Add(new StructuredStatement.Semantic(forLoop.Iterator, forLoop.Iterator.Evidence)),
                    forLoop.Condition,
                    -1),
                _ => null
            };
    }

    /// <summary>
    /// p = p0 + a·n_p，i = i0 + b·n_i（|b| 是游标每圈跨过的元素数，逐元素走时 b = ±1）。位置 u 上 n_p = n_i + Δ(u)，
    /// Δ(u) = [p 的步进在 u 之前] − [i 的步进在 u 之前]。
    /// </summary>
    private sealed record Relation(
        int Cursor,
        long CursorStart,
        long CursorStep,
        int CursorAt,
        SemanticExpression.Local Index,
        long IndexStart,
        long IndexStep,
        int IndexAt)
    {
        public SemanticExpression Substitute(SemanticExpression expression, int position, ref bool found)
        {
            var delta = (CursorAt < position ? 1 : 0) - (IndexAt < position ? 1 : 0);
            if (Compared(expression, delta) is { } compared)
            {
                found = true;
                return compared;
            }

            // 游标一圈可以跨好几颗元素（ProFlareBatch 的 p += 48 走 12 字节的 Vector3，下标 i += 4）：a = m·d，
            // 下标每圈走的元素数 |b| 正好是 |m| 时，(p − c) / d 就是 ±i + K。
            if (Scaled(expression) is not ({ } bias, { } divisor)
                || CursorStep % divisor != 0
                || Math.Abs(CursorStep / divisor) != Math.Abs(IndexStep)
                || (CursorStart - bias) % divisor != 0)
            {
                return expression;
            }

            // (p − c) / d = (p0 − c) / d + m·n_p，m = a / d；n_p = (i − i0) / b + Δ，斜率 m / b = ±1。
            var multiple = CursorStep / divisor;
            var slope = multiple / IndexStep;
            var offset = (CursorStart - bias) / divisor - slope * IndexStart + multiple * delta;
            found = true;
            return Affine(slope, offset, expression);
        }

        /// <summary>
        /// <c>p == K</c> / <c>p != K</c>（K 是常数，哪边都行）：p = p0 + a·n_p，相等就是 n_p = (K − p0) / a——不整除时永远不等，不碰；
        /// n_p = b·(i − i0) + Δ，于是是 <c>i == i0 + b·((K − p0) / a − Δ)</c>（UINavbar 的 <c>num == 32</c> 是源码的 <c>i == 0</c>）。
        /// 算出的值放不进 i 的类型时也不碰。
        /// </summary>
        private SemanticExpression? Compared(SemanticExpression expression, int delta)
        {
            if (expression is not SemanticExpression.Binary { Operator: "==" or "!=" } comparison
                || (comparison.Left, comparison.Right) switch
                {
                    (SemanticExpression.Local local, var other) when local.Id == Cursor => other,
                    (var other, SemanticExpression.Local local) when local.Id == Cursor => other,
                    _ => null
                } is not SemanticExpression.Constant bound
                || !SemanticConstants.TryInt64(bound, out var target)
                || ((Int128)target - CursorStart) % CursorStep != 0)
            {
                return null;
            }

            var value = IndexStart + IndexStep * (((Int128)target - CursorStart) / CursorStep - delta);
            var (lowest, highest) = Index.Type is TypeConstraint.Integer { Width: <= 32 }
                ? (int.MinValue, int.MaxValue)
                : (long.MinValue, long.MaxValue);
            return value < lowest || value > highest
                ? null
                : comparison with { Left = Index, Right = IndexConstant((long)value, comparison) };
        }

        /// <summary>
        /// <c>(p − c) / d</c>、<c>(p + (−c)) / d</c>、<c>(p − c) &gt;&gt; k</c>（d = 2^k），偏移不带数组头时就是 <c>p / d</c>：返回 c 与 d。
        /// </summary>
        private (long? Bias, long? Divisor) Scaled(SemanticExpression expression)
        {
            if (expression is not SemanticExpression.Binary { Operator: "/" or ">>" } scale
                || !SemanticConstants.TryInt64(scale.Right, out var right))
            {
                return (null, null);
            }

            long? bias = scale.Left switch
            {
                SemanticExpression.Local bare when bare.Id == Cursor => 0,
                SemanticExpression.Binary { Operator: "-" or "+", Left: SemanticExpression.Local local, Right: SemanticExpression.Constant offset } shifted
                    when local.Id == Cursor && SemanticConstants.TryInt64(offset, out var amount) =>
                    shifted.Operator == "-" ? amount : -amount,
                _ => null
            };
            long? divisor = scale.Operator == "/"
                ? right > 0 ? right : null
                : right is >= 0 and < 63 ? 1L << (int)right : null;
            return (bias, divisor);
        }

        private SemanticExpression Affine(long slope, long offset, SemanticExpression template)
        {
            SemanticExpression Literal(long value) => IndexConstant(value, template);
            if (slope < 0)
            {
                return new SemanticExpression.Binary("-", Literal(offset), Index, Index.Type, template.Evidence);
            }

            return offset switch
            {
                0 => Index,
                > 0 => new SemanticExpression.Binary("+", Index, Literal(offset), Index.Type, template.Evidence),
                _ => new SemanticExpression.Binary("-", Index, Literal(-offset), Index.Type, template.Evidence)
            };
        }

        /// <summary>按 i 的类型写的常数。</summary>
        private SemanticExpression IndexConstant(long value, SemanticExpression template) =>
            new SemanticExpression.Constant(
                Index.Type is TypeConstraint.Integer { Width: <= 32 } ? (object)(int)value : value,
                Index.Type,
                template.Evidence);
    }

    /// <summary>
    /// 拷贝计数器 d 与 i 每圈各走一次、步长都是 <see cref="Step"/>：第 u 句处 d − i = K + Step·Δ(u)，
    /// Δ(u) = [d 的步进在 u 之前] − [i 的步进在 u 之前]（条件在每圈开头或结尾求值，差为 0）。K 是进循环时的差。
    /// </summary>
    private sealed record Lockstep(int Copy, int CopyAt, SemanticExpression.Local Index, int IndexAt, long Step, SemanticExpression Difference)
    {
        public SemanticExpression Substitute(SemanticExpression expression, int position, ref bool found)
        {
            if (expression is not SemanticExpression.Local local || local.Id != Copy)
            {
                return expression;
            }

            found = true;
            var offset = Step * ((CopyAt < position ? 1 : 0) - (IndexAt < position ? 1 : 0));
            if (Difference is SemanticExpression.Constant && SemanticConstants.TryInt64(Difference, out var constant))
            {
                return Plus(Index, constant + offset, local);
            }

            // 不是常数的差写在前面（源码多是 `first + i`）。按 d 的类型算（i 可以更宽，取低位）。
            return Plus(new SemanticExpression.Binary("+", Difference, Index, local.Type, local.Evidence), offset, local);
        }

        private static SemanticExpression Plus(SemanticExpression root, long offset, SemanticExpression.Local template) =>
            offset == 0
                ? root
                : new SemanticExpression.Binary(
                    offset > 0 ? "+" : "-",
                    root,
                    new SemanticExpression.Constant(
                        template.Type is TypeConstraint.Integer { Width: <= 32 } ? (object)(int)Math.Abs(offset) : Math.Abs(offset),
                        template.Type,
                        template.Evidence),
                    template.Type,
                    template.Evidence);
    }

    /// <summary>顶层的 <c>x = x + C</c> / <c>x = C + x</c> / <c>x = x - C</c>（C 是非零整数常数）。</summary>
    private static (SemanticExpression.Local Local, long Amount)? Step(StructuredStatement statement)
    {
        if (statement is not StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local target,
                    Value: SemanticExpression.Binary { Operator: "+" or "-" } update
                }
            })
        {
            return null;
        }

        var (variable, amount) = update.Operator == "+" && update.Left is SemanticExpression.Constant
            ? (update.Right, update.Left)
            : (update.Left, update.Right);
        return variable is SemanticExpression.Local local
            && local.Id == target.Id
            && amount is SemanticExpression.Constant
            && SemanticConstants.TryInt64(amount, out var value)
            && value != 0
                ? (target, update.Operator == "+" ? value : -value)
                : null;
    }

    /// <summary>
    /// 循环前同一块里最近一次写这个局部：得是常数赋值，而且它到循环之间没有别的写、没有标签 / goto（不然别处可能带着别的值跳进来）。
    /// </summary>
    private static (long Value, StructuredStatement Statement)? Initial(ImmutableArray<StructuredStatement> statements, int loop, int id)
    {
        for (var at = loop - 1; at >= 0; at--)
        {
            var statement = statements[at];
            if (statement is StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value } }
                && target.Id == id)
            {
                return value is SemanticExpression.Constant && SemanticConstants.TryInt64(value, out var constant)
                    ? (constant, statement)
                    : null;
            }

            if (Entries(statement) || Writes(statement, id) > 0)
            {
                return null;
            }
        }

        return null;
    }

    /// <summary>写这个局部的次数：赋值目标，或按引用传给调用。</summary>
    private static int Writes(StructuredStatement statement, int id) =>
        Semantics(statement).Count(semantic =>
            semantic is SemanticStatement.Assign { Target: SemanticExpression.Local target } && target.Id == id
            || SemanticExpressionWalk.All(semantic).OfType<SemanticExpression.Call>().Any(call =>
                !call.ParameterTypes.IsDefaultOrEmpty
                && call.Arguments.Where((argument, index) =>
                        argument is SemanticExpression.Local local && local.Id == id
                        && index < call.ParameterTypes.Length
                        && call.ParameterTypes[index] is TypeConstraint.ManagedByRef)
                    .Any()));

    private static bool LambdaReads(StructuredStatement statement, int id) =>
        StructuredExpressionWalk.All(statement)
            .OfType<SemanticExpression.Lambda>()
            .Any(lambda => lambda.Body.SelectMany(SemanticExpressionWalk.All)
                .OfType<SemanticExpression.Local>()
                .Any(local => local.Id == id));

    private static IEnumerable<SemanticStatement> Semantics(StructuredStatement statement) =>
        statement switch
        {
            StructuredStatement.Semantic semantic => [semantic.Statement],
            StructuredStatement.Block block => block.Statements.SelectMany(Semantics),
            StructuredStatement.If conditional => Semantics(conditional.Then)
                .Concat(conditional.Else is { } otherwise ? Semantics(otherwise) : []),
            StructuredStatement.While loop => Semantics(loop.Body),
            StructuredStatement.DoWhile loop => Semantics(loop.Body),
            StructuredStatement.For loop => Semantics(loop.Body).Append(loop.Initializer).Append(loop.Iterator),
            StructuredStatement.ForEach loop => Semantics(loop.Body),
            StructuredStatement.Using scope => Semantics(scope.Body),
            StructuredStatement.Switch selection => selection.Cases.SelectMany(item => Semantics(item.Body)).Concat(Semantics(selection.Default)),
            StructuredStatement.Try guarded => Semantics(guarded.Body).Concat(Semantics(guarded.Handler)),
            _ => []
        };

    /// <summary>
    /// 标签 / 分派器：别处可能带着别的值跳进来。goto 只会跳到标签上，里面没有标签时它是出口（与 break 一样），不碍事。
    /// </summary>
    private static bool Entries(StructuredStatement statement) =>
        statement switch
        {
            StructuredStatement.Label => true,
            StructuredStatement.Block block => block.Statements.Any(Entries),
            StructuredStatement.If conditional => Entries(conditional.Then) || conditional.Else is { } otherwise && Entries(otherwise),
            StructuredStatement.While loop => Entries(loop.Body),
            StructuredStatement.DoWhile loop => Entries(loop.Body),
            StructuredStatement.For loop => Entries(loop.Body),
            StructuredStatement.ForEach loop => Entries(loop.Body),
            StructuredStatement.Using scope => Entries(scope.Body),
            StructuredStatement.Switch selection => selection.Cases.Any(item => Entries(item.Body)) || Entries(selection.Default),
            StructuredStatement.Try guarded => Entries(guarded.Body) || Entries(guarded.Handler),
            _ => false
        };

    /// <summary>这句里有本循环的 continue（内层循环自己的不算）。</summary>

    private static bool ContinuesIn(StructuredStatement statement) =>
        statement switch
        {
            StructuredStatement.Continue => true,
            StructuredStatement.Block block => block.Statements.Any(ContinuesIn),
            StructuredStatement.If conditional => ContinuesIn(conditional.Then) || conditional.Else is { } otherwise && ContinuesIn(otherwise),
            StructuredStatement.Using scope => ContinuesIn(scope.Body),
            StructuredStatement.Switch selection => selection.Cases.Any(item => ContinuesIn(item.Body)) || ContinuesIn(selection.Default),
            StructuredStatement.Try guarded => ContinuesIn(guarded.Body) || ContinuesIn(guarded.Handler),
            _ => false
        };

    private static StructuredStatement.Block Remove(StructuredStatement.Block block, HashSet<object> dead)
    {
        StructuredStatement.Block Visit(StructuredStatement.Block current) =>
            current with { Statements = [.. current.Statements.Where(statement => !dead.Contains(statement)).Select(Nested)] };
        StructuredStatement Nested(StructuredStatement statement) =>
            statement switch
            {
                StructuredStatement.Block nested => Visit(nested),
                StructuredStatement.If conditional => conditional with
                {
                    Then = Visit(conditional.Then),
                    Else = conditional.Else is { } otherwise ? Visit(otherwise) : null
                },
                StructuredStatement.While loop => loop with { Body = Visit(loop.Body) },
                StructuredStatement.DoWhile loop => loop with { Body = Visit(loop.Body) },
                StructuredStatement.For loop => loop with { Body = Visit(loop.Body) },
                StructuredStatement.ForEach loop => loop with { Body = Visit(loop.Body) },
                StructuredStatement.Using scope => scope with { Body = Visit(scope.Body) },
                StructuredStatement.Switch selection => selection with
                {
                    Cases = [.. selection.Cases.Select(item => item with { Body = Visit(item.Body) })],
                    Default = Visit(selection.Default)
                },
                StructuredStatement.Try guarded => guarded with { Body = Visit(guarded.Body), Handler = Visit(guarded.Handler) },
                _ => statement
            };
        return Visit(block);
    }
}
