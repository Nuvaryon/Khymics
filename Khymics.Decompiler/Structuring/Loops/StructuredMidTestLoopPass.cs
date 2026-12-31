using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 把出口在中段的 <c>while (true)</c> 转成出口在末尾，交给 do-while / for 的识别。
///
/// clang 编计数循环时常把下一个下标提前算好、测完出口再拷回：
/// <c>while (true) { t = i + 1; 体(i); if (t &gt;= n) break; i = t; }</c>（源码 <c>for (i = 0; i &lt; n; i++) 体(i)</c>）。
/// 出口后面那几句只在继续的路上执行，于是出口卡在中段，认不出 do-while，更认不出 for。两步改写，都只看数据流：
/// <list type="number">
/// <item>出口之后的语句全是只在寄存器上算的局部赋值、出口条件不读它们的目标、这些目标在循环出口处不活跃
/// （循环之前的守卫读它不算：<c>if (count &gt;= 1) { while (true) { num = count - 1; …; if (num &lt;= 0) break; count = num; } }</c>）：
/// 挪到出口之前。出口那条路上多执行的这几句只写出口之后读不到的局部，不可观察。</item>
/// <item>下一值临时量：体里一句 <c>t = i + 1</c>、<c>i = t</c> 紧挨出口（do-while 的体末同样）、t 循环外不读、
/// 两句之间不写 i：出口处 t 等于 i，改成体末 <c>i = i + 1</c>、出口条件读 i，两句之间读 t 的地方写成 <c>i + 1</c>。</item>
/// </list>
/// 判据不绑类型名、方法名或 Unity 版本。
/// </summary>
public sealed class StructuredMidTestLoopPass : IStructuredResugaringPass
{
    public StructuredStatement.Block Rewrite(
        StructuredStatement.Block body,
        StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        // 整份体里每个局部被读的次数。本趟只搬动语句、删掉的只有被读次数随之减少的下一值临时量，
        // 「循环里的读数等于全体读数」就说明循环外没有读——删过之后只会更保守。
        // 嵌套循环要到不动点：里层先改时，它出口那条路上的那份更新还摆在外层出口之后（外层的回边上）；外层转好之后那份才紧跟在
        // 里层循环后面，里层才删得掉（RopeVisual / TrackTerrain 拼三角形：外层 `num5 += 6` 在 `if (num6 >= segments) break;` 之后）。
        for (var round = 0; round < 4; round++)
        {
            var next = Block(body, new Totals(Reads(body), new StructuredLiveness(body), body));
            if (ReferenceEquals(next, body))
            {
                break;
            }

            body = next;
        }

        return body;
    }

    /// <summary>整份体里每个局部被读的次数，整份体上的活跃性（问循环出口处还活不活），以及只被赋值过一次的局部的那个值。</summary>
    private sealed record Totals(Dictionary<int, int> Counts, StructuredLiveness Liveness, StructuredStatement.Block Root)
    {
        private readonly Dictionary<int, SemanticExpression?> _single = [];

        /// <summary>整份体里只有一句整句赋值、别处不改写的局部的那个值；别的给 null。</summary>
        public SemanticExpression? Single(int id) =>
            _single.TryGetValue(id, out var known) ? known : _single[id] = Assignments(Root, id) is [var value] ? value : null;
    }

    private static StructuredStatement.Block Block(StructuredStatement.Block block, Totals total)
    {
        var changed = false;
        var output = new List<StructuredStatement>(block.Statements.Length);
        for (var index = 0; index < block.Statements.Length; index++)
        {
            var statement = block.Statements[index];
            var rewritten = Statement(statement, total);
            // 旋转要看得到循环后面的兄弟语句：出口那条路上的同一次更新常被摆在循环之后（见 Rotate）。
            if (rewritten is StructuredStatement.While { Condition: SemanticExpression.Constant { Value: true } } loop
                && Rotate(loop, statement, total, block.Statements.Skip(index + 1).ToList(), out var copies) is { } rotated)
            {
                output.Add(rotated);
                if (copies.Count > 0)
                {
                    var last = copies.Keys.Max();
                    for (var offset = 0; offset <= last; offset++)
                    {
                        if (!copies.TryGetValue(offset, out var replacement))
                        {
                            output.Add(block.Statements[index + 1 + offset]);
                        }
                        else if (replacement is not null)
                        {
                            output.Add(replacement);
                        }
                    }

                    index += last + 1;
                }

                changed = true;
                continue;
            }

            changed |= !ReferenceEquals(rewritten, statement);
            output.Add(rewritten);
        }

        return changed ? StructuredStatementFactory.Block(output) : block;
    }

    private static StructuredStatement Statement(StructuredStatement statement, Totals total)
    {
        switch (statement)
        {
            case StructuredStatement.Block nested:
                return Block(nested, total);
            case StructuredStatement.If conditional:
            {
                var then = Block(conditional.Then, total);
                var otherwise = conditional.Else is { } elseBlock ? Block(elseBlock, total) : null;
                return ReferenceEquals(then, conditional.Then) && ReferenceEquals(otherwise, conditional.Else)
                    ? statement
                    : conditional with { Then = then, Else = otherwise };
            }

            case StructuredStatement.While loop:
            {
                var body = Block(loop.Body, total);
                return ReferenceEquals(body, loop.Body) ? loop : loop with { Body = body };
            }

            case StructuredStatement.DoWhile loop:
            {
                // do-while 的体末拷回、条件读下一值（UINavbar：do { …; num3 = num + 1; …SetSiblingIndex(num3)…; num = num3; } while (num3 != n)）。
                var doBody = Block(loop.Body, total);
                if (NextValue([.. doBody.Statements], loop.Condition, continuesToCondition: true, total.Counts, Reads(loop with { Body = doBody })) is { } folded)
                {
                    return loop with { Body = StructuredStatementFactory.Block(folded.Statements), Condition = folded.Condition };
                }

                return ReferenceEquals(doBody, loop.Body) ? statement : loop with { Body = doBody };
            }
            case StructuredStatement.For loop:
                return Block(loop.Body, total) is var forBody && ReferenceEquals(forBody, loop.Body) ? statement : loop with { Body = forBody };
            case StructuredStatement.ForEach loop:
                return Block(loop.Body, total) is var eachBody && ReferenceEquals(eachBody, loop.Body) ? statement : loop with { Body = eachBody };
            case StructuredStatement.Using scope:
                return Block(scope.Body, total) is var usingBody && ReferenceEquals(usingBody, scope.Body) ? statement : scope with { Body = usingBody };
            case StructuredStatement.Switch selection:
            {
                var cases = selection.Cases.Select(item => item with { Body = Block(item.Body, total) }).ToList();
                var otherwise = Block(selection.Default, total);
                return cases.Zip(selection.Cases).All(pair => ReferenceEquals(pair.First.Body, pair.Second.Body)) && ReferenceEquals(otherwise, selection.Default)
                    ? statement
                    : selection with { Cases = [.. cases], Default = otherwise };
            }

            case StructuredStatement.Try guarded:
                return StructuredRewrite.MapBlocks(guarded, block => Block(block, total));

            default:
                return statement;
        }
    }

    /// <summary>
    /// 出口之后的语句挪到出口之前。<paramref name="site"/> 是树里原来那条循环语句（活跃性按它的位置问）。
    /// <paramref name="copies"/>：循环之后那些副本在 <paramref name="following"/> 里的下标 → 换成什么（null 是删掉）——
    /// 挪动的语句写的局部若在出口之后还可能被读，LLVM 旋转循环时把出口那条路上的同一次更新摆在了循环之后
    /// （`while (true) { …; if (k + 1 == n) break; k = k + 1; t += 6; } t += 6;`，RopeVisual / TrackTerrain 拼三角形的 `tris[t++]`×6）：
    /// 紧跟在循环后、与挪动语句逐句相同的那几句，就是这条路上的那份，挪过去之后删掉，每条路上执行的还是同样几句。
    /// 那份也可能算进了另一个局部（SSA 出口给最后一次更新另起了名字：回边 <c>num6 += normal.y</c>、循环后 <c>num3 = num6 + normal.y</c>，
    /// Car.OnCollisionEnter）：值相同、而挪动目标在循环外只在这一句里读，挪过去之后这句写成 <c>num3 = num6</c>（值记在映射里，null 是删掉）。
    /// 出口块里 break 之前可以还有只在出口执行的语句（<c>if (num6 &gt;= segments) { _trisDirty = true; break; }</c>）：
    /// 它们在挪动语句之后执行，不读挪动目标、不写挪动语句读的局部时看不出先后。
    /// </summary>
    private static StructuredStatement.While? Rotate(
        StructuredStatement.While loop,
        StructuredStatement site,
        Totals total,
        IReadOnlyList<StructuredStatement> following,
        out Dictionary<int, StructuredStatement?> copies)
    {
        copies = [];
        // 体末的 continue 和落到体末一样是进下一轮，去掉它出口之后的尾巴才看得清。
        var statements = loop.Body.Statements.ToList();
        if (StructuredContinuation.PreviousVisible(statements, statements.Count) is var last and >= 0
            && statements[last] is StructuredStatement.Continue)
        {
            statements.RemoveAt(last);
        }

        statements = Unfold(statements);
        var exit = statements.FindLastIndex(item => item is StructuredStatement.If { Else: null, Then.Statements: [.. var before, StructuredStatement.Break] }
            && before.All(statement => statement is StructuredStatement.Semantic && !StructuredContinuation.AlwaysTransfers(statement)));
        if (exit < 0)
        {
            return null;
        }

        var test = (StructuredStatement.If)statements[exit];
        var exitOnly = test.Then.Statements.SkipLast(1).ToList();
        var inside = Reads(loop);
        if (exit == statements.Count - 1)
        {
            // 出口已经在末尾（寄存器搬运把拷回挪上去了）：只收下一值临时量。
            return NextValue([.. statements.SkipLast(1)], test.Condition, continuesToCondition: false, total.Counts, inside) is { } folded
                ? loop with { Body = StructuredStatementFactory.Block([.. folded.Statements, test with { Condition = folded.Condition }]) }
                : null;
        }

        var tail = statements.Skip(exit + 1).ToList();
        // 循环之后的副本只在这是唯一出口时删得掉：别的 break 落到循环之后，那条路上没执行挪进去的语句，副本还得留着。
        var single = Breaks(StructuredStatementFactory.Block(statements)) == 1;
        var targets = new HashSet<int>();
        var read = new HashSet<int>();
        var cursor = 0;
        // 出口条件里没有调用时，尾里读 this 上字段的拷贝（回边重读：MenuGameBombs 的 `bombItems = this.bombItems`）也能挪：
        // this 不为空、读字段没有副作用，挪到条件之前读到的仍是同一个值（条件不改字段）。
        var conditionCalls = SemanticExpressionWalk.All(test.Condition)
            .Any(node => node is SemanticExpression.Call or SemanticExpression.NewObject or SemanticExpression.RuntimeIntrinsic);
        var head = statements.Take(exit).ToList();
        // 找副本时越过的无关语句、副本读的局部、按副本改写过的挪动语句（tail 下标 → 新写法）、改名副本写的局部。
        var skipped = new List<StructuredStatement>();
        var copyReads = new HashSet<int>();
        var restated = new Dictionary<int, StructuredStatement>();
        var renamedTargets = new HashSet<int>();
        for (var at = 0; at < tail.Count; at++)
        {
            var item = tail[at];
            if (StructuredContinuation.IsInvisible(item))
            {
                continue;
            }

            if (item is not StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value } assign } moved
                || !(IsRegisterOnly(value) || !conditionCalls && IsSelfFieldRead(value)))
            {
                return null;
            }

            var reads = SemanticExpressionWalk.All(value).OfType<SemanticExpression.Local>().Select(local => local.Id).ToHashSet();
            if (total.Counts.GetValueOrDefault(target.Id) != inside.GetValueOrDefault(target.Id))
            {
                // 循环外还读它：循环之后按顺序找这句的副本——出口那条路上的同一次更新，挪过去之后删掉。
                // 它读的局部若是前面挪动的语句写的，副本也读那个局部、那个局部也就在循环外被读，它自己的副本必定排在前面——
                // 出口那条路上执行的就是同一串语句。没有副本时，出口之后还可能读到它（不只是循环之前的守卫读它）就不挪。
                if (single && FindCopy(at, target, value) is var (position, replacement, form))
                {
                    skipped.AddRange(following.Skip(cursor).Take(position - cursor).Where(statement => !StructuredContinuation.IsInvisible(statement)));
                    copies[position] = replacement;
                    if (form is not null)
                    {
                        restated[at] = moved with { Statement = assign with { Value = form } };
                    }

                    cursor = position + 1;
                }
                else if (total.Liveness.LiveAfter(site, target.Id))
                {
                    return null;
                }
            }

            targets.Add(target.Id);
            read.UnionWith(reads);
        }

        // 条件不读挪过去的语句写的局部（否则条件变值）；也不可能写它们读的局部——作为调用的实参或接收者出现的局部
        // 可能经 out / ref、结构体实例方法被改写，挪到条件之前就读到了旧值。
        var conditionReads = SemanticExpressionWalk.All(test.Condition).OfType<SemanticExpression.Local>().Select(local => local.Id).ToHashSet();
        var conditionMayWrite = SemanticExpressionWalk.All(test.Condition)
            .SelectMany(node => node switch
            {
                SemanticExpression.Call call => call.Arguments.Prepend(call.Receiver ?? call),
                SemanticExpression.NewObject created => created.Arguments,
                SemanticExpression.RuntimeIntrinsic intrinsic => intrinsic.Arguments,
                SemanticExpression.AddressOf addr => [addr.Target],
                SemanticExpression.Unary unary when SemanticAliasing.IsMutatingUnary(unary) || SemanticAliasing.IsAddressTakenUnary(unary) => [unary.Operand],
                _ => []
            })
            .OfType<SemanticExpression.Local>()
            .Select(local => local.Id)
            .ToHashSet();
        var conditionWriteAnalysis = StructuredLocalWrites.AnalyzeWrites([test.Condition], null);
        conditionMayWrite.UnionWith(conditionWriteAnalysis.Locals);
        var exitReads = exitOnly.SelectMany(StructuredExpressionWalk.All).OfType<SemanticExpression.Local>().Select(local => local.Id).ToHashSet();
        // 出口块与越过的无关语句在原程序里排在副本之前、在新程序里排在挪进去的写之后：都不能写挪动语句与副本读的局部、不能写挪动目标；
        // 越过的语句也不读挪动目标。改名副本写的局部只在原程序的出口路上先被写过，挪动语句与副本都不能读它。
        var settled = read.Concat(targets).Concat(copyReads).ToHashSet();
        if (targets.Count == 0
            || read.Overlaps(conditionMayWrite)
            || exitReads.Overlaps(targets)
            || exitOnly.Any(statement => settled.Any(id => Writes(statement, id) || StructuredLocalWrites.Writes(statement, id)))
            || skipped.Any(statement => StructuredExpressionWalk.All(statement).Any(node => node is SemanticExpression.Local { Id: var id } && targets.Contains(id))
                || settled.Any(id => StructuredLocalWrites.Writes(statement, id)))
            || read.Concat(copyReads).Any(renamedTargets.Contains)
            || Shifted(test.Condition, tail, [.. targets.Intersect(conditionReads)], total) is not { } condition)
        {
            copies = [];
            return null;
        }

        test = test with { Condition = condition };
        var rotated = statements.Take(exit).Concat(tail.Select((statement, index) => restated.GetValueOrDefault(index, statement))).ToList();
        return loop with
        {
            Body = StructuredStatementFactory.Block(NextValue(rotated, test.Condition, continuesToCondition: false, total.Counts, inside) is { } merged
                ? [.. merged.Statements, test with { Condition = merged.Condition }]
                : [.. rotated, test])
        };

        // 第 at 句挪动语句 `target = value` 在循环之后的副本：从 cursor 往后，越过不可见语句与无关的寄存器赋值。
        // 给回副本的下标、换成什么（null 是删掉）、挪动语句改写成的值（null 是不改）。
        (int Position, StructuredStatement? Replacement, SemanticExpression? Form)? FindCopy(int at, SemanticExpression.Local target, SemanticExpression value)
        {
            var once = tail.Count(statement => Writes(statement, target.Id)) == 1;
            for (var position = cursor; position < following.Count; position++)
            {
                var candidate = following[position];
                if (StructuredContinuation.IsInvisible(candidate))
                {
                    continue;
                }

                if (StructuralEquality.Equal(candidate, tail[at]))
                {
                    return (position, null, null);
                }

                if (once
                    && candidate is StructuredStatement.Semantic
                    {
                        Statement: SemanticStatement.Assign { Target: SemanticExpression.Local copiedTo, Value: var copied } exitCopy
                    } semantic)
                {
                    // SSA 出口给最后一次更新另起了名字：值相同、挪动目标在循环外只在这一句里读，这句写成 `renamed = target`。
                    if (copiedTo.Id != target.Id
                        && StructuralEquality.Equal(copied, value)
                        && total.Counts.GetValueOrDefault(target.Id) - inside.GetValueOrDefault(target.Id)
                            == SemanticExpressionWalk.All(copied).Count(node => node is SemanticExpression.Local { Id: var id } && id == target.Id))
                    {
                        renamedTargets.Add(copiedTo.Id);
                        return (position, semantic with { Statement = exitCopy with { Value = target } }, null);
                    }

                    // 同一个目标、按出口之前体里的定义展开后「根 + 常数偏移」相同（TrackTerrain：体里 `num15 = num10 + 1`、回边 `num10 = num15 + 5`、
                    // 循环后 `num10 += 6`）：两处算的是同一个值。挪进去的那句写成副本的形式——以目标自己为根的步进，下面的 for 才认得出。
                    if (copiedTo.Id == target.Id
                        && IsRegisterOnly(copied)
                        && SameWidth(value, copied)
                        && AtExit(value, at) is var (root, offset)
                        && AtExit(copied, at) is var (copyRoot, copyOffset)
                        && offset == copyOffset
                        && StructuralEquality.Equal(root, copyRoot))
                    {
                        copyReads.UnionWith(SemanticExpressionWalk.All(copied).OfType<SemanticExpression.Local>().Select(local => local.Id));
                        return (position, null, copied);
                    }
                }

                // 越过不会抛的寄存器赋值：出口那条路上它与挪进去的写谁先谁后看不出来（读写挪动语句碰到的局部的，最后统一查）。
                // 它若整颗重写了挪动目标，后面那句就不是出口那份更新——不再往后找（目标在出口处不活跃时照样能挪）。
                if (candidate is not StructuredStatement.Semantic
                    {
                        Statement: SemanticStatement.Assign { Target: SemanticExpression.Local other, Value: var independent }
                    }
                    || other.Id == target.Id
                    || !IsRegisterOnly(independent))
                {
                    return null;
                }
            }

            return null;
        }

        // 表达式在体末、第 at 句挪动语句处的「根 + 常数偏移」：根是局部、它在出口之前的体里最后一次被写是顶层的整句赋值、
        // 定义的根是另一个局部或常量，且那之后（体里余下的语句、排在 at 之前的挪动语句）这两个局部都不再被写（含 ref / out、字段写）时，
        // 换成定义的根、偏移相加。每一圈走到出口都执行过那次定义，它在这里仍然成立。
        (SemanticExpression Root, long Offset) AtExit(SemanticExpression expression, int at)
        {
            var (root, offset) = Linear(expression);
            for (var depth = 0; depth < 4 && root is SemanticExpression.Local local; depth++)
            {
                var defined = head.FindLastIndex(statement => StructuredLocalWrites.Writes(statement, local.Id));
                if (defined < 0
                    || head[defined] is not StructuredStatement.Semantic
                    {
                        Statement: SemanticStatement.Assign { Target: SemanticExpression.Local, Value: var definition }
                    }
                    || Linear(definition) is not (var inner and (SemanticExpression.Local or SemanticExpression.Constant), var step)
                    || inner is SemanticExpression.Local { Id: var self } && self == local.Id
                    || !SameWidth(expression, definition)
                    || head.Skip(defined + 1).Any(StructuredLabels.ContainsLabel)
                    || tail.Take(at).Any(StructuredLabels.ContainsLabel)
                    || tail.Take(at).Any(statement => StructuredLocalWrites.Writes(statement, local.Id))
                    || inner is SemanticExpression.Local again
                        && (head.Skip(defined + 1).Any(statement => StructuredLocalWrites.Writes(statement, again.Id))
                            || tail.Take(at).Any(statement => StructuredLocalWrites.Writes(statement, again.Id))))
                {
                    break;
                }

                try
                {
                    offset = checked(offset + step);
                    root = inner;
                }
                catch (OverflowException)
                {
                    break;
                }
            }

            return (root, offset);
        }
    }

    /// <summary>两颗整数运算同宽（都定了宽度时宽度相同；没定型的不拦，与 <see cref="Linear"/> 一致）。</summary>
    private static bool SameWidth(SemanticExpression left, SemanticExpression right) =>
        (left.Type, right.Type) switch
        {
            (TypeConstraint.Integer { Width: var a }, TypeConstraint.Integer { Width: var b }) => a == b,
            (TypeConstraint.Integer, _) or (_, TypeConstraint.Integer) => false,
            _ => true
        };

    /// <summary>
    /// 条件读到的挪动目标只能是步进 <c>v = v ± k</c>（尾里只写它这一次、k 是整数常量、加减本身是整数运算——v 的声明类型可以还没定，
    /// TrackTerrain 溢出到栈上的计数器这时还是 Conflict）：挪过去之后条件读到的是步进后的 v，
    /// 把 v 换回 <c>v ∓ k</c>——模 2^n 下恰是原值——再合并常数偏移（<see cref="Offsets"/>）。合并之后 v 带着偏移出现的次数比原条件多的不收：
    /// <c>if (num + 1 &gt;= count) break; num++;</c> 成了 <c>num &gt;= count</c>、<c>if (num == num2) break; num2++;</c> 成了 <c>num2 == num + 1</c>，
    /// 而 <c>if (a[i] == 0) break; i++;</c> 会成 <c>a[i - 1]</c>、<c>if (i &lt; 0) break; i--;</c> 会成 <c>i + 1 &lt; 0</c>（越界时也挪不成 <c>i &lt; -1</c>），不像源码。
    /// 不读挪动目标的条件原样返回；不收时返回 null。
    /// </summary>
    private static SemanticExpression? Shifted(SemanticExpression condition, List<StructuredStatement> tail, HashSet<int> stepped, Totals total)
    {
        if (stepped.Count == 0)
        {
            return condition;
        }

        var back = new Dictionary<int, SemanticExpression>();
        foreach (var id in stepped)
        {
            if (tail.Where(item => Writes(item, id)).ToList() is not
                [
                    StructuredStatement.Semantic
                    {
                        Statement: SemanticStatement.Assign { Target: SemanticExpression.Local local, Value: var value }
                    }
                ]
                // 下一值先算进了临时量（`t = i - 1; if (i < 1) break; i = t;`）：步进还是那一步。
                || Linear(value is SemanticExpression.Local { Id: var next } && total.Single(next) is { } nextValue ? nextValue : value)
                    is not (SemanticExpression.Local { Id: var root }, var delta and not 0)
                || root != id)
            {
                return null;
            }

            back[id] = Offset(local, -delta, value.Type);
        }

        var rewritten = Offsets(
            SemanticExpressionRewrite.Expression(condition, node => node is SemanticExpression.Local local && back.TryGetValue(local.Id, out var old) ? old : node),
            stepped,
            total.Single);
        if (Shifts(rewritten) <= Shifts(condition))
        {
            return rewritten;
        }

        // 倒数循环 `if (i < 1) break; i--;`：挪过去是 `i + 1 < 1`，就是 `i < 0`（源码的 `i >= 0`，这种比较与生成守卫时一样不考虑溢出）；
        // 测的是旧计数（`index = count - 1; …; if (count < 2) break; count = index;`，RayfireMan 倒着删列表元素）挪过去是 `count + 1 < 2`，就是 `count < 1`。
        // 常数移位之后绝对值变大的（`i + 1 < 0` 成 `i < -1`）不像源码，不收。
            return rewritten is SemanticExpression.Binary { Operator: "<" or "<=" or ">" or ">=", Left: var left, Right: SemanticExpression.Constant bound } compare
                && left.Type is TypeConstraint.Integer { Signedness: not Signedness.Unsigned }
                && Linear(left) is (SemanticExpression.Local { Id: var counter } root2, var shift and not 0)
                && stepped.Contains(counter)
                && SemanticConstants.TryInt64(bound, out var limit)
                && TryDiff(limit, shift, out var shiftedLimit)
                && (shiftedLimit == 0 || limit != long.MinValue && shiftedLimit != long.MinValue && Math.Abs(shiftedLimit) < Math.Abs(limit))
                    ? compare with { Left = root2, Right = new SemanticExpression.Constant(shiftedLimit, bound.Type, bound.Evidence) }
                    : null;

            static bool TryDiff(long a, long b, out long result)
            {
                try
                {
                    result = checked(a - b);
                    return true;
                }
                catch (OverflowException)
                {
                    result = 0;
                    return false;
                }
            }

        // 带偏移出现的步进目标：合并之后比原条件多就不像源码了（原来就带偏移的偏置计数 `num - 3` 成 `num - 4` 照收）。
        int Shifts(SemanticExpression expression) =>
            SemanticExpressionWalk.All(expression).Count(node =>
                node is SemanticExpression.Binary { Operator: "+" or "-" } sum
                && Linear(sum) is (SemanticExpression.Local { Id: var id }, not 0)
                && stepped.Contains(id));
    }

    /// <summary><c>this.f</c>：一层、实例字段、接收者就是 this（不会为空，读不抛）。</summary>
    private static bool IsSelfFieldRead(SemanticExpression expression) =>
        expression is SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.Parameter { Index: -1 } };

    /// <summary>
    /// 合并整数常数偏移，只做模 2^n 下恒等的改写：<c>(x ± a) ± b</c> 合成 <c>x ± (a ± b)</c>（同一个值）；<c>==</c> / <c>!=</c> 一侧是
    /// <paramref name="bare"/> 里的局部带偏移 k（见 <see cref="Unshifted"/>）时，k 挪到另一侧（等式两边同减一个数仍等价）。
    /// LLVM 提到循环外的不变量也折回去：<c>t + k</c> 里 t 只被赋值过一次、值是 <c>r - k</c>，r 也只被赋值过一次（<paramref name="single"/>）——
    /// 两个都是定值，<c>t + k</c> 就是 r（LocalizationManager.HasLanguage 的 <c>num = count - 1</c>、出口 <c>num + 1 == i</c> 成 <c>count == i</c>）。
    /// </summary>
    private static SemanticExpression Offsets(SemanticExpression expression, IReadOnlySet<int> bare, Func<int, SemanticExpression?> single) =>
        SemanticExpressionRewrite.Expression(expression, node => node switch
        {
            SemanticExpression.Binary { Operator: "+" or "-" } sum when Linear(sum) is (SemanticExpression.Local hoisted, var offset and not 0)
                && single(hoisted.Id) is { } value
                && Linear(value) is (SemanticExpression.Local root, var back)
                && back == -offset
                && single(root.Id) is not null =>
                root,
            SemanticExpression.Binary { Operator: "+" or "-" } sum when Linear(sum) is (var root, var offset) && !ReferenceEquals(root, sum) =>
                Offset(root, offset, sum.Type),
            SemanticExpression.Binary { Operator: "==" or "!=" } equality when Unshifted(equality.Left, bare) is var (left, offset) =>
                equality with { Left = left, Right = Offsets(Offset(equality.Right, -offset, equality.Left.Type), bare, single) },
            SemanticExpression.Binary { Operator: "==" or "!=" } equality when Unshifted(equality.Right, bare) is var (right, offset) =>
                equality with { Left = Offsets(Offset(equality.Left, -offset, equality.Right.Type), bare, single), Right = right },
            _ => node
        });

    /// <summary>
    /// 整份体里对局部 <paramref name="id"/> 的赋值：只有整句 <c>id = v</c>（含 for 的初值 / 步进）时给出各个 v；
    /// 有别的写法（值类型字段写、按地址传、foreach / using / catch 声明）给 null。
    /// </summary>
    private static List<SemanticExpression>? Assignments(StructuredStatement statement, int id)
    {
        var values = new List<SemanticExpression>();
        return Collect(statement) ? values : null;

        bool Collect(StructuredStatement item) =>
            item switch
            {
                StructuredStatement.Semantic semantic => Leaf(semantic.Statement),
                StructuredStatement.Block block => block.Statements.All(Collect),
                StructuredStatement.If conditional => !Passes(conditional.Condition) && Collect(conditional.Then) && (conditional.Else is not { } otherwise || Collect(otherwise)),
                StructuredStatement.While loop => !Passes(loop.Condition) && Collect(loop.Body),
                StructuredStatement.DoWhile loop => !Passes(loop.Condition) && Collect(loop.Body),
                StructuredStatement.For loop =>
                    Leaf(loop.Initializer)
                    && (loop.ExtraInitializers.IsDefaultOrEmpty || loop.ExtraInitializers.All(Leaf))
                    && !Passes(loop.Condition)
                    && Leaf(loop.Iterator)
                    && (loop.ExtraIterators.IsDefaultOrEmpty || loop.ExtraIterators.All(Leaf))
                    && Collect(loop.Body),
                StructuredStatement.ForEach loop => loop.Item?.Id != id && !Passes(loop.Collection) && Collect(loop.Body),
                StructuredStatement.Using scope => scope.Resource.Id != id && !Passes(scope.Initializer) && Collect(scope.Body),
                StructuredStatement.GotoCase { CaseValue: { } caseValue } => !Passes(caseValue),
                StructuredStatement.Switch selection =>
                    !Passes(selection.Selector)
                    && selection.Cases.All(arm => arm.Matches.All(m => !Passes(m)) && Collect(arm.Body))
                    && Collect(selection.Default),
                StructuredStatement.Try guarded =>
                    guarded.Exception?.Id != id
                    && Collect(guarded.Body)
                    && (guarded.Catches.IsDefaultOrEmpty
                        ? Collect(guarded.Handler)
                        : guarded.Catches.All(c => c.Exception?.Id != id && (c.Filter is null || !Passes(c.Filter)) && Collect(c.Body)))
                    && (guarded.EffectiveFinally is not { } fin || Collect(fin)),
                _ => true
            };

        bool Leaf(SemanticStatement semantic)
        {
            if (semantic is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value } && target.Id == id)
            {
                values.Add(value);
                return !Passes(value);
            }

            return !StructuredLocalWrites.Writes(semantic, id);
        }

        bool Passes(SemanticExpression expression) =>
            StructuredLocalWrites.Writes(new SemanticStatement.Expression(expression, expression.Evidence), id);
    }

    /// <summary>
    /// 等式一侧去掉偏移：<paramref name="bare"/> 里的局部带偏移 k，或这样的值截成更窄的整数——截断与加减可交换，模 2^w 下
    /// <c>(int)(v - 1) == n</c> 就是 <c>(int)v == n + 1</c>（TrackTerrain 加宽到 64 位的计数器与 int 上界比）。给回去掉偏移的那一侧和 k。
    /// </summary>
    private static (SemanticExpression Side, long Offset)? Unshifted(SemanticExpression side, IReadOnlySet<int> bare) =>
        side switch
        {
            SemanticExpression.Unary
            {
                Operator: "truncate" or "cast" or "int_convert" or "uint_convert",
                Type: TypeConstraint.Integer { Width: > 1 and var narrow },
                Operand.Type: TypeConstraint.Integer { Width: var wide }
            } truncation when narrow < wide && Unshifted(truncation.Operand, bare) is var (inner, offset) =>
                (truncation with { Operand = inner }, offset),
            _ when Linear(side) is (SemanticExpression.Local { Id: var id } root, var offset and not 0) && bare.Contains(id) => (root, offset),
            _ => null
        };

    /// <summary>
    /// 整数表达式拆成「根 + 常数偏移」：<c>(x + 2) - 1</c> 是 (x, 1)。不是整数加减常数的给 (自身, 0)。
    /// 不带 f 的 <c>+</c> / <c>-</c> 本来就是整数（地址）运算，类型还停在 Conflict / 未定的也算；浮点、托管类型的不算。
    /// </summary>
    private static (SemanticExpression Root, long Offset) Linear(SemanticExpression expression)
    {
        if (expression is not SemanticExpression.Binary { Operator: "+" or "-" } sum
            || sum.Type is TypeConstraint.Float
                or TypeConstraint.ManagedReference or TypeConstraint.ManagedValue
                or TypeConstraint.ManagedByRef or TypeConstraint.Enum
                or TypeConstraint.Integer { Signedness: Signedness.Unsigned }
                or TypeConstraint.Integer { IsCharacter: true })
        {
            return (expression, 0);
        }

        var (inner, constant, sign) = (sum.Operator, sum.Left, sum.Right) switch
        {
            ("+", var left, SemanticExpression.Constant right) when SemanticConstants.TryInt64(right, out var value) => (left, value, 1),
            ("+", SemanticExpression.Constant left, var right) when SemanticConstants.TryInt64(left, out var value) => (right, value, 1),
            ("-", var left, SemanticExpression.Constant right) when SemanticConstants.TryInt64(right, out var value) => (left, value, -1),
            _ => ((SemanticExpression?)null, 0L, 0)
        };
        if (inner is null || constant is < int.MinValue or > int.MaxValue)
        {
            return (expression, 0);
        }

        var (root, offset) = Linear(inner);
        return offset + sign * constant is >= int.MinValue and <= int.MaxValue and var total ? (root, total) : (expression, 0);
    }

    /// <summary><c>root + offset</c>（偏移为负写成减）；根是整数常量、和仍在 int 范围内时直接算出来。</summary>
    /// <summary>
    /// <c>root ± |offset|</c>。新节点取 <paramref name="type"/>（被它替换的那个整数运算的类型）：计数器自己常还停在 Conflict
    /// （LLVM 把 int 计数器加宽进了 x 寄存器），拿它的类型会把原来定了宽度的 <c>2 + i</c> 变成未定型，发射成 <c>(int)((object)(i + 1))</c>
    /// （StaticShadowMap.RedistributeTileCentersEvenly）。没给整数类型时才用 root 的类型。
    /// </summary>
    private static SemanticExpression Offset(SemanticExpression root, long offset, TypeConstraint? type = null)
    {
        if (offset == 0)
        {
            return root;
        }

        var typed = type is TypeConstraint.Integer ? type : root.Type;

        if (root is SemanticExpression.Constant constant
            && SemanticConstants.TryInt64(constant, out var value)
            && value + offset is >= int.MinValue and <= int.MaxValue)
        {
            return constant with { Value = value + offset };
        }

        return new SemanticExpression.Binary(
            offset > 0 ? "+" : "-",
            root,
            new SemanticExpression.Constant(Math.Abs(offset), typed, root.Evidence),
            typed,
            root.Evidence);
    }

    /// <summary>
    /// 把体尾的双臂 if 摊成「出口 if + 留在循环里的语句」：结构化给出的出口多是这种形态，和出口在中段是同一回事。
    /// <list type="bullet">
    /// <item>if 是体末一句：一臂离开循环（以 break / return / throw 收尾），另一臂以 continue 收尾或落空（落到体末也是进下一轮）——
    /// <c>if (num &gt; 0) { count = num; continue; } else break;</c>（ShopScreen 倒序遍历）成 <c>if (num &lt;= 0) break; count = num;</c>。</item>
    /// <item>if 后面还有一段只会离开循环的语句 Z（不含标签）：一臂以 continue 收尾、另一臂落进 Z——Z 只从那一臂可达，并进那一臂：
    /// <c>if (a) { r = 1; } else { if (c) break; i++; continue; } return r;</c>（LocalizationManager.HasLanguage）成
    /// <c>if (a) { r = 1; return r; } if (c) break; i++;</c>。</item>
    /// </list>
    /// 留下的那臂末尾的 continue 去掉；臂里别的跳转仍指向这个循环，不受影响。认不出时原样返回。
    /// </summary>
    private static List<StructuredStatement> Unfold(List<StructuredStatement> statements)
    {
        var at = statements.FindLastIndex(item => item is StructuredStatement.If { Else: not null });
        if (at < 0)
        {
            return statements;
        }

        var conditional = (StructuredStatement.If)statements[at];
        var otherwise = conditional.Else!;
        var rest = statements.Skip(at + 1).Where(item => !StructuredContinuation.IsInvisible(item)).ToList();
        (SemanticExpression Condition, IEnumerable<StructuredStatement> Exit, List<StructuredStatement> Stay)? unfolded;
        if (rest.Count == 0)
        {
            unfolded = Leaves(conditional.Then) && Stays(otherwise, out var kept) ? (conditional.Condition, conditional.Then.Statements, kept)
                : Leaves(otherwise) && Stays(conditional.Then, out kept) ? (StructuredStatementFactory.Negate(conditional.Condition), otherwise.Statements, kept)
                : null;
        }
        else if (Leaves(StructuredStatementFactory.Block(rest)) && !rest.Any(StructuredLabels.ContainsLabel))
        {
            unfolded = !StructuredContinuation.EndsWithTransfer(conditional.Then) && Continues(otherwise, out var kept)
                ? (conditional.Condition, [.. conditional.Then.Statements, .. rest], kept)
                : !StructuredContinuation.EndsWithTransfer(otherwise) && Continues(conditional.Then, out kept)
                    ? (StructuredStatementFactory.Negate(conditional.Condition), [.. otherwise.Statements, .. rest], kept)
                    : null;
        }
        else
        {
            return statements;
        }

        if (unfolded is not var (exit, leave, stay))
        {
            return statements;
        }

        var test = new StructuredStatement.If(exit, StructuredStatementFactory.Block(leave), null, conditional.Evidence);
        return [.. statements.Take(at), test, .. stay];
    }

    /// <summary>本循环的 break 个数：内层循环、switch 里的属于它们自己。</summary>
    private static int Breaks(StructuredStatement statement) =>
        statement switch
        {
            StructuredStatement.Break => 1,
            StructuredStatement.Block block => block.Statements.Sum(Breaks),
            StructuredStatement.If conditional => Breaks(conditional.Then) + (conditional.Else is { } otherwise ? Breaks(otherwise) : 0),
            StructuredStatement.Using scope => Breaks(scope.Body),
            StructuredStatement.Try guarded =>
                Breaks(guarded.Body)
                + (guarded.Catches.IsDefaultOrEmpty ? Breaks(guarded.Handler) : guarded.Catches.Sum(c => Breaks(c.Body)))
                + (guarded.EffectiveFinally is { } fin ? Breaks(fin) : 0),
            _ => 0
        };

    /// <summary>块一定离开循环：末句（跳过不可见语句）是 break / return / throw / goto，或两臂都离开的 if。</summary>
    private static bool Leaves(StructuredStatement.Block block) =>
        StructuredContinuation.PreviousVisible(block.Statements, block.Statements.Length) is var last and >= 0
        && block.Statements[last] switch
        {
            StructuredStatement.Break or StructuredStatement.Goto or StructuredStatement.GotoCase => true,
            StructuredStatement.Semantic { Statement: SemanticStatement.Return or SemanticStatement.Throw } => true,
            StructuredStatement.Block inner => Leaves(inner),
            StructuredStatement.If { Else: { } elseBlock } branch => Leaves(branch.Then) && Leaves(elseBlock),
            StructuredStatement.Using scope => Leaves(scope.Body),
            StructuredStatement.Try guarded =>
                (guarded.EffectiveFinally is { } fin && Leaves(fin))
                || (Leaves(guarded.Body)
                    && (guarded.Catches.IsDefaultOrEmpty ? Leaves(guarded.Handler) : guarded.Catches.All(c => Leaves(c.Body)))),
            _ => false
        };

    /// <summary>块留在循环里：以 continue 收尾（去掉它），或者根本不转移（落到体末）。</summary>
    private static bool Stays(StructuredStatement.Block block, out List<StructuredStatement> kept) =>
        Continues(block, out kept) || !StructuredContinuation.EndsWithTransfer(block) && (kept = [.. block.Statements]) is not null;

    /// <summary>块以 continue 收尾：<paramref name="kept"/> 是去掉它之后的语句。</summary>
    private static bool Continues(StructuredStatement.Block block, out List<StructuredStatement> kept)
    {
        kept = [.. block.Statements];
        var last = StructuredContinuation.PreviousVisible(kept, kept.Count);
        if (last < 0 || kept[last] is not StructuredStatement.Continue)
        {
            return false;
        }

        kept.RemoveAt(last);
        return true;
    }

    /// <summary>
    /// 体末是拷回 <c>i = t</c>、紧接着测条件 c（<c>while (true) { …; i = t; if (c) break; }</c> 或 <c>do { …; i = t; } while (c)</c>），
    /// 体里顶层唯一一句 <c>t = i + k</c>（k 是常量，哪边都行）：定义删掉、拷回改成 <c>i = i + k</c>、条件里的 t 换成 i，
    /// 两句之间读 t 的地方写成 <c>i + k</c>——两句之间 i 没变，就是同一个值（UINavbar 的 <c>SetSiblingIndex(num3)</c> 成源码的 <c>SetSiblingIndex(i + 1)</c>）。
    /// 要求：t 循环外不读、定义之前的语句不提到 t（读到的是上一轮的值）、别处不改写 t（含经 ref / out）；
    /// 两句之间不写 i（含经 ref / out）、没有标签（别处 goto 进来时 t 不是 i + k）、没有 lambda 提到 t（闭包捕获的是变量，换成 i 就变了义）；
    /// 条件不经 ref / out 改写 i（否则条件里的 t 换成 i 就可能读到改过的值）。两句之间的 break / return 离开循环、t 再不被读；
    /// while (true) 里的 continue 回到体首、t 从没变的 i 重算，都无妨。<paramref name="continuesToCondition"/>（do-while）：本循环的 continue
    /// 直接去测条件，那里 t 还不等于 i——拷回之前都不能有。
    /// </summary>
    private static (List<StructuredStatement> Statements, SemanticExpression Condition)? NextValue(
        List<StructuredStatement> statements,
        SemanticExpression condition,
        bool continuesToCondition,
        Dictionary<int, int> total,
        Dictionary<int, int> inside)
    {
        var copyAt = statements.Count - 1;
        if (copyAt < 1
            || statements[copyAt] is not StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Assign { Target: SemanticExpression.Local copied, Value: SemanticExpression.Local next } copy
            }
            || next.Id == copied.Id)
        {
            return null;
        }

        var first = statements.FindLastIndex(copyAt - 1, item => item is StructuredStatement.Semantic
        {
            Statement: SemanticStatement.Assign { Target: SemanticExpression.Local target }
        } && target.Id == next.Id);
        if (first < 0
            || statements[first] is not StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Assign { Value: SemanticExpression.Binary { Operator: "+" } increment }
            }
            || (increment.Left, increment.Right) switch
            {
                (SemanticExpression.Local local, SemanticExpression.Constant) => local,
                (SemanticExpression.Constant, SemanticExpression.Local local) => local,
                _ => null
            } is not { } counter
            || counter.Id != copied.Id)
        {
            return null;
        }

        var before = statements.Take(first).ToList();
        var between = statements.Skip(first + 1).Take(copyAt - first - 1).ToList();
        if (total.GetValueOrDefault(next.Id) != inside.GetValueOrDefault(next.Id)
            || before.SelectMany(StructuredExpressionWalk.All).Any(node => IsLocal(node, next.Id))
            || between.Any(item => StructuredLocalWrites.Writes(item, next.Id) || StructuredLocalWrites.Writes(item, counter.Id) || StructuredLabels.ContainsLabel(item))
            || between.SelectMany(StructuredExpressionWalk.All).OfType<SemanticExpression.Lambda>()
                .Any(lambda => SemanticExpressionWalk.All(lambda).Any(node => IsLocal(node, next.Id)))
            || StructuredLocalWrites.Writes(new SemanticStatement.Expression(condition, copy.Evidence), counter.Id)
            || StructuredLocalWrites.Writes(new SemanticStatement.Expression(condition, copy.Evidence), next.Id)
            || continuesToCondition && statements.Take(copyAt).Any(ContinuesHere))
        {
            return null;
        }

        var rewritten = statements.ToList();
        for (var index = first + 1; index < copyAt; index++)
        {
            rewritten[index] = StructuredExpressionMap.Map(rewritten[index], node => IsLocal(node, next.Id) ? increment : node);
        }

        rewritten[copyAt] = new StructuredStatement.Semantic(copy with { Value = increment }, statements[copyAt].Evidence);
        rewritten.RemoveAt(first);
        return (rewritten, SemanticExpressionRewrite.Expression(condition, node => IsLocal(node, next.Id) ? counter : node));

        static bool IsLocal(SemanticExpression node, int id) => node is SemanticExpression.Local local && local.Id == id;
    }

    /// <summary>本循环的 continue：内层循环里的属于它们自己，switch 里的仍是本循环的。</summary>
    private static bool ContinuesHere(StructuredStatement statement) =>
        statement switch
        {
            StructuredStatement.Continue => true,
            StructuredStatement.Block block => block.Statements.Any(ContinuesHere),
            StructuredStatement.If conditional => ContinuesHere(conditional.Then) || conditional.Else is { } otherwise && ContinuesHere(otherwise),
            StructuredStatement.Using scope => ContinuesHere(scope.Body),
            StructuredStatement.Try guarded =>
                ContinuesHere(guarded.Body)
                || ContinuesHere(guarded.Handler)
                || (!guarded.Catches.IsDefaultOrEmpty && guarded.Catches.Any(c => ContinuesHere(c.Body)))
                || (guarded.Finally is { } fin && ContinuesHere(fin)),
            StructuredStatement.Switch selection => selection.Cases.Any(item => ContinuesHere(item.Body)) || ContinuesHere(selection.Default),
            _ => false
        };

    /// <summary>每个局部被读的次数（整句赋值、for 的初值 / 步进、foreach / using / catch 声明的局部作为写入目标不算读）。</summary>
    private static Dictionary<int, int> Reads(StructuredStatement statement)
    {
        var counts = new Dictionary<int, int>();
        Count(statement);
        return counts;

        void Count(StructuredStatement item)
        {
            switch (item)
            {
                case StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local, Value: var value } }:
                    Expression(value);
                    break;
                case StructuredStatement.For loop:
                    Expression(loop.Initializer.Value);
                    if (!loop.ExtraInitializers.IsDefaultOrEmpty)
                    {
                        foreach (var extra in loop.ExtraInitializers)
                        {
                            Expression(extra.Value);
                        }
                    }

                    Expression(loop.Condition);
                    Expression(loop.Iterator.Value);
                    if (!loop.ExtraIterators.IsDefaultOrEmpty)
                    {
                        foreach (var extra in loop.ExtraIterators)
                        {
                            Expression(extra.Value);
                        }
                    }

                    Count(loop.Body);
                    break;
                case StructuredStatement.ForEach loop:
                    Expression(loop.Collection);
                    Count(loop.Body);
                    break;
                case StructuredStatement.Using scope:
                    Expression(scope.Initializer);
                    Count(scope.Body);
                    break;
                case StructuredStatement.Try guarded:
                    Count(guarded.Body);
                    Count(guarded.Handler);
                    if (!guarded.Catches.IsDefaultOrEmpty)
                    {
                        foreach (var clause in guarded.Catches)
                        {
                            if (clause.Filter is { } filter)
                            {
                                Expression(filter);
                            }

                            Count(clause.Body);
                        }
                    }

                    if (guarded.Finally is { } fin)
                    {
                        Count(fin);
                    }

                    break;
                case StructuredStatement.Block block:
                    foreach (var child in block.Statements)
                    {
                        Count(child);
                    }

                    break;
                case StructuredStatement.If conditional:
                    Expression(conditional.Condition);
                    Count(conditional.Then);
                    if (conditional.Else is { } otherwise)
                    {
                        Count(otherwise);
                    }

                    break;
                case StructuredStatement.While loop:
                    Expression(loop.Condition);
                    Count(loop.Body);
                    break;
                case StructuredStatement.DoWhile loop:
                    Count(loop.Body);
                    Expression(loop.Condition);
                    break;
                case StructuredStatement.Switch selection:
                    Expression(selection.Selector);
                    foreach (var arm in selection.Cases)
                    {
                        Count(arm.Body);
                    }

                    Count(selection.Default);
                    break;
                default:
                    // 其余语句（含 dispatcher）里出现的局部一律按读算。
                    foreach (var node in StructuredExpressionWalk.All(item))
                    {
                        Add(node);
                    }

                    break;
            }
        }

        void Expression(SemanticExpression expression)
        {
            foreach (var node in SemanticExpressionWalk.All(expression))
            {
                Add(node);
            }
        }

        void Add(SemanticExpression node)
        {
            if (node is SemanticExpression.Local local)
            {
                counts[local.Id] = counts.GetValueOrDefault(local.Id) + 1;
            }
        }
    }

    /// <summary>
    /// 只在寄存器 / 栈上算、不会抛：常量、局部、形参与它们的整数 / 浮点运算和数值转换（整数除法、取余、引用转换除外——会抛），
    /// 栈上值类型的字段读，不会抛的纯库函数，Unity 数学值类型的构造。多在出口那条路上算一次看不出差别。
    /// </summary>
    private static bool IsRegisterOnly(SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.Constant or SemanticExpression.Local or SemanticExpression.Parameter => true,
            SemanticExpression.Binary binary => binary.Operator is not ("/" or "%" or "/u" or "%u") && IsRegisterOnly(binary.Left) && IsRegisterOnly(binary.Right),
            // 数值之间的转换不会抛；引用转换（castclass）、装箱/拆箱与自增自减均不可重排。
            SemanticExpression.Unary unary =>
                unary.Operator is not ("pre_inc" or "post_inc" or "pre_dec" or "post_dec" or "box" or "unbox")
                && (unary.Operator is not "cast" || IsNumeric(unary.Type) && IsNumeric(unary.Operand.Type))
                && IsRegisterOnly(unary.Operand),
            // 栈上值类型（值类型局部 / 形参及其值类型字段）的字段读：不为空，只有写这个局部才改得了它
            // （条件里经 ref / 实例方法写它的，调用方按 conditionMayWrite 挡住）。Car.OnCollisionEnter 的 `num6 += normal.y`。
            SemanticExpression.Field { IsStatic: false, Receiver: { } owner } => OnStack(owner),
            // 不会抛的纯函数：Unity 数学类型的静态方法 / 运算符（契约同 KnownPureCalls，C# 实现里没有异常路径）与 Math.Min / Max；
            // 别的 System.Math 不收（Math.Abs(int.MinValue)、MathF.Sign(NaN) 会抛）。OffTrackFailTrigger 的 `num2 = Mathf.Min(num2, num8)`。
            SemanticExpression.Call { Method: { DeclaringType: var owner, Name: var name } } call =>
                KnownPureCalls.IsPure(call)
                && (owner.Namespace == "UnityEngine" || name is "Min" or "Max")
                && call.Arguments.All(IsRegisterOnly),
            // Unity 数学值类型的构造（就地构造、不分配，构造器只写字段）。
            SemanticExpression.NewObject created => KnownPureCalls.IsPure(created) && created.Arguments.All(IsRegisterOnly),
            _ => false
        };

    /// <summary>值类型局部、按值传入的值类型形参，以及它们的（嵌套）值类型字段。</summary>
    private static bool OnStack(SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.Local { Type: TypeConstraint.ManagedValue } => true,
            SemanticExpression.Parameter { Index: >= 0, Type: TypeConstraint.ManagedValue } => true,
            SemanticExpression.Field { IsStatic: false, Receiver: { } inner, Type: TypeConstraint.ManagedValue } => OnStack(inner),
            _ => false
        };

    private static bool IsNumeric(TypeConstraint type) => type is TypeConstraint.Integer or TypeConstraint.Float;

    private static bool Writes(StructuredStatement statement, int localId) =>
        statement is not (StructuredStatement.Semantic or StructuredStatement.Block or StructuredStatement.If
            or StructuredStatement.While or StructuredStatement.DoWhile or StructuredStatement.For
            or StructuredStatement.ForEach or StructuredStatement.Using or StructuredStatement.Switch
            or StructuredStatement.Try or StructuredStatement.Break or StructuredStatement.Continue)
        || StructuredLocalWrites.Writes(statement, localId);
}
