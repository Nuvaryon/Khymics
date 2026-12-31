using System.Collections.Immutable;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 循环头上先读后测的 <c>while (true)</c> 写回循环条件：
/// <c>while (true) { data = DataFortune.data; arr = data.rewards_state; if (num &gt;= arr.Length) break; arr[num] = false; num++; }</c>
/// → <c>while (num &lt; DataFortune.data.rewards_state.Length) { arr' = DataFortune.data.rewards_state; arr'[num] = false; num++; } data = DataFortune.data; …</c>
/// （FortuneManager.NewDayEvent，源码 <c>for (…; i &lt; DataFortune.data.rewards_state.Length; i++) DataFortune.data.rewards_state[i] = false;</c>）。
/// 编译器把条件里的读和体里同一个读并成一次、放在每圈开头；条件一测就出口，结构化只能写成 <c>while (true)</c> + break。
///
/// 循环头 H 是一串「局部 = 纯读」（字面量、局部、形参、字段、下标简单的数组元素、纯取值访问器和它们的运算，不调用、不分配）：
/// 代进条件 C 里求值的读与 H 那次是同一些读（C 测完到体的开头、break 到循环后的第一句之间都没有别的求值），所以条件写成
/// <c>!C[v := e]</c>，体开头照抄一份 H（换成新局部，后面的单次使用内联才能把它代掉），循环之后要用 v 时再抄一份（用原来的局部）。
/// 每个 v 第一次出现得在 C 不带短路的那一段（<c>a || b</c> 只算 a）：H 无条件地读，编译器不会把可能抛异常的读提到短路之前，
/// 条件里也就得无条件地读到它。体里还有别的 break 时，循环后的 v 不是出口那一刻重读的值，不收（v 循环后不用时照收）；
/// H 读到上一圈留下的头局部（<c>i = i + 1</c>）、循环里有标签 / goto、体里有 lambda 读 v 时不动。
/// <para>
/// H 的第一句可以是一次调用（<c>int count = list.Count;</c>，Car.RefreshOutlineTargets、TrackSection 的 <c>sharedMesh.subMeshCount</c>，源码
/// <c>for (…; i &lt; list.Count; i++)</c>）：它的值只在条件里读一次、体里和循环后都不用，代进条件之后每圈仍只调用一次
/// （连同它的接收者、实参一起挪，求值的次数与先后不变）；不按地址交出局部。H 里其余的读在原程序里排在调用之后，代进条件时也得在调用之后求值——
/// 条件里按求值次序排在调用之前的只能是寄存器上的值（局部、形参、常量、局部数组的长度与不会抛的二元运算，且不是 lambda 体里会写的局部），
/// 体开头、循环后抄的那几句读本来就在条件之后。
/// </para>
/// </summary>
public sealed class StructuredHeadReadLoopPass : IStructuredResugaringPass
{
    public StructuredStatement.Block Rewrite(StructuredStatement.Block body, StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        var counts = StructuredExpressionWalk.CountLocals(body);
        var next = new Dictionary<int, int>();
        foreach (var local in StructuredExpressionWalk.All(body).OfType<SemanticExpression.Local>())
        {
            var bucket = SemanticLocalRenumbering.Bucket(local.Id);
            next[bucket] = Math.Max(next.GetValueOrDefault(bucket), local.Id + 1);
        }

        var rewriter = new Rewriter(counts, next, LambdaWritten(body));
        return rewriter.Block(body);
    }

    /// <summary>lambda 体（直线体，或块图的各块）里被改写的局部：调用时可能执行那个体、改写外层的局部（块图体自己的局部不会出现在外层条件里）。</summary>
    private static HashSet<int> LambdaWritten(StructuredStatement.Block body)
    {
        var written = new HashSet<int>();
        foreach (var lambda in StructuredExpressionWalk.All(body).OfType<SemanticExpression.Lambda>())
        {
            foreach (var inner in lambda.BodyStatements)
            {
                var (locals, _, _) = StructuredLocalWrites.MutatedVariablesOf(inner);
                written.UnionWith(locals);
            }

            if (lambda.StructuredBody is { } structured)
            {
                foreach (var inner in StructuredExpressionWalk.Semantics(structured))
                {
                    var (locals, _, _) = StructuredLocalWrites.MutatedVariablesOf(inner);
                    written.UnionWith(locals);
                }

                foreach (var expr in StructuredExpressionWalk.Evaluated(structured))
                {
                    switch (expr)
                    {
                        case SemanticExpression.Unary unary when SemanticAliasing.IsMutatingUnary(unary) || SemanticAliasing.IsAddressTakenUnary(unary):
                            if (StructuredLocalWrites.AnyLocalRoot(unary.Operand) is { } uLocal)
                            {
                                written.Add(uLocal.Id);
                            }

                            break;
                        case SemanticExpression.AddressOf addr:
                            if (StructuredLocalWrites.AnyLocalRoot(addr.Target) is { } aLocal)
                            {
                                written.Add(aLocal.Id);
                            }

                            break;
                    }
                }
            }
        }

        return written;
    }

    private sealed class Rewriter(IReadOnlyDictionary<int, int> counts, Dictionary<int, int> next, HashSet<int> lambdaWritten)
    {
        public StructuredStatement.Block Block(StructuredStatement.Block block)
        {
            var statements = block.Statements.Select(Statement).ToList();
            var changed = statements.Where((statement, index) => !ReferenceEquals(statement, block.Statements[index])).Any();
            for (var index = 0; index < statements.Count; index++)
            {
                if (statements[index] is not StructuredStatement.While { Condition: SemanticExpression.Constant { Value: true } } loop
                    || Rewrite(loop) is not { } rewritten)
                {
                    continue;
                }

                statements[index] = rewritten.Loop;
                statements.InsertRange(index + 1, rewritten.After);
                index += rewritten.After.Count;
                changed = true;
            }

            return changed ? block with { Statements = [.. statements] } : block;
        }

        private (StructuredStatement Loop, IReadOnlyList<StructuredStatement> After)? Rewrite(StructuredStatement.While loop)
        {
            var body = loop.Body.Statements;
            var head = new List<SemanticStatement.Assign>();
            SemanticExpression.Call? called = null;
            var at = 0;
            for (; at < body.Length; at++)
            {
                if (body[at] is StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local, Value: var value } assign }
                    && (IsPure(value) || at == 0 && IsPlainCall(value)))
                {
                    head.Add(assign);
                    called ??= at == 0 && !IsPure(value) ? (SemanticExpression.Call)value : null;
                    continue;
                }

                break;
            }

            if (head.Count == 0
                || at >= body.Length
                || body[at] is not StructuredStatement.If { Else: null, Condition: var condition, Then: var then }
                || then.Statements.Where(statement => !StructuredContinuation.IsInvisible(statement)).ToList() is not [StructuredStatement.Break]
                || Jumps(loop.Body))
            {
                return null;
            }

            var locals = head.Select(assign => ((SemanticExpression.Local)assign.Target).Id).ToList();
            // 同一个局部在 H 里赋两次：代入次序说不清，不动。
            if (locals.Distinct().Count() != locals.Count)
            {
                return null;
            }

            // 只有一句、读自己的递推（`t = t.parent; if (!t) break; …`，I2 LanguageSource.GetSourceName 沿父链上溯）：每圈测试之前恰好求值一次，
            // 就是 `for (t = t.parent; t; t = t.parent) { … }`——初值和步进各是那一句，体里的 continue 落到步进再测，与回到循环头一样。
            // 整数的递推是计数器（`i = i + 1; if (i >= n) break;`），交给 StructuredLoopCounterPass 的头部步进收成 `for (i = 0; i < n; i++)`。
            var rest = body.Skip(at + 1).ToList();
            var restBlock = new StructuredStatement.Block([.. rest], loop.Body.Evidence);
            if (head is [{ Target: SemanticExpression.Local { Type: not TypeConstraint.Integer and not TypeConstraint.ManagedByRef } recurrent } step]
                && called is null
                && IsPure(condition)
                && SemanticExpressionWalk.All(step.Value).Any(node => node is SemanticExpression.Local { Id: var id } && id == recurrent.Id)
                && !lambdaWritten.Contains(recurrent.Id)
                && !LambdaReads(restBlock, [recurrent.Id]))
            {
                return (new StructuredStatement.For(step, StructuredStatementFactory.Negate(condition), step, restBlock, loop.Evidence), []);
            }

            // H 里的读只能读前面已经定义的头局部。读自己（CardsObject 的 num2 = num2 + 1）或排在后面的，读到的是上一圈留下的值：
            // 那是跨圈的状态，体里换成新局部抄一份就断了递推（循环里再也不加一），不动。
            for (var position = 0; position < head.Count; position++)
            {
                if (SemanticExpressionWalk.All(head[position].Value)
                    .OfType<SemanticExpression.Local>()
                    .Any(local => locals.IndexOf(local.Id) >= position))
                {
                    return null;
                }
            }

            // 调用的值只在条件里直接读一次（目标一次、条件里一次）：体里、循环后都不用抄它，H 里别的读也不读它（否则抄那句读时连调用一起抄）。
            if (called is not null
                && (counts.GetValueOrDefault(locals[0]) != 2
                    || SemanticExpressionWalk.All(condition).Count(node => node is SemanticExpression.Local { Id: var id } && id == locals[0]) != 1))
            {
                return null;
            }

            // 头里有访存/调用时，条件本身不能带副作用或与头重新排序（如 B() && h）。
            if (!head.All(assign => CannotThrow(assign.Value) && !HasHeapOrCallRead(assign.Value))
                && !IsPure(condition))
            {
                return null;
            }

            var inside = StructuredExpressionWalk.CountLocals(loop.Body);
            var usedAfter = locals.Where(id => counts.GetValueOrDefault(id) > inside.GetValueOrDefault(id)).ToList();
            if (usedAfter.Count > 0 && Breaks(restBlock) > 0
                || LambdaReads(restBlock, locals)
                || !InUnconditionalPrefix(condition, head))
            {
                return null;
            }

            // 条件：H 自后往前代进 C（后面的定义可能读前面的局部）。
            var substituted = condition;
            for (var position = head.Count - 1; position >= 0; position--)
            {
                var id = locals[position];
                var value = head[position].Value;
                substituted = SemanticExpressionMap.Map(substituted, expression =>
                    expression is SemanticExpression.Local local && local.Id == id ? value : expression);
            }

            if (called is not null && !OnlyRegistersBefore(substituted, called))
            {
                return null;
            }

            // 体：H 换成新局部抄一份放在开头，体里对这些局部的读写一并换名。
            var renamed = locals.ToDictionary(id => id, Fresh);
            SemanticExpression Rename(SemanticExpression expression) =>
                expression is SemanticExpression.Local local && renamed.TryGetValue(local.Id, out var fresh)
                    ? local with { Id = fresh }
                    : expression;
            // 只抄体里用到的头局部（连同它们读的前面那几个）：没人读的那句读不能留着——它可能抛异常，死代码删除也不敢删它。
            var restCounts = StructuredExpressionWalk.CountLocals(restBlock);
            var copiedHead = Needed(head, locals.Where(id => restCounts.GetValueOrDefault(id) > 0))
                .Select(assign => (StructuredStatement)new StructuredStatement.Semantic(
                    SemanticExpressionMap.Map(assign, Rename),
                    assign.Evidence))
                .ToList();
            var newBody = new StructuredStatement.Block(
                [.. copiedHead, .. rest.Select(statement => StructuredExpressionMap.Map(statement, Rename))],
                loop.Body.Evidence);
            var rewrittenLoop = new StructuredStatement.While(StructuredStatementFactory.Negate(substituted), newBody, loop.Evidence);
            IReadOnlyList<StructuredStatement> after = Needed(head, usedAfter)
                .Select(assign => (StructuredStatement)new StructuredStatement.Semantic(assign, assign.Evidence))
                .ToList();
            return (rewrittenLoop, after);
        }

        /// <summary>头里 <paramref name="wanted"/> 这些局部的定义，连同它们（递归地）读到的前面那些头局部的定义，按原顺序。</summary>
        private static List<SemanticStatement.Assign> Needed(IReadOnlyList<SemanticStatement.Assign> head, IEnumerable<int> wanted)
        {
            var needed = new HashSet<int>(wanted);
            var kept = new List<SemanticStatement.Assign>();
            for (var position = head.Count - 1; position >= 0; position--)
            {
                if (!needed.Contains(((SemanticExpression.Local)head[position].Target).Id))
                {
                    continue;
                }

                kept.Insert(0, head[position]);
                foreach (var local in SemanticExpressionWalk.All(head[position].Value).OfType<SemanticExpression.Local>())
                {
                    needed.Add(local.Id);
                }
            }

            return kept;
        }

        private int Fresh(int id)
        {
            var bucket = SemanticLocalRenumbering.Bucket(id);
            var fresh = next.GetValueOrDefault(bucket, id + 1);
            next[bucket] = fresh + 1;
            return fresh;
        }

        /// <summary>
        /// 每个 H 局部（或读它的后面那个 H 局部）都出现在条件不带短路的那一段：<c>a || b</c>、<c>a &amp;&amp; b</c> 只算 a，
        /// 选择式只算条件。不会抛的读（<see cref="CannotThrow"/>）不在条件里也行：那一圈少读一次看不出来，体开头、循环后要用时照抄。
        /// </summary>
        private static bool InUnconditionalPrefix(SemanticExpression condition, IReadOnlyList<SemanticStatement.Assign> head)
        {
            var reached = new HashSet<int>(
                Prefix(condition).OfType<SemanticExpression.Local>().Select(local => local.Id));
            for (var position = head.Count - 1; position >= 0; position--)
            {
                var id = ((SemanticExpression.Local)head[position].Target).Id;
                if (!reached.Contains(id))
                {
                    if (CannotThrow(head[position].Value))
                    {
                        continue;
                    }

                    return false;
                }

                foreach (var local in SemanticExpressionWalk.All(head[position].Value).OfType<SemanticExpression.Local>())
                {
                    reached.Add(local.Id);
                }
            }

            return true;
        }

        private static IEnumerable<SemanticExpression> Prefix(SemanticExpression expression) =>
            expression switch
            {
                SemanticExpression.Binary { Operator: "&&" or "||" or "??" } logical => Prefix(logical.Left),
                SemanticExpression.Unary { Operator: "!" } negated => Prefix(negated.Operand),
                SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "select" or "cselect", Arguments: [var test, ..] } => Prefix(test),
                _ => SemanticExpressionWalk.All(expression)
            };

        private static bool HasHeapOrCallRead(SemanticExpression expression) =>
            SemanticExpressionWalk.All(expression).Any(node => node is SemanticExpression.Field
                or SemanticExpression.ArrayElement
                or SemanticExpression.Call
                or SemanticExpression.Dereference);

        /// <summary>一次调用，不按地址交出局部（被调方改不了这里的局部）。</summary>
        private static bool IsPlainCall(SemanticExpression expression) =>
            expression is SemanticExpression.Call call
            && (call.ParameterTypes.IsDefault || !call.ParameterTypes.Any(type => type is TypeConstraint.ManagedByRef));

        /// <summary>
        /// 按求值次序（左到右、子先于父）走到 <paramref name="call"/> 之前，求过值的都只是寄存器上的值：常量、形参、
        /// 不在 lambda 体里被改写的局部、这样的数组的长度（数组长度不可变），以及不会抛的二元运算。调用改不了它们，挪到调用之前求值看不出来
        /// （TrackSection 的 <c>i &lt; Math.Min(sharedMaterials.Length, sharedMesh.subMeshCount)</c>）。
        /// </summary>
        private bool OnlyRegistersBefore(SemanticExpression expression, SemanticExpression call)
        {
            var reached = false;
            return Walk(expression) && reached;

            bool Walk(SemanticExpression node)
            {
                if (ReferenceEquals(node, call))
                {
                    reached = true;
                    return true;
                }

                foreach (var child in Operands(node))
                {
                    if (!Walk(child))
                    {
                        return false;
                    }

                    if (reached)
                    {
                        return true;
                    }
                }

                return node switch
                {
                    SemanticExpression.Constant or SemanticExpression.Parameter => true,
                    SemanticExpression.Local local => !lambdaWritten.Contains(local.Id),
                    SemanticExpression.Field { IsStatic: false, Key.Name: "Length" } length =>
                        length.Key.DeclaringType is { Namespace: "System", Name: "Array" } || ManagedArrayType.IsArray(length.Key.DeclaringType),
                    SemanticExpression.Binary binary => binary.Operator is not ("/" or "%" or "/u" or "%u" or "sdiv" or "udiv" or "srem" or "urem" or "div.un" or "rem.un"),
                    _ => false
                };
            }

            static IEnumerable<SemanticExpression> Operands(SemanticExpression node) =>
                node switch
                {
                    SemanticExpression.Binary binary => [binary.Left, binary.Right],
                    SemanticExpression.Unary unary => [unary.Operand],
                    SemanticExpression.Field { Receiver: { } receiver } => [receiver],
                    SemanticExpression.ArrayElement element => element.ExtraIndices.IsDefaultOrEmpty
                        ? (element.Second is { } second ? [element.Array, element.Index, second] : [element.Array, element.Index])
                        : [element.Array, element.Index, .. element.ExtraIndices],
                    SemanticExpression.Call call => call.Receiver is { } receiver ? [receiver, .. call.Arguments] : call.Arguments,
                    SemanticExpression.NewObject created => created.Arguments,
                    SemanticExpression.RuntimeIntrinsic intrinsic => intrinsic.Arguments,
                    _ => []
                };
        }

        /// <summary>不会抛的读：常量、形参、局部、this 的实例字段（静态字段可能触发 .cctor）。</summary>
        private static bool CannotThrow(SemanticExpression expression) =>
            expression is SemanticExpression.Constant or SemanticExpression.Parameter or SemanticExpression.Local
                or SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.Parameter { Index: < 0 } };

        /// <summary>
        /// 纯读：不调用、不分配、不写（取值访问器另算）；整数除法会抛，也不算。按契约纯的 / 只读的调用（<see cref="Semantics.KnownPureCalls"/>：
        /// 引擎取值 <c>gameObject.activeSelf</c>、<c>list.Count</c>）也是读——不写托管对象，多求值一次读到的还是那个值（bdg UIExtensions.IsActive）。
        /// </summary>
        private static bool IsPure(SemanticExpression expression) =>
            expression switch
            {
                SemanticExpression.Constant or SemanticExpression.Local or SemanticExpression.Parameter => true,
                SemanticExpression.Field field => field.Receiver is null || IsPure(field.Receiver),
                SemanticExpression.ArrayElement element =>
                    IsPure(element.Array)
                    && IsPure(element.Index)
                    && (element.Second is null || IsPure(element.Second))
                    && (element.ExtraIndices.IsDefaultOrEmpty || element.ExtraIndices.All(IsPure)),
                SemanticExpression.Call call when Semantics.KnownPureCalls.IsPure(call) || Semantics.KnownPureCalls.IsReadOnly(call) =>
                    (call.Receiver is null || IsPure(call.Receiver)) && call.Arguments.All(IsPure),
                SemanticExpression.Call call => Semantics.InlinedAccessorPurity.IsPureLoad(call) && call.Receiver is not null && IsPure(call.Receiver),
                SemanticExpression.Unary unary =>
                    unary.Operator is not ("as" or "cast" or "unbox" or "unbox_any" or "checked_cast" or "*" or "deref" or "box")
                    && !SemanticAliasing.IsMutatingUnary(unary)
                    && !SemanticAliasing.IsAddressTakenUnary(unary)
                    && IsPure(unary.Operand),
                SemanticExpression.Binary binary =>
                    binary.Operator is not ("/" or "%" or "/u" or "%u" or "sdiv" or "udiv" or "srem" or "urem" or "div.un" or "rem.un")
                    && IsPure(binary.Left)
                    && IsPure(binary.Right),
                _ => false
            };

        /// <summary>体里本循环的 break（内层循环、switch 里的不算）。</summary>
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

        /// <summary>循环里有标签 / goto / 外跳 goto case：别处可能跳进来或跳出。</summary>
        private static bool Jumps(StructuredStatement statement, bool insideSwitch = false) =>
            statement switch
            {
                StructuredStatement.Label or StructuredStatement.Goto => true,
                StructuredStatement.GotoCase => !insideSwitch,
                StructuredStatement.Block block => block.Statements.Any(child => Jumps(child, insideSwitch)),
                StructuredStatement.If conditional => Jumps(conditional.Then, insideSwitch) || conditional.Else is { } otherwise && Jumps(otherwise, insideSwitch),
                StructuredStatement.While inner => Jumps(inner.Body, insideSwitch),
                StructuredStatement.DoWhile inner => Jumps(inner.Body, insideSwitch),
                StructuredStatement.For inner => Jumps(inner.Body, insideSwitch),
                StructuredStatement.ForEach inner => Jumps(inner.Body, insideSwitch),
                StructuredStatement.Using scope => Jumps(scope.Body, insideSwitch),
                StructuredStatement.Switch selection => selection.Cases.Any(item => Jumps(item.Body, insideSwitch: true)) || Jumps(selection.Default, insideSwitch: true),
                StructuredStatement.Try guarded =>
                    Jumps(guarded.Body, insideSwitch)
                    || (guarded.Catches.IsDefaultOrEmpty ? Jumps(guarded.Handler, insideSwitch) : guarded.Catches.Any(c => Jumps(c.Body, insideSwitch)))
                    || (guarded.EffectiveFinally is { } fin && Jumps(fin, insideSwitch)),
                _ => false
            };

        private static bool LambdaReads(StructuredStatement statement, IReadOnlyList<int> locals) =>
            StructuredExpressionWalk.All(statement)
                .OfType<SemanticExpression.Lambda>()
                .Any(lambda => lambda.BodyStatements.SelectMany(SemanticExpressionWalk.All)
                    .Concat(lambda.StructuredBody is { } sb ? StructuredExpressionWalk.All(sb) : [])
                    .OfType<SemanticExpression.Local>()
                    .Any(local => locals.Contains(local.Id)));

        private StructuredStatement Statement(StructuredStatement statement) =>
            StructuredRewrite.MapBlocks(statement, Block);
    }
}
