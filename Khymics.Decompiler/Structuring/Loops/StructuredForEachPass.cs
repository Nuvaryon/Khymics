using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 把 C# 编译器为 <c>foreach</c> 生成的展开收回去：
/// <code>
/// en = coll.GetEnumerator();
/// try { while (en.MoveNext()) { cur = en.Current; 体 } }
/// catch (…) { …personality…; en.Dispose(); … }      // finally 的异常路
/// en.Dispose();                                       // finally 的正常路
/// </code>
/// 枚举器局部在 try 之外只在这三处出现（GetEnumerator 的目标、正常路的 Dispose、
/// 处理器里的 Dispose）；处理器里除 Dispose、Itanium personality（<c>__cxa_*</c>、resume、合成 noreturn）
/// 之外的调用，都得在 try 之后的续流里也出现（il2cpp 的 finally 把续流复制进了异常路）。
/// 自定义 Current 每轮必须在首次可观察的求值处读取一次。已知可重复读取的枚举器可复用同一元素。
/// </summary>
public sealed class StructuredForEachPass : IStructuredResugaringPass
{
    public StructuredStatement.Block Rewrite(
        StructuredStatement.Block body,
        StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        var fresh = new FreshIds(body)
        {
            EmptyMethods = context.FieldLookup as IEmptyMethodLookup,
            Mentions = CountMentions(body)
        };
        var rewritten = RewriteBlock(body, fresh);
        return fresh.Folded ? DropItemDeclarations(DropUnusedDefaults(rewritten)) : rewritten;
    }

    /// <param name="root">
    /// 新局部与原局部同段取号（<see cref="StructuredLocalNumbering"/>）：按全体最大号加一会落进嵌套 lambda 的编号段，
    /// 与那个 lambda 自己结构化时造的循环变量撞号（g2 GameCamera.PushOutOfColliders 与它的局部函数 IsStrictlyValid 共用了 item#1102180）。
    /// </param>
    private sealed class FreshIds(StructuredStatement.Block root)
    {
        private readonly StructuredLocalNumbering numbering = new(root);
        private HashSet<int>? aliasedLocals;
        private readonly HashSet<int> aliasedParameters = [];
        private Dictionary<int, int>? occurrences;

        private void CollectAliases()
        {
            if (aliasedLocals is not null)
                return;
            aliasedLocals = [];
            SemanticAliasing.CollectAliased(root, AliasPinOptions.ForStructuringAliasPinning, aliasedLocals, aliasedParameters);
        }

        public bool HasExposedOperand(SemanticExpression expression)
        {
            foreach (var operand in SemanticExpressionWalk.Evaluated(expression))
            {
                if (operand is not (SemanticExpression.Local or SemanticExpression.Parameter))
                    continue;
                CollectAliases();
                if (operand is SemanticExpression.Local local && aliasedLocals!.Contains(local.Id)
                    || operand is SemanticExpression.Parameter parameter && aliasedParameters.Contains(parameter.Index))
                    return true;
            }
            return false;
        }

        // The exception path of a user getter can observe even a constant
        // assignment when the local escapes the loop or has a storage alias.
        public bool IsPrivateTo(int id, Dictionary<int, int> inBody)
        {
            CollectAliases();
            occurrences ??= StructuredExpressionWalk.CountLocals(root);
            return !aliasedLocals!.Contains(id) && occurrences.TryGetValue(id, out var count)
                && count == inBody.GetValueOrDefault(id);
        }

        /// <summary>
        /// 枚举器类型的 <c>Dispose()</c> 是否被证明为空方法。空 Dispose 的 <c>bl</c> 在降层时整条丢掉，
        /// 结构体枚举器的 <c>foreach</c> 因此在机器码里没有 finally 的痕迹。
        /// </summary>
        public IEmptyMethodLookup? EmptyMethods { get; init; }

        public bool Folded { get; set; }

        /// <summary>整个方法里每个局部出现的次数（不算 <c>x = Default()</c> / <c>Uninitialized()</c> 提升声明）。</summary>
        public Dictionary<int, int> Mentions { get; init; } = [];

        /// <summary>与 <paramref name="near"/> 同段的新编号；段满了为 null（不收这个 foreach）。</summary>
        public int? Take(int near) => numbering.Allocate(near);
    }

    private static Dictionary<int, int> CountMentions(StructuredStatement.Block body)
    {
        var counts = new Dictionary<int, int>();
        foreach (var statement in body.Statements)
        {
            if (statement is StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local,
                        Value: SemanticExpression.RuntimeIntrinsic { Name: "Default" or "Uninitialized" }
                    }
                })
            {
                continue;
            }

            foreach (var local in StructuredExpressionWalk.All(statement).OfType<SemanticExpression.Local>())
            {
                counts[local.Id] = counts.GetValueOrDefault(local.Id) + 1;
            }
        }

        return counts;
    }

    private static StructuredStatement.Block RewriteBlock(StructuredStatement.Block block, FreshIds fresh)
    {
        var statements = block.Statements.Select(statement => RewriteNested(statement, fresh)).ToList();
        var output = new List<StructuredStatement>(statements.Count);
        for (var index = 0; index < statements.Count; index++)
        {
            CollapseEnumeratorCopy(statements, index, fresh);
            SinkEnumeratorIntoArms(statements, index, fresh);
            ExpandContainsLoop(statements, index);
            if (TryFold(statements, index, fresh, out var folded, out var consumed))
            {
                // 提前的循环不变量和 foreach 一起返回成一个 Block：直接摊进当前层，别多一层大括号。
                if (folded is StructuredStatement.Block spliced)
                {
                    output.AddRange(spliced.Statements);
                }
                else
                {
                    output.Add(folded);
                }

                index = consumed;
                fresh.Folded = true;
                continue;
            }

            output.Add(statements[index]);
        }

        return StructuredStatementFactory.Block(output);
    }

    /// <summary>
    /// async 里的 foreach：枚举器要跨 await，C# 把它放进状态机字段（<c>&lt;&gt;7__wrap1 = coll.GetEnumerator()</c>），大结构体逐段拷进去，走完再清零。
    /// 折回宿主之后是 <c>a = coll.GetEnumerator(); b = default; b._list = a._list; b._current = a.Current; while (b.MoveNext()) { … } b._list = null; …</c>。
    /// a 只出现在这几句里时 b 就是 a：拷贝、清零都去掉，循环按 a 收。
    /// </summary>
    private static void CollapseEnumeratorCopy(List<StructuredStatement> statements, int start, FreshIds fresh)
    {
        if (!TryGetEnumerator(statements[start], out var source, out _) || source is null)
        {
            return;
        }

        var cursor = start + 1;
        var copied = new HashSet<int>();
        var mentions = 0;
        for (; cursor < statements.Count; cursor++)
        {
            switch (statements[cursor])
            {
                case StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local,
                        Value: SemanticExpression.RuntimeIntrinsic { Name: "Default" or "Uninitialized" }
                    }
                }:
                    continue;
                case StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign { Target: SemanticExpression.Field written, Value: var value }
                } when RootLocalId(written) is { } holder && RootLocalId(value) == source.Id && holder != source.Id:
                    copied.Add(holder);
                    mentions += SemanticExpressionWalk.All(value).OfType<SemanticExpression.Local>().Count(local => local.Id == source.Id);
                    continue;
            }

            break;
        }

        // 整颗拷进了提升字段（逐段拷贝已经并成一次赋值）：循环直接打在这颗上，只剩走完的清零。
        if (copied.Count == 0
            && cursor < statements.Count
            && statements[cursor] is StructuredStatement.While direct
            && EnumeratorOf(direct)?.Id == source.Id)
        {
            var tail = cursor + 1;
            while (tail < statements.Count && IsEnumeratorClear(statements[tail], source.Id))
            {
                // 这几句没了，后面按使用次数判断枚举器有没有别的用处时不能再算它们。
                fresh.Mentions[source.Id] = fresh.Mentions.GetValueOrDefault(source.Id) - 1;
                tail++;
            }

            statements.RemoveRange(cursor + 1, tail - cursor - 1);
            return;
        }

        if (copied.Count != 1
            || cursor >= statements.Count
            || statements[cursor] is not StructuredStatement.While loop
            || EnumeratorOf(loop) is not { } moved
            || !copied.Contains(moved.Id)
            || fresh.Mentions.GetValueOrDefault(source.Id) != mentions + 1)
        {
            return;
        }

        var end = cursor + 1;
        while (end < statements.Count && IsEnumeratorClear(statements[end], moved.Id))
        {
            end++;
        }

        var renamed = RewriteExpressions(loop, expression => expression is SemanticExpression.Local local && local.Id == moved.Id ? source : expression);
        statements.RemoveRange(start + 1, end - start - 1);
        statements.Insert(start + 1, renamed);
    }

    private static bool IsEnumeratorClear(StructuredStatement statement, int enumerator) =>
        statement is StructuredStatement.Semantic
        {
            Statement: SemanticStatement.Assign { Target: SemanticExpression.Field cleared, Value: var zero }
        }
        && RootLocalId(cleared) == enumerator
        && (StructuredCompilerCheck.IsNullLike(zero)
            || zero is SemanticExpression.RuntimeIntrinsic { Name: "Default" or "Uninitialized" }
            || SemanticConstants.TryInt64(zero, out var value) && value == 0);

    /// <summary>
    /// 两臂各有一个 foreach 遍历同一个集合，clang 把 GetEnumerator 外提到了分支前面：<c>e = coll.GetEnumerator(); if (c) { while (e.MoveNext()) A } else { while (e.MoveNext()) B }</c>。
    /// e 别处不出现时抄回各臂（条件不碰 e，没有调用）。
    /// </summary>
    private static void SinkEnumeratorIntoArms(List<StructuredStatement> statements, int start, FreshIds fresh)
    {
        if (start + 1 >= statements.Count
            || !TryGetEnumerator(statements[start], out var enumerator, out _)
            || enumerator is null
            || statements[start + 1] is not StructuredStatement.If { Else: { } otherwise } fork
            || fork.Then.Statements is not [StructuredStatement.While first]
            || otherwise.Statements is not [StructuredStatement.While second]
            || EnumeratorOf(first)?.Id != enumerator.Id
            || EnumeratorOf(second)?.Id != enumerator.Id
            || !AsyncConditionIsPure(fork.Condition)
            || SemanticExpressionWalk.All(fork.Condition).Any(node => node is SemanticExpression.Local local && local.Id == enumerator.Id))
        {
            return;
        }

        var acquire = statements[start];
        statements[start + 1] = fork with
        {
            Then = RewriteBlock(StructuredStatementFactory.Block([acquire, first]), fresh),
            Else = RewriteBlock(StructuredStatementFactory.Block([acquire, second]), fresh)
        };
        statements.RemoveAt(start);
    }

    private static bool AsyncConditionIsPure(SemanticExpression condition) =>
        SemanticExpressionWalk.All(condition).All(node => node switch
        {
            SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Constant => true,
            SemanticExpression.Unary unary => unary.Operator is not ("++" or "--" or "post++" or "post--" or "cast" or "unbox"),
            SemanticExpression.Binary binary => binary.Operator is not ("/" or "%"),
            _ => false
        });

    /// <summary>
    /// 只问有没有的 foreach：<c>flag = false; foreach (x in c) if (P(x)) { flag = true; break; }</c>，clang 把旗标和 MoveNext 的结果并成一个，
    /// 成了 <c>do { flag = e.MoveNext(); } while (flag &amp;&amp; !P(e.Current));</c>。写回 while，下面按普通 foreach 收。
    /// </summary>
    private static void ExpandContainsLoop(List<StructuredStatement> statements, int start)
    {
        if (start + 1 >= statements.Count
            || !TryGetEnumerator(statements[start], out _, out _))
        {
            return;
        }

        var at = start + 1;
        SemanticExpression.Local? skippedInitTarget = null;
        if (statements[at] is StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local skippedLocal, Value: SemanticExpression.Constant or SemanticExpression.RuntimeIntrinsic { Name: "Default" or "Uninitialized" } } })
        {
            skippedInitTarget = skippedLocal;
            at++;
        }

        if (at >= statements.Count
            || statements[at] is not StructuredStatement.DoWhile
            {
                Body.Statements: [StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local flag, Value: var moveNext } }],
                Condition: SemanticExpression.Binary { Operator: "&&", Left: SemanticExpression.Local tested, Right: var keepGoing }
            } loop
            || tested.Id != flag.Id
            || !IsAnyMoveNext(moveNext)
            // 不得在 GetEnumerator() 之前把 flag 改写成 false 若 GetEnumerator() 本身会读 flag；
            // 也不得跳过对 flag 自身的初始化（例如 `flag = true`）或改写依赖 `flag` 的 keepGoing。
            || Mentions(statements[start], flag.Id)
            || skippedInitTarget is { Id: var skippedId } && skippedId == flag.Id
            || SemanticExpressionWalk.All(keepGoing).Any(expr => expr is SemanticExpression.Local l && l.Id == flag.Id))
        {
            return;
        }

        var evidence = loop.Evidence;
        SemanticStatement Set(bool value) => new SemanticStatement.Assign(flag, new SemanticExpression.Constant(value, flag.Type, evidence), evidence);
        var found = new StructuredStatement.If(
            StructuredStatementFactory.Negate(keepGoing),
            StructuredStatementFactory.Block([new StructuredStatement.Semantic(Set(true), evidence), new StructuredStatement.Break(evidence)]),
            null,
            evidence);
        statements[at] = new StructuredStatement.While(moveNext, StructuredStatementFactory.Block([found]), evidence);
        // 走完没找到时旗标是假：赋值放在 GetEnumerator 前面，GetEnumerator 和循环还挨着。
        statements.Insert(start, new StructuredStatement.Semantic(Set(false), evidence));
    }

    private static int? RootLocalId(SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.Local local => local.Id,
            SemanticExpression.Field { Receiver: { } receiver } => RootLocalId(receiver),
            SemanticExpression.Call { Receiver: { } receiver } => RootLocalId(receiver),
            SemanticExpression.Unary unary => RootLocalId(unary.Operand),
            _ => null
        };

    /// <summary>
    /// foreach 自己声明循环变量。循环还是 <c>do { x = e.Current; } while (用 x)</c> 时 x 要声明在循环外面，那句 <c>x = Uninitialized()</c> 留到现在
    /// 就是重复声明（CS0136）：只有循环里提到它时删掉。
    /// </summary>
    private static StructuredStatement.Block DropItemDeclarations(StructuredStatement.Block body)
    {
        var total = StructuredExpressionWalk.CountLocals(body);
        var insideLoops = new Dictionary<int, int>();
        void Visit(StructuredStatement.Block block, JumpScope scope)
        {
            foreach (var statement in block.Statements)
            {
                if (statement is StructuredStatement.ForEach { Item: { } item } loop)
                {
                    insideLoops[item.Id] = insideLoops.GetValueOrDefault(item.Id) + StructuredExpressionWalk.CountLocals(loop).GetValueOrDefault(item.Id);
                }

                StructuredRewrite.MapChildren(statement, scope, (child, inner) =>
                {
                    Visit(child, inner);
                    return child;
                });
            }
        }

        Visit(body, JumpScope.Root(null));
        if (insideLoops.Count == 0)
        {
            return body;
        }

        StructuredStatement.Block Rewrite(StructuredStatement.Block block, JumpScope scope) =>
            StructuredStatementFactory.Block(block.Statements
                .Where(statement => statement is not StructuredStatement.Semantic
                    {
                        Statement: SemanticStatement.Assign
                        {
                            Target: SemanticExpression.Local declared,
                            Value: SemanticExpression.RuntimeIntrinsic { Name: "Default" or "Uninitialized" }
                        }
                    }
                    || !insideLoops.TryGetValue(declared.Id, out var inside)
                    || total.GetValueOrDefault(declared.Id) > inside + 1)
                .Select(statement => StructuredRewrite.MapChildren(statement, scope, Rewrite)));
        return Rewrite(body, JumpScope.Root(null));
    }

    /// <summary>foreach 折完之后不再被提到的 `en = Default()` 提升声明删掉。</summary>
    private static StructuredStatement.Block DropUnusedDefaults(StructuredStatement.Block body)
    {
        var counts = CountMentions(body);
        if (StructuredRewrite.MapBlocks(body, inner => DropDefaultsInBlock(inner, counts)) is StructuredStatement.Block rewritten)
        {
            return rewritten;
        }

        return body;
    }

    private static StructuredStatement.Block DropDefaultsInBlock(StructuredStatement.Block block, Dictionary<int, int> counts) =>
        StructuredStatementFactory.Block(block.Statements.Where(statement =>
            statement is not StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local declared,
                    Value: SemanticExpression.RuntimeIntrinsic { Name: "Default" or "Uninitialized" }
                }
            }
            || counts.GetValueOrDefault(declared.Id) > 0));

    private static bool TryFold(
        List<StructuredStatement> statements,
        int start,
        FreshIds fresh,
        out StructuredStatement folded,
        out int consumed)
    {
        folded = statements[start];
        consumed = start;
        // 至少 GetEnumerator + 循环两条：空 Dispose 的 bl 在降层时整条丢掉，循环后面不一定还有语句。
        if (start + 1 >= statements.Count
            || !TryGetEnumerator(statements[start], out var boundEnumerator, out var collection))
        {
            return false;
        }

        // 结构体枚举器经 sret 落进栈槽时调用上没挂结果局部，作用域提升又会把
        // `en = Default()` 放在 GetEnumerator 与 while 之间：跳过那句，枚举器局部从 while 的 MoveNext 接收者认。
        var cursor = start + 1;
        SemanticExpression.Local? hoisted = null;
        if (statements[cursor] is StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local declared,
                    Value: SemanticExpression.RuntimeIntrinsic { Name: "Default" or "Uninitialized" }
                }
            })
        {
            hoisted = declared;
            cursor++;
        }

        // 编译器会把循环不变量（SIMD 常量 `v9 = dup(#inf)`、纯算术）提到 GetEnumerator 与循环之间。
        // 这些语句不依赖枚举器、也没有副作用，挪到 foreach 前面不改变语义。
        var invariants = new List<StructuredStatement>();

        // GetEnumerator 的结果已有局部时，那句提升声明若是别的局部的（内层 foreach 的 `en2 = Default()` 被作用域规整
        // 提到了这里：g2 ABsHandler.ConfigureGAGlobalCustomEventFields），它只是一句没有副作用的声明，同循环不变量一样挪到前面。
        if (hoisted is { } other && boundEnumerator is { } result && other.Id != result.Id)
        {
            invariants.Add(statements[cursor - 1]);
            hoisted = null;
        }

        while (cursor + 1 < statements.Count && IsHoistedInvariant(statements[cursor]))
        {
            invariants.Add(statements[cursor]);
            cursor++;
        }

        if (cursor >= statements.Count)
        {
            return false;
        }

        // 有 finally 时循环包在 try 里；没有可抛调用时 clang 不发落地点，循环直接裸露。
        // 归约失败时循环是 `L: if (MoveNext) { …; goto L } else Dispose`，不是 while。
        // try 已经收成 finally 的，Dispose 在 finally 里，try 之后没有第二份。
        StructuredStatement.Try? guarded = null;
        SemanticExpression.Local enumerator;
        StructuredStatement.Block body;
        EvidenceSet evidence;
        var afterLoop = -1;
        var gotoForm = false;
        StructuredStatement? trailingExit = null;
        if (statements[cursor] is StructuredStatement.Try candidate)
        {
            guarded = candidate;
            StructuredStatement.While? only = null;
            if (candidate.Body.Statements is [StructuredStatement.While single])
            {
                only = single;
            }
            else if (candidate.IsFinally
                && candidate.Body.Statements is
                    [StructuredStatement.While first, StructuredStatement.Semantic { Statement: SemanticStatement.Return returning } exit]
                && returning.Value is null or SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Constant)
            {
                // try 体是循环加一句 return（循环头出口的收尾被抄进了 try：VoodooSauceCore.InstantiateChildClass 的 `return t;`）。
                // 值是局部 / 形参 / 常量，finally 只碰枚举器：挪到 foreach 之后一样（C# 的 return 先求值、再跑 finally）。
                only = first;
                trailingExit = exit;
            }

            if (only is not null
                && EnumeratorOf(only) is { } fromWhile
                && TryLoopShape(only, fromWhile.Id, out body))
            {
                enumerator = fromWhile;
                evidence = only.Evidence;
            }
            else if (TryGotoLoopShape(
                candidate.Body.Statements,
                0,
                fresh,
                requireSiblingDispose: false,
                out enumerator,
                out body,
                out _,
                out evidence))
            {
                gotoForm = true;
            }
            else
            {
                return false;
            }
        }
        else if (statements[cursor] is StructuredStatement.While loop
                 && EnumeratorOf(loop) is { } fromBare
                 && TryLoopShape(loop, fromBare.Id, out body))
        {
            enumerator = fromBare;
            evidence = loop.Evidence;
        }
        else if (TryGotoLoopShape(
            statements,
            cursor,
            fresh,
            requireSiblingDispose: true,
            out enumerator,
            out body,
            out afterLoop,
            out evidence))
        {
            gotoForm = true;
        }
        else
        {
            return false;
        }

        var finallyShape = guarded is { IsFinally: true };
        // 裸 while 之后没有 Dispose 调用：结构体枚举器的 Dispose 若被证明是空方法（入口第一条指令就是 ret），
        // 它的 bl 在降层时已经整条丢掉，foreach 隐含的 finally 没有留下任何痕迹——这不是源码里没写 Dispose。
        // il2cpp 有时仍留着 finally 的异常路骨架（存异常、重抛，见 IsRethrowOnly）：那也是空 finally。
        var disposeLength = DisposeLength(statements, cursor + 1, enumerator.Id, fresh);
        var disposeElided = !gotoForm
            && disposeLength == 0
            && (guarded is null || guarded is { IsFinally: false } && IsRethrowOnly(guarded))
            && DisposeIsEmpty(fresh, enumerator);
        if (afterLoop < 0)
        {
            afterLoop = finallyShape || disposeElided ? cursor + 1 : cursor + 1 + disposeLength;
        }

        var trace = Environment.GetEnvironmentVariable("IL2CPP_TRACE_FOREACH") == "1";
        bool No(string why)
        {
            if (trace)
            {
                Console.Error.WriteLine($"[foreach] 枚举器 {enumerator.Id} {enumerator.PreferredName} 放弃：{why}（guarded={guarded is not null} finally={finallyShape} goto={gotoForm} dispose={disposeLength} elided={disposeElided}）");
            }

            return false;
        }


        var collectionLocals = SemanticExpressionWalk.All(collection)
            .OfType<SemanticExpression.Local>()
            .Select(local => local.Id)
            .ToHashSet();
        var getEnumeratorStatement = statements[start];
        if (boundEnumerator is { } bound && bound.Id != enumerator.Id
            || hoisted is { } hoistedLocal && hoistedLocal.Id != enumerator.Id
            || invariants.Any(statement =>
                Mentions(statement, enumerator.Id)
                || collectionLocals.Any(id => StructuredLocalWrites.Writes(statement, id))
                || StructuredExpressionWalk.All(statement).OfType<SemanticExpression.Local>()
                    .Any(local => StructuredLocalWrites.Writes(getEnumeratorStatement, local.Id)))
            || finallyShape && (!guarded!.Catches.IsDefaultOrEmpty
                || !IsDisposeOnly(guarded.EffectiveFinally ?? guarded.Handler, enumerator.Id, fresh))
            || !finallyShape
                && !disposeElided
                && (guarded is not null || !gotoForm)
                && disposeLength == 0)
        {
            return No("枚举器对不上或 Dispose 不成形");
        }

        if (!TryBindCurrent(fresh, enumerator, ref body, out var item, out var converted))
        {
            return No("无法证明 Current 的求值次数、顺序或存储语义");
        }

        // 体里不能再碰枚举器；处理器只能经 Dispose / personality / 续流副本碰它。挪出来的 return 也不能读枚举器与循环变量。
        if (trailingExit is not null && (Mentions(trailingExit, enumerator.Id) || item is { } exitItem && Mentions(trailingExit, exitItem.Id)))
        {
            return No("续流读枚举器");
        }

        if (Mentions(body, enumerator.Id)
            || guarded is not null
                && !finallyShape
                && !disposeElided
                && !HandlerIsFinallyCleanup(guarded.Handler, enumerator.Id, statements.Skip(afterLoop)))
        {
            return No("体里还碰枚举器或处理器不是 finally");
        }

        // try 之后（Dispose 之后）不能再读枚举器——直到它被下一个 GetEnumerator 重新装进去（两个连续的
        // foreach 常共用同一个栈槽）；循环变量在循环之后、被重新赋值之前还被读到的，源码就不是 foreach。
        if (ReadBeforeRewrite(statements.Skip(afterLoop), enumerator.Id))
        {
            return No("循环后还读枚举器");
        }

        // 循环之后还要读取到的那个元素（`current = e.Current; if (p) break; …; use(current)`），
        // 或循环体里按 ref/out 传参（如 Unsafe.As<T, long>(ref item)）或被直接改写的元素（ECMA-334 §13.9.5 禁止对 foreach 变量取 ref/赋值，CS1656/CS1657）：
        // 在循环体开头抄给可写局部。
        if (item is { } escaping
            && (ReadBeforeRewrite(statements.Skip(afterLoop), escaping.Id) || UsedAsWritableOrByRef(body, escaping.Id)))
        {
            if (fresh.Take(escaping.Id) is not { } id)
            {
                return No("循环变量改名失败");
            }

            var own = new SemanticExpression.Local(id, escaping.PreferredName, escaping.Type, escaping.Evidence);
            body = StructuredStatementFactory.Block(
            [
                new StructuredStatement.Semantic(new SemanticStatement.Assign(escaping, own, evidence), evidence),
                .. body.Statements
            ]);
            item = own;
        }
        // 循环变量在循环外另有出现（两个 foreach 共用一个槽、或作用域提升的 `item = Default()`）时，
        // foreach 自己的声明会和外面的撞车：体内改用一个新局部。
        else if (item is { } shared
            && statements.Where((_, index) => index < start || index >= afterLoop).Any(statement => Mentions(statement, shared.Id)))
        {
            if (fresh.Take(shared.Id) is not { } id)
            {
                return No("循环变量改名失败");
            }

            var renamed = new SemanticExpression.Local(id, shared.PreferredName, shared.Type, shared.Evidence);
            body = RewriteExpressions(body, expression =>
                expression is SemanticExpression.Local local && local.Id == shared.Id ? renamed : expression);
            item = renamed;
        }

        folded = new StructuredStatement.ForEach(
            item,
            collection,
            body,
            evidence,
            item is { } typed && (IsUntypedEnumerator(enumerator) || converted) && IsSpecificItemType(typed.Type));
        if (invariants.Count > 0)
        {
            folded = StructuredStatementFactory.Block([.. invariants, folded]);
        }

        if (trailingExit is not null)
        {
            folded = StructuredStatementFactory.Block([folded, trailingExit]);
        }

        consumed = afterLoop - 1;
        return true;
    }

    /// <summary>
    /// 循环体里是否直接改写 <paramref name="localId"/>、或其本身作为 ref/out 实参传入（如 <c>Unsafe.As&lt;T, long&gt;(ref item)</c>）：
    /// ECMA-334 §13.9.5 规定 foreach 迭代变量为只读变量，不允许赋值或按 ref/out 传递（CS1656 / CS1657）。
    /// </summary>
    private static bool UsedAsWritableOrByRef(StructuredStatement.Block body, int localId)
    {
        foreach (var statement in Semantics(body))
        {
            if (statement is SemanticStatement.Assign { Target: var target }
                && (target is SemanticExpression.Local assigned && assigned.Id == localId
                    || target is SemanticExpression.Field { IsStatic: false, Receiver: { Type: TypeConstraint.ManagedValue } }
                        && RootLocalId(target) == localId))
            {
                return true;
            }

            foreach (var expr in SemanticExpressionWalk.All(statement))
            {
                switch (expr)
                {
                    case SemanticExpression.Unary { Operator: "&" or "ref" or "out", Operand: SemanticExpression.Local loc }
                        when loc.Id == localId:
                        return true;
                    case SemanticExpression.Call { Arguments: var args, ParameterTypes: var ptypes }
                        when !ptypes.IsDefault:
                        for (var i = 0; i < args.Length && i < ptypes.Length; i++)
                        {
                            if (ptypes[i] is TypeConstraint.ManagedByRef { Direction: not ByRefDirection.In }
                                && args[i] is SemanticExpression.Local argLocal
                                && argLocal.Id == localId)
                            {
                                return true;
                            }
                        }

                        break;
                    case SemanticExpression.NewObject { Arguments: var args, ParameterTypes: var ptypes }
                        when !ptypes.IsDefault:
                        for (var i = 0; i < args.Length && i < ptypes.Length; i++)
                        {
                            if (ptypes[i] is TypeConstraint.ManagedByRef { Direction: not ByRefDirection.In }
                                && args[i] is SemanticExpression.Local argLocal
                                && argLocal.Id == localId)
                            {
                                return true;
                            }
                        }

                        break;
                }
            }
        }

        return false;
    }

    /// <summary>
    /// 非泛型的 <c>System.Collections.IEnumerator</c>，或 Hashtable / SortedList 交回的 <c>IDictionaryEnumerator</c>：Current 声明成 object
    /// （iTween.CleanArgs 的 <c>foreach (DictionaryEntry item in args)</c> 写成 var 就成了 object，`item.Key` 编不过）。
    /// </summary>
    private static bool IsUntypedEnumerator(SemanticExpression.Local enumerator) =>
        enumerator.Type is TypeConstraint.ManagedReference { Type: { Namespace: "System.Collections", Name: "IEnumerator" or "IDictionaryEnumerator" } };

    /// <summary>循环变量有比 object 更具体的类型：那是 castclass / unbox.any 的目标。</summary>
    private static bool IsSpecificItemType(TypeConstraint type) =>
        type switch
        {
            TypeConstraint.ManagedReference { Type: { Namespace: "System", Name: "Object" } } => false,
            TypeConstraint.ManagedReference or TypeConstraint.ManagedValue or TypeConstraint.Enum => true,
            _ => false
        };

    /// <summary>
    /// 空 finally 的异常路：il2cpp 把捕获的异常存进一个槽（2021.2 起是 <c>FinallyHelper::StoreException</c>，m_Exception 在偏移 0；
    /// 更早是 <c>__last_unhandled_exception</c>），跑 finally 体，再把它重抛。finally 体为空时处理器里只剩 personality、
    /// 把 <c>e</c> 存进槽的写和 <c>throw e</c>——没有任何源码层面的动作。存的槽在哪不看：重抛之后这个帧就没了。
    /// clang 给生命期不相交的栈槽染色复用，异常槽常与 try 之后已死的结构体枚举器共用一格，帧变量恢复后那次存成了
    /// <c>enumerator._list = e</c>（trench TrenchEnemy.Attack、SoundManager 共 9 处）：写进值类型局部（及其值类型字段链）
    /// 的同样是本帧的存储。写进引用（堆上对象）的不算——重抛之后还看得见。
    /// </summary>
    private static bool IsRethrowOnly(StructuredStatement.Try guarded)
    {
        var visible = guarded.Handler.Statements.Where(statement => !StructuredContinuation.IsInvisible(statement)).ToList();
        if (visible.Count == 0
            || visible[^1] is not StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Throw { Value: SemanticExpression.Local thrown }
            }
            || guarded.Exception is { } caught && caught.Id != thrown.Id)
        {
            return false;
        }

        return visible.Take(visible.Count - 1).All(statement => statement switch
        {
            StructuredStatement.Semantic
            {
                Statement: SemanticStatement.StoreIntrinsic { Arguments: [SemanticExpression.Local stored, ..] }
            } => stored.Id == thrown.Id,
            StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Assign { Target: SemanticExpression.Local, Value: var assigned }
            } => IsPersonality(assigned),
            StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Assign { Target: SemanticExpression.Field slot, Value: var spilled }
            } => IsFrameStorage(slot) && Unconverted(spilled) is SemanticExpression.Local { Id: var id } && id == thrown.Id,
            StructuredStatement.Semantic { Statement: SemanticStatement.Expression { Value: var value } } => IsPersonality(value),
            _ => false
        });

        static bool IsPersonality(SemanticExpression value) =>
            StructuredCxxPersonality.IsBeginCatch(value) || StructuredCxxPersonality.IsPersonalityValue(value);

        static bool IsFrameStorage(SemanticExpression target) =>
            target is SemanticExpression.Field { IsStatic: false, Receiver: { Type: TypeConstraint.ManagedValue } receiver }
            && (receiver is SemanticExpression.Local || IsFrameStorage(receiver));

        static SemanticExpression Unconverted(SemanticExpression value) =>
            value is SemanticExpression.Unary { Operator: "cast" } cast ? Unconverted(cast.Operand) : value;
    }

    private static bool DisposeIsEmpty(FreshIds fresh, SemanticExpression.Local enumerator) =>
        fresh.EmptyMethods is { } lookup
        && enumerator.Type is TypeConstraint.ManagedValue { Type: { } type }
        && lookup.IsEmptyInstanceMethod(type, "Dispose");

    /// <summary>finally 里只有一份 Dispose（<see cref="DisposeLength"/> 认的那几种，外加不可见句）。</summary>
    private static bool IsDisposeOnly(StructuredStatement.Block handler, int enumeratorId, FreshIds fresh)
    {
        var visible = handler.Statements.Where(statement => !StructuredContinuation.IsInvisible(statement)).ToList();
        return visible.Count > 0 && DisposeLength(visible, 0, enumeratorId, fresh) == visible.Count;
    }

    /// <summary>
    /// 从 <paramref name="index"/> 起的 finally 副本（try 之后正常路上那份、finally 体、goto 形的出口臂）占几句，不是就返回 0。
    /// C# 规范的 foreach 展开里 finally 只有这几种：枚举器类型实现 IDisposable 时是 <c>en.Dispose()</c>
    /// （引用类型带 <c>if (en != null)</c>）；不 sealed、又不实现 IDisposable 的（非泛型 <c>IEnumerator</c>）是
    /// <c>IDisposable d = en as IDisposable; if (d != null) d.Dispose();</c>——两句，d 是编译器的临时量，别处不出现；
    /// sealed 且不实现的根本没有 finally（不归这里）。
    /// </summary>
    private static int DisposeLength(
        IReadOnlyList<StructuredStatement> statements,
        int index,
        int enumeratorId,
        FreshIds fresh)
    {
        if (index >= statements.Count)
        {
            return 0;
        }

        if (IsDispose(statements[index], enumeratorId))
        {
            return 1;
        }

        if (index + 1 >= statements.Count
            || statements[index] is not StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local alias,
                    Value: SemanticExpression.Unary { Operator: "as", Operand: var operand }
                }
            }
            || !IsEnumerator(operand, enumeratorId)
            || statements[index + 1] is not StructuredStatement.If guard
            || !IsDispose(guard, alias.Id))
        {
            return 0;
        }

        var local = statements.Skip(index).Take(2)
            .SelectMany(Semantics)
            .SelectMany(SemanticExpressionWalk.All)
            .OfType<SemanticExpression.Local>()
            .Count(item => item.Id == alias.Id);
        return fresh.Mentions.GetValueOrDefault(alias.Id) == local ? 2 : 0;
    }

    /// <summary>
    /// 提到循环前面的不变量：给局部赋一个没有调用、没有内存读的纯表达式（常量、寄存器算术、
    /// <c>arm64.dup</c> 这类 lane 常量、栈上值类型的字段：<c>float y = desiredPos.y</c>），
    /// 或作用域提升放在这里的声明（<c>v = Default()</c>，几个局部各一句：sa RagdollBuilder.BuildCapsules）。
    /// GetEnumerator 改不到这些值，挪到它前面不改变语义。
    /// </summary>
    private static bool IsHoistedInvariant(StructuredStatement statement)
    {
        if (statement is not StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Assign { Target: SemanticExpression.Local, Value: var value }
            })
        {
            return false;
        }

        foreach (var expression in SemanticExpressionWalk.All(value))
        {
            switch (expression)
            {
                case SemanticExpression.Constant:
                case SemanticExpression.Local:
                case SemanticExpression.Parameter:
                case SemanticExpression.Binary binary
                    when binary.Operator is not ("/" or "%" or "/u" or "%u" or "sdiv" or "udiv" or "srem" or "urem" or "div.un" or "rem.un"):
                case SemanticExpression.Unary unary
                    when unary.Operator is not ("++" or "--" or "post++" or "post--" or "cast" or "unbox" or "unbox_any" or "checked_cast" or "*" or "deref" or "&" or "addressof" or "ref" or "box"):
                case SemanticExpression.RuntimeIntrinsic { Name: "Default" or "Uninitialized" }:
                    continue;
                // 仅允许外提严格无外部副作用的纯空/容量缓冲区构造（如 StringBuilder / List<T> / Dictionary<K,V> / HashSet<T>），
                // 绝不外提任意 `new System.*(...)`（如 FileStream / Mutex / HttpClient / List<T>(collection)）。
                case SemanticExpression.NewObject created when IsPureEmptyContainerCtor(created):
                    continue;
                case SemanticExpression.Field field
                    when StructuredLocalWrites.AnyLocalRoot(field) is not null
                        || StructuredLocalWrites.StackRoot(field) is not null:
                    continue;
                case SemanticExpression.RuntimeIntrinsic { Name: var name }
                    when name.StartsWith("arm64.", StringComparison.Ordinal) && !name.Contains("ld", StringComparison.Ordinal):
                    continue;
                default:
                    return false;
            }
        }

        return true;
    }

    private static bool IsPureEmptyContainerCtor(SemanticExpression.NewObject created)
    {
        var okType = (created.ObjectType.Namespace, created.ObjectType.Name) switch
        {
            ("System.Text", "StringBuilder") => true,
            ("System.Collections.Generic", "List`1" or "Dictionary`2" or "HashSet`1" or "Queue`1" or "Stack`1") => true,
            _ => false
        };
        if (!okType)
        {
            return false;
        }

        // 只认无参构造，或单整数容量构造（且不含负常数）。传入另一个集合的构造会读取该集合，不安全。
        return created.Arguments.IsDefaultOrEmpty
            || (created.Arguments.Length == 1
                && created.Arguments[0].Type is TypeConstraint.Integer
                && !(SemanticConstants.TryInt64(created.Arguments[0], out var cap) && cap < 0));
    }

    /// <summary>while 条件（或 `x = en.MoveNext()` 首句）里 MoveNext 的接收者。</summary>
    private static SemanticExpression.Local? EnumeratorOf(StructuredStatement.While loop)
    {
        var moveNext = loop.Condition;
        if (!IsAnyMoveNext(moveNext)
            && loop.Body.Statements is [StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Value: var first } }, ..])
        {
            moveNext = first;
        }

        var current = moveNext;
        for (var depth = 0; depth < 3 && current is SemanticExpression.Unary { Operator: not "!" } unary; depth++)
        {
            current = unary.Operand;
        }

        if (current is not SemanticExpression.Call { Receiver: { } receiver } call || MethodName(call) != "MoveNext")
        {
            return null;
        }

        var target = receiver;
        for (var depth = 0; depth < 3 && target is SemanticExpression.Unary unary; depth++)
        {
            target = unary.Operand;
        }

        return target as SemanticExpression.Local;
    }

    internal static bool IsAnyMoveNext(SemanticExpression expression)
    {
        var current = expression;
        for (var depth = 0; depth < 3 && current is SemanticExpression.Unary { Operator: not "!" } unary; depth++)
        {
            current = unary.Operand;
        }

        return current is SemanticExpression.Call call && MethodName(call) == "MoveNext";
    }

    /// <summary>
    /// <c>en = coll.GetEnumerator()</c>，或结构体枚举器经 sret 写进局部的 <c>coll.GetEnumerator()</c>
    /// （调用的 <see cref="SemanticExpression.Call.StructureReturn"/> 是那个局部）。
    /// </summary>
    private static bool TryGetEnumerator(
        StructuredStatement statement,
        out SemanticExpression.Local? enumerator,
        out SemanticExpression collection)
    {
        enumerator = null;
        collection = null!;
        switch (statement)
        {
            case StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Assign { Target: SemanticExpression.Local assigned, Value: var value }
            } when CollectionOf(value) is { } source:
                enumerator = assigned;
                collection = source;
                return true;
            case StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Expression { Value: SemanticExpression.Call call }
            } when CollectionOf(call) is { } source:
                // sret 写进栈槽的结构体枚举器：调用上可能挂着结果局部，也可能没有。
                enumerator = call.StructureReturn as SemanticExpression.Local;
                collection = source;
                return true;
            default:
                return false;
        }
    }

    /// <summary><c>coll.GetEnumerator()</c>（可带一层转换）→ coll。</summary>
    private static SemanticExpression? CollectionOf(SemanticExpression value)
    {
        var current = value;
        for (var depth = 0; depth < 3 && current is SemanticExpression.Unary unary; depth++)
        {
            current = unary.Operand;
        }

        return current is SemanticExpression.Call
        {
            Receiver: { } receiver,
            Arguments.Length: 0
        } call
            && MethodName(call) == "GetEnumerator"
            ? receiver
            : null;
    }

    private static string MethodName(SemanticExpression.Call call)
    {
        var name = call.Method?.Name ?? call.DisplayName;
        var dot = name.LastIndexOf('.');
        return dot >= 0 ? name[(dot + 1)..] : name;
    }

    /// <summary>
    /// <c>en.Dispose()</c>，或引用类型枚举器的 <c>if (en != null) en.Dispose();</c>——C# 编译器给 foreach 生成的 finally
    /// 本来就是后者（落地点那份里 en 已证非空，clang 删了判空；正常路上的副本还带着）。
    /// </summary>
    private static bool IsDispose(StructuredStatement statement, int enumeratorId) =>
        statement is StructuredStatement.Semantic
        {
            Statement: SemanticStatement.Expression { Value: SemanticExpression.Call call }
        }
        && MethodName(call) == "Dispose"
        && call.Arguments.Length == 0
        && IsEnumerator(call.Receiver, enumeratorId)
        || statement is StructuredStatement.If { Else: null } guard
        && guard.Then.Statements.Where(item => !StructuredContinuation.IsInvisible(item)).ToArray() is [var only]
        && IsDispose(only, enumeratorId)
        && guard.Condition is SemanticExpression.Binary { Operator: "!=" } test
        && (IsEnumerator(test.Left, enumeratorId) && StructuredCompilerCheck.IsNullLike(test.Right)
            || IsEnumerator(test.Right, enumeratorId) && StructuredCompilerCheck.IsNullLike(test.Left));

    private static bool IsEnumerator(SemanticExpression? expression, int enumeratorId)
    {
        var current = expression;
        for (var depth = 0; depth < 3 && current is SemanticExpression.Unary unary; depth++)
        {
            current = unary.Operand;
        }

        return current is SemanticExpression.Local local && local.Id == enumeratorId;
    }

    /// <summary>
    /// <c>while (en.MoveNext()) { cur = en.Current; … }</c>，或 <c>while (true) { x = en.MoveNext(); if (!x) break; … }</c>。
    /// </summary>
    private static bool TryLoopShape(
        StructuredStatement.While loop,
        int enumeratorId,
        out StructuredStatement.Block body)
    {
        body = loop.Body;
        var statements = loop.Body.Statements;
        if (!IsMoveNext(loop.Condition, enumeratorId))
        {
            if (!SemanticConstants.TryInt64(loop.Condition, out var always) || always == 0 || statements.Length < 2)
            {
                return false;
            }

            // x = en.MoveNext(); if (!x) break;
            if (statements[0] is not StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign { Target: SemanticExpression.Local flag, Value: var moveNext }
                }
                || !IsMoveNext(moveNext, enumeratorId)
                || statements[1] is not StructuredStatement.If
                {
                    Condition: var exit,
                    Then: { Statements: [StructuredStatement.Break] },
                    Else: null
                }
                || !IsNegationOf(exit, flag.Id))
            {
                return false;
            }

            body = StructuredStatementFactory.Block(statements.Skip(2));
        }

        return true;
    }

    /// <summary>
    /// 归约失败时的 foreach：<c>L: if (en.MoveNext()) { cur = en.Current; …; goto L } else Dispose</c>，
    /// 或 <c>L: if (!en.MoveNext()) Dispose; else { …; goto L }</c>。
    /// 2020–6000 的 C# 编译器都是这一套 MoveNext/Current/Dispose，和 Unity 版本无关。
    /// </summary>
    private static bool TryGotoLoopShape(
        IReadOnlyList<StructuredStatement> statements,
        int start,
        FreshIds fresh,
        bool requireSiblingDispose,
        out SemanticExpression.Local enumerator,
        out StructuredStatement.Block body,
        out int afterLoop,
        out EvidenceSet evidence)
    {
        enumerator = null!;
        body = StructuredStatementFactory.Block([]);
        afterLoop = start;
        evidence = EvidenceSet.Empty;

        var cursor = start;
        string? label = null;
        if (cursor < statements.Count && statements[cursor] is StructuredStatement.Label named)
        {
            label = named.Name;
            cursor++;
        }

        if (cursor >= statements.Count || statements[cursor] is not StructuredStatement.If conditional)
        {
            return false;
        }

        if (!TryMoveNextCondition(conditional.Condition, out enumerator, out var negated))
        {
            return false;
        }

        var looping = negated ? conditional.Else : conditional.Then;
        var exiting = negated ? conditional.Then : conditional.Else;
        if (looping is null || label is null || !EndsWithGoto(looping, label, out var loopBody))
        {
            return false;
        }

        body = loopBody;
        evidence = conditional.Evidence;

        if (exiting is not null && IsDisposeOnly(exiting, enumerator.Id, fresh))
        {
            afterLoop = cursor + 1;
            return true;
        }

        if (exiting is null
            && requireSiblingDispose
            && DisposeLength(statements, cursor + 1, enumerator.Id, fresh) is > 0 and var length)
        {
            afterLoop = cursor + 1 + length;
            return true;
        }

        if (exiting is null && !requireSiblingDispose)
        {
            afterLoop = cursor + 1;
            return true;
        }

        return false;
    }

    internal static bool TryMoveNextCondition(
        SemanticExpression condition,
        out SemanticExpression.Local enumerator,
        out bool negated)
    {
        enumerator = null!;
        negated = false;
        var current = condition;
        if (current is SemanticExpression.Unary { Operator: "!" } unary)
        {
            negated = true;
            current = unary.Operand;
        }

        if (!IsAnyMoveNext(current))
        {
            return false;
        }

        var peeled = current;
        for (var depth = 0; depth < 3 && peeled is SemanticExpression.Unary { Operator: not "!" } wrap; depth++)
        {
            peeled = wrap.Operand;
        }

        if (peeled is not SemanticExpression.Call { Receiver: { } receiver } call || MethodName(call) != "MoveNext")
        {
            return false;
        }

        var target = receiver;
        for (var depth = 0; depth < 3 && target is SemanticExpression.Unary peel; depth++)
        {
            target = peel.Operand;
        }

        if (target is not SemanticExpression.Local local)
        {
            return false;
        }

        enumerator = local;
        return true;
    }

    private static bool EndsWithGoto(
        StructuredStatement.Block block,
        string label,
        out StructuredStatement.Block body)
    {
        var statements = block.Statements.ToList();
        while (statements.Count > 0 && StructuredContinuation.IsInvisible(statements[^1]))
        {
            statements.RemoveAt(statements.Count - 1);
        }

        if (statements.Count == 0
            || statements[^1] is not StructuredStatement.Goto jump
            || jump.TargetLabel != label)
        {
            body = block;
            return false;
        }

        statements.RemoveAt(statements.Count - 1);
        body = StructuredStatementFactory.Block(statements);
        return true;
    }

    private static bool IsMoveNext(SemanticExpression expression, int enumeratorId)
    {
        var current = expression;
        for (var depth = 0; depth < 3 && current is SemanticExpression.Unary { Operator: not "!" } unary; depth++)
        {
            current = unary.Operand;
        }

        return current is SemanticExpression.Call { Arguments.Length: 0 } call
            && MethodName(call) == "MoveNext"
            && IsEnumerator(call.Receiver, enumeratorId);
    }


    /// <summary>后续语句里枚举器在被重新赋值（GetEnumerator 的 sret / 直接赋值）之前有没有被读到。</summary>
    private static bool ReadBeforeRewrite(IEnumerable<StructuredStatement> following, int enumeratorId) =>
        FirstAccess(following, enumeratorId) == Access.Read;

    private enum Access
    {
        None,
        Read,
        Rewritten
    }

    /// <summary>
    /// 沿语句顺序第一次碰到它是读还是整颗重写。分支里的赋值只管那条分支：两条路都重写才算重写（<c>if (!found) item = -1; use(item);</c> 读到的还是循环留下的值）；
    /// 循环可能一次都不走、try / switch 说不清走了哪条，里面的赋值都不算；读就是读。
    /// </summary>
    private static Access FirstAccess(IEnumerable<StructuredStatement> statements, int id)
    {
        foreach (var statement in statements)
        {
            switch (statement)
            {
                case StructuredStatement.Semantic { Statement: var semantic }:
                    if (semantic is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value }
                        && target.Id == id
                        && !SemanticExpressionWalk.All(value).OfType<SemanticExpression.Local>().Any(local => local.Id == id))
                    {
                        return Access.Rewritten;
                    }

                    if (semantic is SemanticStatement.Expression { Value: SemanticExpression.Call { StructureReturn: SemanticExpression.Local buffer } }
                        && buffer.Id == id)
                    {
                        return Access.Rewritten;
                    }

                    if (SemanticExpressionWalk.All(semantic).OfType<SemanticExpression.Local>().Any(local => local.Id == id))
                    {
                        return Access.Read;
                    }

                    break;
                case StructuredStatement.If conditional:
                {
                    if (SemanticExpressionWalk.All(conditional.Condition).OfType<SemanticExpression.Local>().Any(local => local.Id == id))
                    {
                        return Access.Read;
                    }

                    var first = FirstAccess(conditional.Then.Statements, id);
                    var second = conditional.Else is { } otherwise ? FirstAccess(otherwise.Statements, id) : Access.None;
                    if (first == Access.Read || second == Access.Read)
                    {
                        return Access.Read;
                    }

                    if (first == Access.Rewritten && second == Access.Rewritten)
                    {
                        return Access.Rewritten;
                    }

                    break;
                }

                case StructuredStatement.Block block:
                {
                    var inner = FirstAccess(block.Statements, id);
                    if (inner != Access.None)
                    {
                        return inner;
                    }

                    break;
                }

                default:
                {
                    // 循环、try、switch：里面第一次碰到是读就是读；是重写也可能没走到，接着往下看。
                    if (Children(statement).Any(child => FirstAccess(child, id) == Access.Read)
                        || Header(statement).SelectMany(SemanticExpressionWalk.All).OfType<SemanticExpression.Local>().Any(local => local.Id == id))
                    {
                        return Access.Read;
                    }

                    break;
                }
            }
        }

        return Access.None;
    }

    private static IEnumerable<IEnumerable<StructuredStatement>> Children(StructuredStatement statement) =>
        StructuredBlocks.Children(statement).Select(block => (IEnumerable<StructuredStatement>)block.Statements);

    private static IEnumerable<SemanticExpression> Header(StructuredStatement statement) =>
        statement switch
        {
            StructuredStatement.If conditional => [conditional.Condition],
            StructuredStatement.While loop => [loop.Condition],
            StructuredStatement.DoWhile loop => [loop.Condition],
            StructuredStatement.For loop =>
            [
                loop.Initializer.Value,
                .. (loop.ExtraInitializers.IsDefaultOrEmpty ? [] : loop.ExtraInitializers.SelectMany(SemanticExpressionWalk.All)),
                loop.Condition,
                loop.Iterator.Value,
                .. (loop.ExtraIterators.IsDefaultOrEmpty ? [] : loop.ExtraIterators.SelectMany(SemanticExpressionWalk.All))
            ],
            StructuredStatement.ForEach loop => loop.Item is { } item ? [item, loop.Collection] : [loop.Collection],
            StructuredStatement.Using scope => scope.Resource is not null ? [scope.Resource, scope.Initializer] : [scope.Initializer],
            StructuredStatement.Switch selection =>
            [
                selection.Selector,
                .. (selection.Cases.IsDefaultOrEmpty ? [] : selection.Cases.SelectMany(item => item.Matches.IsDefaultOrEmpty ? [] : item.Matches))
            ],
            StructuredStatement.Try guarded =>
            [
                .. guarded.Exception is not null ? [guarded.Exception] : Array.Empty<SemanticExpression>(),
                .. guarded.AllCatches().Where(clause => clause.Filter is not null).Select(clause => clause.Filter!),
                .. guarded.AllCatches().Where(clause => clause.Exception is not null).Select(clause => clause.Exception!)
            ],
            StructuredStatement.GotoCase jumped when jumped.CaseValue is not null => [jumped.CaseValue],
            _ => []
        };

    private static StructuredStatement.Block ReplaceCurrentReads(
        StructuredStatement.Block body,
        int enumeratorId,
        SemanticExpression.Local item)
    {
        SemanticExpression Substitute(SemanticExpression expression) =>
            IsCurrentRead(expression, enumeratorId) ? item : expression;

        return RewriteExpressions(body, Substitute);
    }

    private static StructuredStatement.Block RewriteExpressions(
        StructuredStatement.Block block,
        Func<SemanticExpression, SemanticExpression> rewrite) =>
        StructuredStatementFactory.Block(block.Statements.Select(statement => RewriteExpressions(statement, rewrite)));

    private static StructuredStatement RewriteExpressions(
        StructuredStatement statement,
        Func<SemanticExpression, SemanticExpression> rewrite) =>
        statement switch
        {
            StructuredStatement.Semantic semantic => semantic with
            {
                Statement = SemanticExpressionRewrite.Statement(semantic.Statement, rewrite)
            },
            StructuredStatement.Block nested => RewriteExpressions(nested, rewrite),
            StructuredStatement.If conditional => new StructuredStatement.If(
                SemanticExpressionRewrite.Expression(conditional.Condition, rewrite),
                RewriteExpressions(conditional.Then, rewrite),
                conditional.Else is { } otherwise ? RewriteExpressions(otherwise, rewrite) : null,
                conditional.Evidence),
            StructuredStatement.While loop => loop with
            {
                Condition = SemanticExpressionRewrite.Expression(loop.Condition, rewrite),
                Body = RewriteExpressions(loop.Body, rewrite)
            },
            StructuredStatement.DoWhile loop => loop with
            {
                Condition = SemanticExpressionRewrite.Expression(loop.Condition, rewrite),
                Body = RewriteExpressions(loop.Body, rewrite)
            },
            StructuredStatement.For loop => loop with
            {
                Initializer = (SemanticStatement.Assign)SemanticExpressionRewrite.Statement(loop.Initializer, rewrite),
                ExtraInitializers = loop.ExtraInitializers.IsDefaultOrEmpty
                    ? loop.ExtraInitializers
                    : [.. loop.ExtraInitializers.Select(e => (SemanticStatement.Assign)SemanticExpressionRewrite.Statement(e, rewrite))],
                Condition = SemanticExpressionRewrite.Expression(loop.Condition, rewrite),
                Iterator = (SemanticStatement.Assign)SemanticExpressionRewrite.Statement(loop.Iterator, rewrite),
                ExtraIterators = loop.ExtraIterators.IsDefaultOrEmpty
                    ? loop.ExtraIterators
                    : [.. loop.ExtraIterators.Select(e => (SemanticStatement.Assign)SemanticExpressionRewrite.Statement(e, rewrite))],
                Body = RewriteExpressions(loop.Body, rewrite)
            },
            StructuredStatement.ForEach loop => loop with
            {
                Collection = SemanticExpressionRewrite.Expression(loop.Collection, rewrite),
                Body = RewriteExpressions(loop.Body, rewrite)
            },
            StructuredStatement.Using scoped => scoped with
            {
                Initializer = SemanticExpressionRewrite.Expression(scoped.Initializer, rewrite),
                Body = RewriteExpressions(scoped.Body, rewrite)
            },
            StructuredStatement.GotoCase gotoCase => gotoCase.CaseValue is { } label
                ? gotoCase with { CaseValue = SemanticExpressionRewrite.Expression(label, rewrite) }
                : gotoCase,
            StructuredStatement.Switch selection => selection with
            {
                Selector = SemanticExpressionRewrite.Expression(selection.Selector, rewrite),
                Cases = selection.Cases.IsDefaultOrEmpty
                    ? selection.Cases
                    : selection.Cases
                        .Select(item => item with
                        {
                            Matches = item.Matches.IsDefaultOrEmpty
                                ? item.Matches
                                : [.. item.Matches.Select(match => SemanticExpressionRewrite.Expression(match, rewrite))],
                            Body = RewriteExpressions(item.Body, rewrite)
                        })
                        .ToImmutableArray(),
                Default = RewriteExpressions(selection.Default, rewrite)
            },
            StructuredStatement.Try guarded => guarded with
            {
                Body = RewriteExpressions(guarded.Body, rewrite),
                Handler = RewriteExpressions(guarded.Handler, rewrite),
                Catches = guarded.Catches.IsDefaultOrEmpty
                    ? guarded.Catches
                    : [.. guarded.Catches.Select(clause => clause with
                    {
                        Filter = clause.Filter is { } f ? SemanticExpressionRewrite.Expression(f, rewrite) : null,
                        Body = RewriteExpressions(clause.Body, rewrite)
                    })],
                Finally = guarded.Finally is { } fin ? RewriteExpressions(fin, rewrite) : null
            },
            _ => statement
        };

    private static bool IsKnownPureStructEnumerator(TypeConstraint type) =>
        type is TypeConstraint.ManagedValue { Type: var owner }
        && Model.TypeKey.IsCoreLibAssembly(owner.Assembly)
        && owner.Namespace is "System.Collections.Generic" or "System.Collections"
        && Model.WellKnownBclMembers.IsEnumerator(owner);

    private static bool TryBindCurrent(
        FreshIds fresh,
        SemanticExpression.Local enumerator,
        ref StructuredStatement.Block body,
        out SemanticExpression.Local? item,
        out bool converted)
    {
        item = null;
        converted = false;
        var id = enumerator.Id;
        var repeatable = IsKnownPureStructEnumerator(enumerator.Type);
        var reads = StructuredExpressionWalk.All(body).Where(node => IsCurrentRead(node, id)).Take(2).ToArray();
        if (reads.Length == 0)
        {
            return repeatable;
        }

        // Count all references, including deferred uses, but require a single
        // eager evaluation before changing the timing of a user getter.
        var entry = CurrentEntry(body, fresh, repeatable);
        if (!repeatable && (reads.Length != 1 || !ReadsFirst(entry, id, fresh)))
        {
            return false;
        }

        // Bind only the direct assignment or an exact conversion represented
        // by foreach (T x in source). Keep every other operation in the body.
        if (entry is StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local { Type: not TypeConstraint.ManagedByRef } target,
                    Value: var value
                }
            })
        {
            var cast = value is SemanticExpression.Unary { Operator: "cast" or "castvalue" } conversion
                && IsSpecificItemType(target.Type) && StructuralEquality.Equal(conversion.Type, target.Type)
                && IsCurrentRead(conversion.Operand, id);
            if (cast && reads.Length == 1 || IsCurrentRead(value, id))
            {
                for (var i = 0; i < body.Statements.Length; i++)
                {
                    if (ReferenceEquals(body.Statements[i], entry))
                    {
                        body = StructuredStatementFactory.Block(body.Statements.RemoveAt(i));
                        item = target;
                        converted = cast;
                        break;
                    }
                    if (Mentions(body.Statements[i], target.Id))
                        break;
                }
            }
        }

        if (item is null)
        {
            if (fresh.Take(id) is not { } next)
                return false;
            item = new SemanticExpression.Local(next, "item", reads[0].Type, reads[0].Evidence);
        }
        else if (reads.Length == 1)
        {
            return true;
        }
        else if (StructuredLocalWrites.Writes(body, item.Id))
        {
            return false;
        }

        body = ReplaceCurrentReads(body, id, item);
        return !StructuredLocalWrites.Writes(body, item.Id);
    }

    private static StructuredStatement? CurrentEntry(StructuredStatement.Block body, FreshIds fresh, bool repeatable)
    {
        Dictionary<int, int>? occurrences = null;
        var pending = new Stack<StructuredStatement>();
        pending.Push(body);
        while (pending.TryPop(out var statement))
        {
            if (statement is StructuredStatement.Block nested)
            {
                for (var i = nested.Statements.Length - 1; i >= 0; i--)
                    pending.Push(nested.Statements[i]);
                continue;
            }

            // A prefix write must be invisible on the exceptional path of
            // Current. Do not cross any control transfer or handler boundary.
            if (statement is not StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local { Type: not TypeConstraint.ManagedByRef } local,
                        Value: var value
                    }
                }
                || !RegisterOnly(value)
                || !repeatable && (fresh.HasExposedOperand(value)
                    || !fresh.IsPrivateTo(local.Id, occurrences ??= StructuredExpressionWalk.CountLocals(body))))
                return statement;
        }

        return null;
    }

    private static bool RegisterOnly(SemanticExpression expression) =>
        expression is SemanticExpression.RuntimeIntrinsic
            {
                Name: "Default" or "Uninitialized", Arguments.Length: 0, Operation: null,
                StructureReturn: null, FloatRegisters.IsDefaultOrEmpty: true, MarksReference: false
            }
        || ConditionEvaluation.Analyze(expression) == ConditionEffects.Registers
            && ConditionalAssignPass.IsPureAndNonThrowing(expression);

    private static bool ReadsFirst(StructuredStatement? entry, int enumeratorId, FreshIds fresh)
    {
        // Only these expressions execute once on entry. Inner loop conditions,
        // switch arms, handlers and lambda bodies have independent control flow.
        var value = entry switch
        {
            StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local } assign } => assign.Value,
            StructuredStatement.Semantic { Statement: SemanticStatement.Expression expression } => expression.Value,
            StructuredStatement.Semantic { Statement: SemanticStatement.Return returned } => returned.Value,
            StructuredStatement.Semantic { Statement: SemanticStatement.Throw { IsRethrow: false } thrown } => thrown.Value,
            StructuredStatement.If conditional => conditional.Condition,
            StructuredStatement.ForEach loop => loop.Collection,
            StructuredStatement.Using scoped => scoped.Initializer,
            StructuredStatement.Switch selection => selection.Selector,
            StructuredStatement.For { Initializer.Target: SemanticExpression.Local } loop => loop.Initializer.Value,
            _ => null
        };
        while (value is not null)
        {
            if (IsCurrentRead(value, enumeratorId))
                return true;

            value = EagerOperands(value).FirstOrDefault(operand => !RegisterOnly(operand) || fresh.HasExposedOperand(operand));
        }
        return false;
    }

    /// <summary>Operands evaluated in order before the operation itself can throw or observe memory.</summary>
    private static IEnumerable<SemanticExpression> EagerOperands(SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.Binary { Operator: "&&" or "||" or "??" } binary => [binary.Left],
            SemanticExpression.RuntimeIntrinsic { Name: "select" or "ssa.select" or "cselect", Arguments: [var test, ..] } => [test],
            SemanticExpression.RuntimeIntrinsic { Name: "yield.return", Arguments: [var yielded] } => [yielded],
            // Allocation precedes member and element initialization. Only
            // constructor arguments and dimensions precede allocation.
            SemanticExpression.NewObject { Members.IsDefaultOrEmpty: true } created =>
                created.CollectionItems.IsDefaultOrEmpty ? created.Arguments
                    : created.Arguments.Take(created.Arguments.Length - created.CollectionItems.Sum(item => item.Arity)),
            SemanticExpression.NewArray { HasInitializer: false } array => array.Lengths,
            SemanticExpression.Call { HiddenMethodInfo: null, StructureReturn: null }
                or SemanticExpression.Field or SemanticExpression.Binary or SemanticExpression.Unary
                or SemanticExpression.ArrayElement or SemanticExpression.Await => SemanticExpressionWalk.Children(expression),
            _ => []
        };

    private static bool IsCurrentRead(SemanticExpression expression, int enumeratorId) =>
        expression is SemanticExpression.Call
            { Receiver: { } rec, Arguments.Length: 0, StructureReturn: null, HiddenMethodInfo: null, Type: not TypeConstraint.ManagedByRef } call
            && MethodName(call) is "get_Current" or "Current"
            && CurrentReceiver(rec, enumeratorId)
        || expression is SemanticExpression.Field
            { IsStatic: false, Receiver: { } fieldRec, Key.Name: "Current" or "_current" or "current", Type: not TypeConstraint.ManagedByRef }
            && CurrentReceiver(fieldRec, enumeratorId);

    private static bool CurrentReceiver(SemanticExpression receiver, int id) =>
        receiver is SemanticExpression.Local local && local.Id == id
        || receiver is SemanticExpression.AddressOf { Target: SemanticExpression.Local target } && target.Id == id
        || receiver is SemanticExpression.Unary { Operand: SemanticExpression.Local address } unary
            && SemanticAliasing.IsAddressTakenUnary(unary)
            && address.Id == id;

    internal static bool IsNegationOf(SemanticExpression condition, int flagId) =>
        condition is SemanticExpression.Unary { Operator: "!", Operand: SemanticExpression.Local negated } && negated.Id == flagId
        || condition is SemanticExpression.Binary
        {
            Operator: "==",
            Left: SemanticExpression.Local compared,
            Right: SemanticExpression.Constant { Value: 0L or 0 or 0UL or false }
        } && compared.Id == flagId;

    /// <summary>
    /// 处理器是 finally 的异常路：必须以重抛/展开结束（不重抛的是吞并异常的用户 catch，绝不可删除！），
    /// 枚举器只经 Dispose 出现，其余调用要么是 personality，要么在续流里存在完全相同（声明类型+方法名）的调用。
    /// </summary>
    private static bool HandlerIsFinallyCleanup(
        StructuredStatement.Block handler,
        int enumeratorId,
        IEnumerable<StructuredStatement> continuation)
    {
        static string CallSignature(SemanticExpression.Call call) =>
            call.Method is { } m
                ? $"{m.DeclaringType.FullName}::{m.Name}/{call.Arguments.Length}"
                : $"?:{call.DisplayName}/{call.Arguments.Length}";

        var disposed = false;
        var rethrowsOrUnwinds = false;
        var continuationCalls = continuation
            .SelectMany(Semantics)
            .SelectMany(SemanticExpressionWalk.All)
            .OfType<SemanticExpression.Call>()
            .Select(CallSignature)
            .ToHashSet(StringComparer.Ordinal);
        foreach (var statement in Semantics(handler))
        {
            if (statement is SemanticStatement.Throw
                || Ir.SyntheticNoreturn.IsTerminator(statement))
            {
                rethrowsOrUnwinds = true;
            }

            // 用户 catch 里的堆写（字段/数组/指针写或 StoreIntrinsic）绝不是纯 finally Dispose 清理。
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Field or SemanticExpression.ArrayElement or SemanticExpression.Dereference }
                or SemanticStatement.StoreIntrinsic)
            {
                return false;
            }

            foreach (var expression in SemanticExpressionWalk.All(statement))
            {
                switch (expression)
                {
                    case SemanticExpression.NewObject created when !Khymics.Decompiler.Semantics.KnownPureCalls.IsPure(created):
                        return false;
                    case SemanticExpression.Call call when MethodName(call) == "Dispose" && IsEnumerator(call.Receiver, enumeratorId):
                        disposed = true;
                        break;
                    case SemanticExpression.Local local when local.Id == enumeratorId:
                        // 只允许作为 Dispose 的接收者出现（上面那一分支已经把它连同调用一起看过了）。
                        if (!IsDisposeReceiverOnly(statement, enumeratorId))
                        {
                            return false;
                        }

                        break;
                    case SemanticExpression.Call call
                        when StructuredCxxPersonality.IsCxa(call, "rethrow")
                            || StructuredCxxPersonality.IsCxa(call, "throw")
                            || (call.Method?.Name ?? call.DisplayName).Contains("_Unwind_Resume", StringComparison.Ordinal):
                        rethrowsOrUnwinds = true;
                        break;
                    case SemanticExpression.Call call
                        when !StructuredCxxPersonality.IsPersonalityValue(call)
                            && !continuationCalls.Contains(CallSignature(call)):
                        return false;
                    case SemanticExpression.RuntimeIntrinsic intrinsic
                        when StructuredCxxPersonality.IsCxa(intrinsic, "rethrow")
                            || StructuredCxxPersonality.IsCxa(intrinsic, "throw")
                            || intrinsic.Name.Contains("_Unwind_Resume", StringComparison.Ordinal):
                        rethrowsOrUnwinds = true;
                        break;
                    case SemanticExpression.RuntimeIntrinsic intrinsic
                        when intrinsic.Name.StartsWith("call.", StringComparison.Ordinal)
                            && !StructuredCxxPersonality.IsPersonalityValue(intrinsic)
                            && !StructuredCxxPersonality.IsCxa(intrinsic, "begin_catch")
                            && !StructuredCxxPersonality.IsCxa(intrinsic, "end_catch"):
                        return false;
                }
            }
        }

        return disposed && rethrowsOrUnwinds;
    }

    private static bool IsDisposeReceiverOnly(SemanticStatement statement, int enumeratorId)
    {
        foreach (var expression in SemanticExpressionWalk.All(statement))
        {
            if (expression is SemanticExpression.Call call
                && MethodName(call) == "Dispose"
                && IsEnumerator(call.Receiver, enumeratorId))
            {
                continue;
            }

            if (expression is SemanticExpression.Call other
                && other.Receiver is { } receiver
                && IsEnumerator(receiver, enumeratorId))
            {
                return false;
            }
        }

        // 除 Dispose 接收者之外的出现（实参、赋值右边）都算越界。
        var mentions = SemanticExpressionWalk.All(statement)
            .OfType<SemanticExpression.Local>()
            .Count(local => local.Id == enumeratorId);
        var disposes = SemanticExpressionWalk.All(statement)
            .OfType<SemanticExpression.Call>()
            .Count(call => MethodName(call) == "Dispose" && IsEnumerator(call.Receiver, enumeratorId));
        return mentions == disposes;
    }

    private static IEnumerable<SemanticStatement> Semantics(StructuredStatement statement)
    {
        switch (statement)
        {
            case StructuredStatement.Semantic semantic:
                yield return semantic.Statement;
                break;
            case StructuredStatement.Block block:
                foreach (var item in block.Statements.SelectMany(Semantics))
                {
                    yield return item;
                }

                break;
            case StructuredStatement.If conditional:
                yield return new SemanticStatement.Expression(conditional.Condition, conditional.Evidence);
                foreach (var item in Semantics(conditional.Then))
                {
                    yield return item;
                }

                if (conditional.Else is { } otherwise)
                {
                    foreach (var item in Semantics(otherwise))
                    {
                        yield return item;
                    }
                }

                break;
            case StructuredStatement.While loop:
                yield return new SemanticStatement.Expression(loop.Condition, loop.Evidence);
                foreach (var item in Semantics(loop.Body))
                {
                    yield return item;
                }

                break;
            case StructuredStatement.DoWhile loop:
                yield return new SemanticStatement.Expression(loop.Condition, loop.Evidence);
                foreach (var item in Semantics(loop.Body))
                {
                    yield return item;
                }

                break;
            case StructuredStatement.For loop:
                yield return loop.Initializer;
                if (!loop.ExtraInitializers.IsDefaultOrEmpty)
                {
                    foreach (var extra in loop.ExtraInitializers)
                    {
                        yield return extra;
                    }
                }

                yield return new SemanticStatement.Expression(loop.Condition, loop.Evidence);
                yield return loop.Iterator;
                if (!loop.ExtraIterators.IsDefaultOrEmpty)
                {
                    foreach (var extra in loop.ExtraIterators)
                    {
                        yield return extra;
                    }
                }

                foreach (var item in Semantics(loop.Body))
                {
                    yield return item;
                }

                break;
            case StructuredStatement.ForEach loop:
                yield return new SemanticStatement.Expression(loop.Collection, loop.Evidence);
                foreach (var item in Semantics(loop.Body))
                {
                    yield return item;
                }

                break;
            case StructuredStatement.Using scoped:
                yield return new SemanticStatement.Expression(scoped.Initializer, scoped.Evidence);
                foreach (var item in Semantics(scoped.Body))
                {
                    yield return item;
                }

                break;
            case StructuredStatement.Switch selection:
                yield return new SemanticStatement.Expression(selection.Selector, selection.Evidence);
                if (!selection.Cases.IsDefaultOrEmpty)
                {
                    foreach (var match in selection.Cases.SelectMany(item => item.Matches.IsDefaultOrEmpty ? [] : item.Matches))
                    {
                        yield return new SemanticStatement.Expression(match, selection.Evidence);
                    }

                    foreach (var item in selection.Cases.SelectMany(item => Semantics(item.Body)))
                    {
                        yield return item;
                    }
                }

                foreach (var item in Semantics(selection.Default))
                {
                    yield return item;
                }

                break;
            case StructuredStatement.GotoCase jumped when jumped.CaseValue is not null:
                yield return new SemanticStatement.Expression(jumped.CaseValue, jumped.Evidence);
                break;
            case StructuredStatement.Try guarded:
                foreach (var item in Semantics(guarded.Body))
                {
                    yield return item;
                }

                foreach (var clause in guarded.AllCatches())
                {
                    if (clause.Filter is { } filter)
                    {
                        yield return new SemanticStatement.Expression(filter, clause.Evidence);
                    }

                    foreach (var item in Semantics(clause.Body))
                    {
                        yield return item;
                    }
                }

                if (guarded.EffectiveFinally is { } finallyBlock)
                {
                    foreach (var item in Semantics(finallyBlock))
                    {
                        yield return item;
                    }
                }

                break;
        }
    }

    internal static bool Mentions(StructuredStatement statement, int localId) =>
        StructuredExpressionWalk.All(statement)
            .OfType<SemanticExpression.Local>()
            .Any(local => local.Id == localId);

    private static StructuredStatement RewriteNested(StructuredStatement statement, FreshIds fresh) =>
        StructuredRewrite.MapBlocks(statement, inner => RewriteBlock(inner, fresh));
}
