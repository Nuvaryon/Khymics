using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 把「只用一次」的局部代入它的使用处。语义层已经做过一遍单用前向代换，
/// 但那时定义与使用常常还分在两个基本块里——
/// IL2CPP 的空检查、边界检查把它们隔开了。检查折掉之后块并不会合并，语句要等结构化把块
/// 串成语句序列才真正挨在一起，所以同一条规则在这一层还能再收一大批。
///
/// 判据与语义层相同，只多一条对结构的限制：
/// <list type="number">
/// <item>定义紧邻使用点，且局部是使用点求值序里的第一个叶子——前后副作用顺序不变；</item>
/// <item>使用点必须是恰好求值一次的位置：普通语句、<c>if</c> 的条件、<c>switch</c> 的选择器、<c>for</c> 的初值
/// （进循环时求值一次：倒序遍历的 <c>int count = list.Count; for (int i = count - 1; …)</c> → <c>for (int i = list.Count - 1; …)</c>）、
/// <c>foreach</c> 的集合、<c>using</c> 的初值。
/// 循环条件不行，那里每轮都要重算一次，代入就把"算一次"变成了"算 n 次"。</item>
/// </list>
/// </summary>
public sealed class ExpressionInliningPass : IStructuredResugaringPass
{
    public StructuredStatement.Block Rewrite(
        StructuredStatement.Block body,
        StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        var uses = new UseCounts();
        CountBlock(body, uses);
        foreach (var guarded in StructuredStatements(body).OfType<StructuredStatement.Try>())
        {
            uses.Guarded.UnionWith(StructuredStatements(guarded.Body).SelectMany(DefinedLocals).Select(local => local.Id));
        }

        // lambda / 局部函数体里写过的外层局部是按引用捕获的变量：体在调用时、回调时执行，它的值随时可能被改写。
        // 不代进它的使用点（外层看到的「唯一定义」不是唯一的——Car.UpdateUpgrades 的 `newestWheel = null; … Create(…); … newestWheel`），
        // 读它的值也不越过调用（与读内存同等对待）。
        var capturedWrites = CapturedWrites(body);
        foreach (var sym in context.Semantic.Locals.Symbols.Values)
        {
            if (sym.IsCaptured)
            {
                capturedWrites.Add(sym.Id);
            }
        }

        foreach (var id in capturedWrites)
        {
            uses[id] = uses.GetValueOrDefault(id) + 2;
        }

        var run = new ExpressionInliningPass
        {
            captured = capturedWrites,
            _writtenParameters = CollectWrittenParameters(body),
            _fieldLookup = context.FieldLookup
        };
        return run.Project(InlineLambdaLocals(run.RewriteBlock(body, uses, ImmutableHashSet<int>.Empty), uses), context.FieldLookup as ITrivialConstructorLookup);
    }

    /// <summary>
    /// 代进字段读的值类型构造就是对应的那个实参：<c>v = new Vector2(a, b); … v.x</c> 代成 <c>new Vector2(a, b).x</c> 之后写回 <c>a</c>。
    /// 平凡构造器（<see cref="ITrivialConstructorLookup"/>）按布局顺序逐个写字段；其余实参没有副作用，丢掉看不出来。
    /// SIMD 车道的残留常这样（RopeVisual.BuildTubeMesh：z 先放一个打包对的 x、随后整句改写 z），留着构造后面认不出那一项是纯的。
    /// </summary>
    private StructuredStatement.Block Project(StructuredStatement.Block body, ITrivialConstructorLookup? constructors)
    {
        if (constructors is null)
        {
            return body;
        }

        var changed = false;
        var result = StructuredExpressionMap.Map(body, expression =>
        {
            if (expression is not SemanticExpression.Field
                {
                    IsStatic: false,
                    Key.Name: var name,
                    Receiver: SemanticExpression.NewObject { Members.IsDefault: true, Arguments: { Length: > 0 } arguments } created
                }
                || !KnownPureCalls.IsPureConstructor(created)
                || constructors.TrivialConstructorFields(created.ObjectType, arguments.Length) is not { } assigned
                || assigned.Select(field => field.Name).ToList().IndexOf(name) is not (>= 0 and var slot)
                || arguments.Where((_, index) => index != slot).Any(argument => !IsStrictlyPureForProjection(argument)))
            {
                return expression;
            }

            changed = true;
            return arguments[slot];
        });
        return changed ? result : body;
    }

    /// <summary>
    /// 供 <see cref="Project"/> 丢弃非目标构造实参使用的严格纯度判定：与 <see cref="StructuredEffects"/> 的严格副作用集合完全一致，
    /// 避免丢弃被副作用闸门计数的调用或对象构造而导致整趟 <see cref="ExpressionInliningPass"/> 被撤回。
    /// </summary>
    private static bool IsStrictlyPureForProjection(SemanticExpression expression) =>
        IsPure(expression)
        && SemanticExpressionWalk.Evaluated(expression).All(node => node switch
        {
            SemanticExpression.Call call => KnownPureCalls.IsPure(call),
            SemanticExpression.NewObject created => KnownPureCalls.IsPure(created),
            SemanticExpression.NewArray { Elements.IsDefaultOrEmpty: false } => false,
            _ => true
        });

    /// <summary>这一次改写里，lambda / 局部函数体写过的外层局部。</summary>
    private HashSet<int>? captured;

    /// <summary>整个方法体内被赋值或经 ref/out 改写过的形参下标集合（不可视为稳定非空）。</summary>
    private HashSet<int> _writtenParameters = [];

    private IInstanceFieldLookup? _fieldLookup;

    /// <summary>方法体里各 lambda（局部函数声明也是）的体给外层（方法或外层 lambda）局部赋过值、取址、++ / --、ref/out 传参或修改值类型字段的那些局部。</summary>
    internal static HashSet<int> CapturedWrites(StructuredStatement.Block body)
    {
        var written = new HashSet<int>();
        var totalCounts = StructuredExpressionWalk.CountLocals(body);
        foreach (var lambda in StructuredExpressionWalk.All(body).OfType<SemanticExpression.Lambda>())
        {
            var lambdaCounts = new Dictionary<int, int>();
            foreach (var expr in SemanticExpressionWalk.All(lambda))
            {
                if (expr is SemanticExpression.Local local)
                {
                    lambdaCounts[local.Id] = lambdaCounts.GetValueOrDefault(local.Id) + 1;
                }
            }

            if (lambda.StructuredBody is { } structured)
            {
                var checkedOuter = new HashSet<int>();
                foreach (var local in StructuredExpressionWalk.All(structured).OfType<SemanticExpression.Local>())
                {
                    if (!written.Contains(local.Id)
                        && checkedOuter.Add(local.Id)
                        && (local.Id < SemanticLocalRenumbering.NestedBase
                            || totalCounts.GetValueOrDefault(local.Id) > lambdaCounts.GetValueOrDefault(local.Id))
                        && StructuredLocalWrites.Writes(structured, local.Id))
                    {
                        written.Add(local.Id);
                    }
                }
            }

            foreach (var statement in lambda.BodyStatements)
            {
                foreach (var id in SemanticVariableWrites.Of(statement).Locals)
                {
                    if (id < SemanticLocalRenumbering.NestedBase
                        || totalCounts.GetValueOrDefault(id) > lambdaCounts.GetValueOrDefault(id))
                    {
                        written.Add(id);
                    }
                }
            }
        }

        return written;
    }

    private bool ReadsCaptured(SemanticExpression value) =>
        captured is { Count: > 0 } set
        && SemanticExpressionWalk.All(value).Any(node => node is SemanticExpression.Local local && set.Contains(local.Id));

    /// <summary>
    /// 每个局部读了几次；<see cref="Guarded"/> 是在 try 体里赋值的局部——try 里抛出时，catch 与之后的代码看得到它们赋没赋上，
    /// 有副作用的值不能越过给它们赋值的语句（<see cref="IsInert"/>）。
    /// </summary>
    private sealed class UseCounts : Dictionary<int, int>
    {
        public HashSet<int> Guarded { get; } = [];
    }

    /// <summary>
    /// <c>Action action = () => {…}; Foo(action);</c> → <c>Foo(() => {…});</c>。lambda 的创建没有副作用、也不读任何东西
    /// （捕获的是变量不是值），所以不受"紧邻"与"最左叶子"限制：只用一次、只定义一次就能代进使用点，中间隔着什么语句都行。
    /// 源码里委托实参几乎都是内联写的，留一个只用一次的局部反而不像源码。
    /// 方法组委托 <c>new D(this, M)</c>（委托构造 <c>.ctor(object, IntPtr)</c>，实参是目标与 <c>metadata.method</c>）同样：运行时的委托构造
    /// 没有用户可见的副作用，只读目标；目标是 <c>this</c>（不会变）或 null（静态方法）时同理。订阅 <c>x.f += OnAddCar</c> 原来多一句
    /// <c>Action&lt;Car&gt; action = OnAddCar;</c>——它的使用点里 <c>x.f</c> 的读排在它前面，按最左叶子规则代不进去。
    /// </summary>
    private static StructuredStatement.Block InlineLambdaLocals(
        StructuredStatement.Block body,
        UseCounts uses)
    {
        var definitions = new Dictionary<int, int>();
        CountDefinitions(body, definitions);
        var defLoopDepth = new Dictionary<int, int>();
        var useLoopDepth = new Dictionary<int, int>();
        CollectLoopDepths(body, 0, defLoopDepth, useLoopDepth);
        var lambdas = new Dictionary<int, SemanticExpression>();
        foreach (var statement in StructuredStatements(body))
        {
            if (statement is StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local local,
                        Value: var created
                    }
                }
                && (created is SemanticExpression.Lambda || IsMethodGroupDelegate(created))
                && uses.GetValueOrDefault(local.Id) == 1
                && definitions.GetValueOrDefault(local.Id) == 1
                // 绝不把循环外分配的委托/闭包下沉进循环体（否则从单次分配变成每圈重复分配且破坏引用相等性）。
                && defLoopDepth.GetValueOrDefault(local.Id) == useLoopDepth.GetValueOrDefault(local.Id))
            {
                lambdas[local.Id] = created;
            }
        }

        if (lambdas.Count == 0)
        {
            return body;
        }

        // 若某候选委托/lambda 局部本身被另一个候选 lambda 的表达式引用，不能在同一轮非递归替换中同时删掉两个定义
        // （否则内层局部会悬空触发 LostDefinition 撤回）；保守过滤掉被引用的内层候选，留给后续轮次安全内联。
        var referencedInsideLambdas = new HashSet<int>();
        foreach (var created in lambdas.Values)
        {
            foreach (var expr in SemanticExpressionWalk.All(created))
            {
                if (expr is SemanticExpression.Local innerLoc && lambdas.ContainsKey(innerLoc.Id))
                {
                    referencedInsideLambdas.Add(innerLoc.Id);
                }
            }
        }

        foreach (var id in referencedInsideLambdas)
        {
            lambdas.Remove(id);
        }

        if (lambdas.Count == 0)
        {
            return body;
        }

        var stripped = RemoveDefinitions(body, lambdas.Keys.ToHashSet());
        return StructuredExpressionMap.Map(
            stripped,
            expression => expression is SemanticExpression.Local local && lambdas.TryGetValue(local.Id, out var lambda)
                ? lambda
                : expression);
    }

    private static void CollectLoopDepths(
        StructuredStatement statement,
        int loopDepth,
        Dictionary<int, int> defDepth,
        Dictionary<int, int> useDepth)
    {
        if (statement is StructuredStatement.Block block)
        {
            foreach (var item in block.Statements)
            {
                CollectLoopDepths(item, loopDepth, defDepth, useDepth);
            }

            return;
        }

        if (statement is StructuredStatement.Semantic { Statement: var sem })
        {
            if (sem is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var val })
            {
                defDepth[target.Id] = loopDepth;
                foreach (var r in SemanticExpressionWalk.All(val).OfType<SemanticExpression.Local>())
                {
                    useDepth[r.Id] = Math.Max(useDepth.GetValueOrDefault(r.Id), loopDepth);
                }
            }
            else
            {
                foreach (var r in SemanticExpressionWalk.All(sem).OfType<SemanticExpression.Local>())
                {
                    useDepth[r.Id] = Math.Max(useDepth.GetValueOrDefault(r.Id), loopDepth);
                }
            }

            return;
        }

        var nextDepth = statement is StructuredStatement.While or StructuredStatement.DoWhile or StructuredStatement.For or StructuredStatement.ForEach
            ? loopDepth + 1
            : loopDepth;
        switch (statement)
        {
            case StructuredStatement.If conditional:
                MarkReads(conditional.Condition, loopDepth, useDepth);
                break;
            case StructuredStatement.While loop:
                MarkReads(loop.Condition, nextDepth, useDepth);
                break;
            case StructuredStatement.DoWhile loop:
                MarkReads(loop.Condition, nextDepth, useDepth);
                break;
            case StructuredStatement.For loop:
                MarkReads(loop.Initializer.Value, loopDepth, useDepth);
                MarkReads(loop.Condition, nextDepth, useDepth);
                MarkReads(loop.Iterator.Value, nextDepth, useDepth);
                break;
            case StructuredStatement.ForEach loop:
                MarkReads(loop.Collection, loopDepth, useDepth);
                break;
            case StructuredStatement.Using scope:
                MarkReads(scope.Initializer, loopDepth, useDepth);
                break;
            case StructuredStatement.Switch selection:
                MarkReads(selection.Selector, loopDepth, useDepth);
                break;
            case StructuredStatement.Try guarded when !guarded.Catches.IsDefaultOrEmpty:
                foreach (var c in guarded.Catches)
                {
                    if (c.Filter is { } f)
                    {
                        MarkReads(f, loopDepth, useDepth);
                    }
                }

                break;
        }

        foreach (var child in StructuredBlocks.Children(statement))
        {
            CollectLoopDepths(child, nextDepth, defDepth, useDepth);
        }

        static void MarkReads(SemanticExpression expr, int depth, Dictionary<int, int> map)
        {
            foreach (var r in SemanticExpressionWalk.All(expr).OfType<SemanticExpression.Local>())
            {
                map[r.Id] = Math.Max(map.GetValueOrDefault(r.Id), depth);
            }
        }
    }

    /// <summary>方法组委托的创建：两个实参，目标是 <c>this</c> 或 null，第二个是 <c>metadata.method</c> 方法令牌。</summary>
    private static bool IsMethodGroupDelegate(SemanticExpression expression) =>
        expression is SemanticExpression.NewObject
        {
            Arguments: [var target, SemanticExpression.RuntimeIntrinsic { Name: var token }]
        }
        && token.StartsWith("metadata.method:", StringComparison.Ordinal)
        && (target is SemanticExpression.Parameter { Index: -1 } or SemanticExpression.Constant { Value: null }
            || SemanticConstants.TryInt64(target, out var zero) && zero == 0);

    private static IEnumerable<StructuredStatement> StructuredStatements(StructuredStatement statement)
    {
        yield return statement;
        var children = statement switch
        {
            StructuredStatement.Block block => block.Statements.AsEnumerable(),
            StructuredStatement.If conditional => conditional.Else is null
                ? [conditional.Then]
                : [conditional.Then, conditional.Else],
            StructuredStatement.While loop => [loop.Body],
            StructuredStatement.DoWhile loop => [loop.Body],
            StructuredStatement.For loop => [loop.Body],
            StructuredStatement.ForEach loop => [loop.Body],
            StructuredStatement.Using scope => [scope.Body],
            StructuredStatement.Switch selection => selection.Cases.Select(item => (StructuredStatement)item.Body).Append(selection.Default),
            StructuredStatement.Try guarded => StructuredBlocks.Children(guarded),
            _ => []
        };
        foreach (var child in children.SelectMany(StructuredStatements))
        {
            yield return child;
        }
    }

    private static void CountDefinitions(StructuredStatement.Block body, Dictionary<int, int> definitions)
    {
        foreach (var statement in StructuredStatements(body))
        {
            foreach (var target in DefinedLocals(statement))
            {
                definitions[target.Id] = definitions.GetValueOrDefault(target.Id) + 1;
            }
        }
    }

    /// <summary>这一句（不含它里面的子语句）赋值的局部。</summary>
    private static IEnumerable<SemanticExpression.Local> DefinedLocals(StructuredStatement statement)
    {
        switch (statement)
        {
            case StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local local } }:
                yield return local;
                break;
            case StructuredStatement.For loop:
                if (loop.Initializer.Target is SemanticExpression.Local initLocal)
                {
                    yield return initLocal;
                }

                if (!loop.ExtraInitializers.IsDefaultOrEmpty)
                {
                    foreach (var extra in loop.ExtraInitializers)
                    {
                        if (extra.Target is SemanticExpression.Local extraLocal)
                        {
                            yield return extraLocal;
                        }
                    }
                }

                break;
            case StructuredStatement.ForEach { Item: { } local }:
                yield return local;
                break;
            case StructuredStatement.Using { Resource: var local }:
                yield return local;
                break;
            case StructuredStatement.Try guarded:
                if (guarded.Exception is { } legacyEx)
                {
                    yield return legacyEx;
                }

                if (!guarded.Catches.IsDefaultOrEmpty)
                {
                    foreach (var clause in guarded.Catches)
                    {
                        if (clause.Exception is { } catchEx)
                        {
                            yield return catchEx;
                        }
                    }
                }

                break;
        }
    }

    private static StructuredStatement.Block RemoveDefinitions(StructuredStatement.Block block, IReadOnlySet<int> locals) =>
        block with
        {
            Statements =
            [
                .. block.Statements
                    .Where(statement => statement is not StructuredStatement.Semantic
                    {
                        Statement: SemanticStatement.Assign { Target: SemanticExpression.Local local }
                    } || !locals.Contains(local.Id))
                    .Select(statement => RemoveDefinitions(statement, locals))
            ]
        };

    private static StructuredStatement RemoveDefinitions(StructuredStatement statement, IReadOnlySet<int> locals) =>
        statement switch
        {
            StructuredStatement.Block block => RemoveDefinitions(block, locals),
            StructuredStatement.If conditional => conditional with
            {
                Then = RemoveDefinitions(conditional.Then, locals),
                Else = conditional.Else is null ? null : RemoveDefinitions(conditional.Else, locals)
            },
            StructuredStatement.While loop => loop with { Body = RemoveDefinitions(loop.Body, locals) },
            StructuredStatement.DoWhile loop => loop with { Body = RemoveDefinitions(loop.Body, locals) },
            StructuredStatement.For loop => loop with { Body = RemoveDefinitions(loop.Body, locals) },
            StructuredStatement.ForEach loop => loop with { Body = RemoveDefinitions(loop.Body, locals) },
            StructuredStatement.Using scope => scope with { Body = RemoveDefinitions(scope.Body, locals) },
            StructuredStatement.Switch selection => selection with
            {
                Cases = [.. selection.Cases.Select(item => item with { Body = RemoveDefinitions(item.Body, locals) })],
                Default = RemoveDefinitions(selection.Default, locals)
            },
            StructuredStatement.Try guarded => guarded with
            {
                Body = RemoveDefinitions(guarded.Body, locals),
                Handler = RemoveDefinitions(guarded.Handler, locals),
                Catches = guarded.Catches.IsDefaultOrEmpty
                    ? guarded.Catches
                    : [.. guarded.Catches.Select(c => c with { Body = RemoveDefinitions(c.Body, locals) })],
                Finally = guarded.Finally is { } fin ? RemoveDefinitions(fin, locals) : null
            },
            _ => statement
        };

    private StructuredStatement.Block RewriteBlock(
        StructuredStatement.Block block,
        UseCounts uses,
        ImmutableHashSet<int>? nonNullParameters = null,
        bool childrenAlreadyRewritten = false)
    {
        if (block.Statements.IsDefaultOrEmpty)
        {
            return block;
        }

        var nonNull = nonNullParameters ?? ImmutableHashSet<int>.Empty;
        var index = new BlockIndex(this, uses.Guarded, block.Statements.Length);
        foreach (var statement in block.Statements)
        {
            var rewritten = childrenAlreadyRewritten ? statement : RewriteNested(statement, uses, nonNull);
            index.Append(rewritten, nonNull);
            nonNull = AddDereferencedParameters(nonNull, statement);
        }

        var latchCursor = index.Head;
        while (latchCursor is not null)
        {
            if (latchCursor.Statement is StructuredStatement.While loop
                && LatchedConditionIndexed(index, latchCursor, loop, uses) is var (preloadNode, foldedLoop))
            {
                var stepBack = latchCursor.Prev == preloadNode ? preloadNode.Prev : latchCursor.Prev;
                index.Replace(latchCursor, foldedLoop);
                index.Remove(preloadNode);
                latchCursor = stepBack ?? index.Head;
                continue;
            }

            latchCursor = latchCursor.Next;
        }

        // IL2CPP 在 try 块末尾调用后紧跟无异常表项的纯字段写入（如 FGS `write_instance_field_data`），
        // 导致结构化在调用处提前结束 try：`try { tmp = Call(); } catch (...) { ...; return; } obj.f = tmp;`。
        // 当无 finally、所有 catch 均无条件离开、且 tmp 仅在这条紧邻纯字段写里用一次时，将其吸回 try 体末尾并内联。
        for (var node = index.Head; node is { Next: { } nextNode }; node = node.Next)
        {
            while (node.Statement is StructuredStatement.Try guarded
                   && node.Next is { } trailingNode
                   && TryAbsorbTrailingStoreIntoTry(guarded, trailingNode.Statement, uses, node.NonNullParameters, out var absorbedTry))
            {
                index.Replace(node, absorbedTry);
                index.Remove(trailingNode);
            }
        }

        // 代入一次会造出新的相邻关系：`a = f(); b = g(); c = a - b;` 里先把 b 代入 c，
        // a 的定义才紧挨着它的使用点。只扫一遍就会停在半路上，所以扫到不动为止。
        var cursor = index.Head;
        while (cursor is { Next: not null })
        {
            if (cursor.Statement is not StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local local
                    } assign
                }
                || uses.GetValueOrDefault(local.Id) != 1
                || IsVoidExpression(assign.Value)
                || (assign.Value.Type is TypeConstraint.ManagedByRef && local.Type is not TypeConstraint.ManagedByRef)
                || NarrowsObject(local, assign.Value)
                || !TryFindUseIndexed(
                    index,
                    cursor,
                    local.Id,
                    assign.Value,
                    out var useNode)
                || IntegerReceiver(useNode.Statement, local.Id, assign.Value)
                || CopiedValueReceiver(useNode.Statement, local, assign.Value)
                || AssignedThroughTemporary(useNode.Statement, local)
                || PassedByRef(useNode.Statement, local, assign.Value)
                || WritesIntoFreshObject(useNode.Statement, assign.Value, local)
                || !TrySubstitute(useNode.Statement, local.Id, assign.Value, out var folded)
                    && !TrySink(useNode.Statement, cursor.Statement, local.Id, assign.Value, uses, cursor.NonNullParameters, out folded))
            {
                cursor = cursor.Next;
                continue;
            }

            var prev = cursor.Prev;
            index.Replace(useNode, folded);
            index.Remove(cursor);

            // 退回一步：定义消失后，它前面那条语句与新的使用点又成了相邻的一对。
            cursor = prev ?? index.Head;
        }

        // 属性的复合赋值（`transform.position += v`）：C# 只求值一次接收者，机器码把它放进局部、对它取值再赋值——
        // `t = this.transform; t.set_position(t.get_position() + v)`。局部只在这一句里当 setter 与同名 getter 的接收者（getter 最先求值），
        // 值求值两次也一样（纯，或只读的引擎取值）、是引用（值类型的局部是副本，换回原处就改到了原处）时代回两处，发射端写成复合赋值。
        var propCursor = index.Head;
        while (propCursor is { Next: { } nextProp })
        {
            if (propCursor.Statement is StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign { Target: SemanticExpression.Local { Type: TypeConstraint.ManagedReference } local, Value: var receiver }
                }
                && uses.GetValueOrDefault(local.Id) == 2
                && IsPure(receiver, readOnlyCalls: true)
                && nextProp.Statement is StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Expression
                    {
                        Value: SemanticExpression.Call
                        {
                            Receiver: SemanticExpression.Local { Id: var setterReceiver },
                            Method.Name: var setter,
                            Arguments: [var updated]
                        }
                    }
                } use
                && setterReceiver == local.Id
                && setter.StartsWith("set_", StringComparison.Ordinal)
                && LeftmostGetter(updated) is SemanticExpression.Call { Receiver: SemanticExpression.Local { Id: var getterReceiver }, Method.Name: var getter, Arguments.Length: 0 }
                && getterReceiver == local.Id
                && getter == "get_" + setter[4..])
            {
                var prev = propCursor.Prev;
                var rewrittenUse = (StructuredStatement)StructuredExpressionMap.Map(
                    use,
                    node => node is SemanticExpression.Local { Id: var id } && id == local.Id ? receiver : node);
                index.Replace(nextProp, rewrittenUse);
                index.Remove(propCursor);
                propCursor = prev ?? nextProp;
                continue;
            }

            propCursor = propCursor.Next;
        }

        return StructuredStatementFactory.Block(index.ToList());
    }

    private static bool IsVoidExpression(SemanticExpression expression) =>
        expression.Type is TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Void" } }
            or TypeConstraint.ManagedReference { Type: { Namespace: "System", Name: "Void" } };

    /// <summary>
    /// 仅当更新式是发射端能收成复合赋值（<c>r.P += v</c>，只求值一次接收者）的运算时返回其最左取值调用；
    /// 避免把 <c>GetComponent&lt;T&gt;()</c> 这类调用盲目复制进一般双参函数导致重复求值。
    /// </summary>
    private static SemanticExpression? LeftmostGetter(SemanticExpression value) =>
        value switch
        {
            SemanticExpression.Call
            {
                Receiver: null,
                Method.Name: "op_Addition" or "op_Subtraction" or "op_Multiply" or "op_Division"
                    or "op_BitwiseAnd" or "op_BitwiseOr" or "op_ExclusiveOr",
                Arguments: [var first, _]
            } => first,
            SemanticExpression.Binary
            {
                Operator: "+" or "-" or "*" or "/" or "+f" or "-f" or "*f" or "/f" or "&" or "|" or "^"
            } binary => binary.Left,
            _ => null
        };

    /// <summary>
    /// 局部声明成比 object 更具体的类型、值却是 object（<c>Match m = en.Current</c>）：那是 castclass / unbox.any
    /// 的结果。代进使用点类型就丢了——<c>en.Current.Groups</c> 编不过，foreach 也认不出循环变量的类型。
    /// </summary>
    private static bool NarrowsObject(SemanticExpression.Local local, SemanticExpression value) =>
        value.Type is TypeConstraint.ManagedReference { Type: { Namespace: "System", Name: "Object" } }
        && local.Type switch
        {
            TypeConstraint.ManagedReference { Type: { Namespace: "System", Name: "Object" } } => false,
            TypeConstraint.ManagedReference or TypeConstraint.ManagedValue or TypeConstraint.Enum => true,
            _ => false
        };

    /// <summary>
    /// 值类型局部是另一个变量（数组元素、字段、局部、形参）的拷贝，又被当成实例方法的接收者或写的基址：
    /// <c>Frame frame = frameList[i]; frame.Release();</c>（foreach 的循环变量）。值类型方法按引用拿 <c>this</c>，代进去就成了在原处调用、
    /// 改的是数组元素本身（<c>frameList[i].Release()</c>）。拷贝是语义的一部分，留着；值是调用结果这类临时值、调用的是属性取值时照常代。
    /// </summary>
    private static bool CopiedValueReceiver(StructuredStatement use, SemanticExpression.Local local, SemanticExpression value) =>
        local.Type is TypeConstraint.ManagedValue
        && value is SemanticExpression.ArrayElement or SemanticExpression.Field or SemanticExpression.Local or SemanticExpression.Parameter
        && StructuredExpressionWalk.All(use).Any(node => node is SemanticExpression.Call { Receiver: { } receiver } call
            && WrittenBase(receiver) is SemanticExpression.Local { Id: var receiverBase }
            && receiverBase == local.Id
            // 属性取值（`v.magnitude`）、ToString / Equals 一类按 .NET 的约定不改 this，照常代进去
            // （`new string[] { data.Time.ToString(…) }` 不必拆成先拷一份 DateTime）。
            && call.InlinedAccessor != InlinedAccessorKind.Getter
            && !ByRefFieldAddressFolding.IsReadOnlyInstanceMethod(call))
        || local.Type is TypeConstraint.ManagedValue
            && value is SemanticExpression.ArrayElement or SemanticExpression.Field or SemanticExpression.Local or SemanticExpression.Parameter
            && use is StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Field written } }
            && WrittenBase(written) is SemanticExpression.Local { Id: var writtenBase } && writtenBase == local.Id;

    /// <summary>
    /// 值类型的临时值（调用结果这类，不是变量）当写的基址或属性 setter 的接收者：C# 不许给非变量的成员赋值（CS1612）——
    /// g2 CarWheel 的 <c>smokeParticleSystem.emission.enabled = false</c>，源码先把模块放进局部（<c>var emission = ps.emission;
    /// emission.enabled = false;</c>，模块结构体的 setter 写穿到引擎对象）。机器码里这就是写进那份临时值，留着局部。
    /// 值是变量的拷贝时同样不代（<see cref="CopiedValueReceiver"/> 也拦着：代进去会改到原处）。
    /// </summary>
    private static bool AssignedThroughTemporary(StructuredStatement use, SemanticExpression.Local local) =>
        local.Type is TypeConstraint.ManagedValue
        && (use is StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Field written } }
                && WrittenBase(written) is SemanticExpression.Local { Id: var writtenBase } && writtenBase == local.Id
            || StructuredExpressionWalk.All(use).Any(node => node is SemanticExpression.Call { Receiver: SemanticExpression.Local receiver, Method.Name: var name } call
                && receiver.Id == local.Id
                && (name.StartsWith("set_", StringComparison.Ordinal) || call.InlinedAccessor == InlinedAccessorKind.Setter)));

    /// <summary>
    /// 局部按 <c>ref</c> / <c>out</c> 传给调用（<see cref="TypeConstraint.ManagedByRef"/>，非 <c>in</c>）：
    /// ECMA-334 要求 <c>ref</c>/<c>out</c> 实参必须是可寻址变量，不能把右值（如 <c>byte[] bytes = null; F(ref bytes)</c> 的 <c>null</c>
    /// 或调用结果 <c>ref Foo()</c>）代进去；若该局部是栈格恢复出的真实栈拷贝（<see cref="Semantics.JointSolver.UnifiedMemoryFacts.FrameVariableRule"/>），
    /// 也不能代回原存储以免改写原处。其余源自可寻址存储（字段 / 数组元素 / 局部 / 形参）的临时量在 IR 中本身就是该存储的地址，允许代回。
    /// </summary>
    private bool PassedByRef(StructuredStatement use, SemanticExpression.Local local, SemanticExpression value)
    {
        var isFrameCopy = local.Evidence.Items.Any(item => item.RuleId == Semantics.JointSolver.UnifiedMemoryFacts.FrameVariableRule);
        if (!isFrameCopy && IsAddressableStorage(value))
        {
            return false;
        }

        return StructuredExpressionWalk.All(use).Any(node => node switch
        {
            SemanticExpression.Call { ParameterTypes.IsDefaultOrEmpty: false } call =>
                ContainsByRefLocal(call.Arguments, call.ParameterTypes, local.Id),
            SemanticExpression.NewObject { ParameterTypes.IsDefaultOrEmpty: false } created =>
                ContainsByRefLocal(created.Arguments, created.ParameterTypes, local.Id),
            _ => false
        });
    }

    private bool IsAddressableStorage(SemanticExpression expression) => expression switch
    {
        SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.ArrayElement => true,
        SemanticExpression.Field { IsStatic: true } staticField =>
            !KnownPureCalls.IsConstantField(staticField)
            && staticField.Key is not
            {
                DeclaringType: { Namespace: "System", Name: "Guid" or "IntPtr" or "UIntPtr" or "DateTime" or "TimeSpan" or "Decimal" },
                Name: "Empty" or "Zero" or "MinValue" or "MaxValue"
            }
            && (_fieldLookup is not Semantics.IInitOnlyFieldLookup initOnly || initOnly.IsInitOnly(staticField.Key) != true)
            && (staticField.Type is not TypeConstraint.ManagedValue || _fieldLookup is Semantics.IInitOnlyFieldLookup),
        SemanticExpression.Field { IsStatic: false, Receiver: { } receiver, Key: var instKey } =>
            (_fieldLookup is not Semantics.IInitOnlyFieldLookup instInit || instInit.IsInitOnly(instKey) != true)
            && (receiver.Type is TypeConstraint.ManagedReference || IsAddressableStorage(receiver)),
        _ => false
    };

    private static bool ContainsByRefLocal(
        ImmutableArray<SemanticExpression> arguments,
        ImmutableArray<TypeConstraint> parameters,
        int localId)
    {
        var count = Math.Min(arguments.Length, parameters.Length);
        for (var index = 0; index < count; index++)
        {
            if (parameters[index] is TypeConstraint.ManagedByRef { Direction: not ByRefDirection.In }
                && arguments[index] is SemanticExpression.Local local
                && local.Id == localId)
            {
                return true;
            }
        }

        return false;
    }

    /// <summary>
    /// 刚分配的对象是这次写的基址（<c>x = new object[1]; x[0] = v;</c>，后面没人读 x）：写的是一个还要留着的变量，代进去成了 <c>new object[1][0] = v</c>（CS0178）。
    /// 留着局部，数组的初始化器和没人读的赋值都有专门的趟收。
    /// </summary>
    private static bool WritesIntoFreshObject(StructuredStatement use, SemanticExpression value, SemanticExpression.Local local)
    {
        if (value is not (SemanticExpression.NewArray or SemanticExpression.NewObject)
            || use is not StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: var target } })
        {
            return false;
        }

        while (true)
        {
            switch (target)
            {
                case SemanticExpression.Field { Receiver: { } receiver }:
                    target = receiver;
                    break;
                case SemanticExpression.ArrayElement element:
                    target = element.Array;
                    break;
                default:
                    return target is SemanticExpression.Local root && root.Id == local.Id;
            }
        }
    }

    private static SemanticExpression WrittenBase(SemanticExpression target)
    {
        var current = target;
        while (current is SemanticExpression.Field { Receiver: { } receiver })
        {
            current = receiver;
        }

        return current;
    }

    /// <summary>
    /// 整数值代进调用 / 字段 / 数组访问的接收者位置（TimeManager：<c>x20 = x - 8; … x20.get_Date()</c>，拿地址算出来的整数当 DateTime 用）：
    /// 留在局部里，发射端还能按用法给它定型、在声明处写重解释；代进去接收者就是一个整数，<c>(x - 8).Date</c> 编不过。
    /// 值是一次读（字段 / 形参 / 局部）或一次已解析的调用（返回值按 metadata 就是那个基元）、调用的是基元类型自己的方法
    /// （<c>int.ToString()</c>：il2cpp 传的是那个 int 的地址）时，接收者本来就是整数，照常代进去
    /// （AdFrequencyConfiguration.ToString 的 <c>"…" + delay.ToString() + …</c>、InAppSystem 的 <c>purchase.Finalized.ToString()</c>）；
    /// 带运算的值（<c>int num5 = k - 3; num5.ToString()</c>）仍留在局部里：那颗 int 局部是循环计数器按 int 定型的依据。
    /// </summary>
    private static bool IntegerReceiver(StructuredStatement use, int localId, SemanticExpression value) =>
        value is not SemanticExpression.Constant
        && value.Type is TypeConstraint.Integer
        && StructuredExpressionWalk.All(use).Any(node => node switch
        {
            SemanticExpression.Call { Method: not null, Receiver: SemanticExpression.Local receiver } call =>
                receiver.Id == localId
                && !(value is SemanticExpression.Field or SemanticExpression.Parameter or SemanticExpression.Local
                        or SemanticExpression.Call { Method: not null }
                    && IsPrimitiveOwner(call.Method?.DeclaringType)),
            SemanticExpression.Field { Receiver: SemanticExpression.Local receiver } => receiver.Id == localId,
            SemanticExpression.ArrayElement { Array: SemanticExpression.Local array } => array.Id == localId,
            _ => false
        });

    private static bool IsPrimitiveOwner(Model.TypeKey? type) =>
        type is
        {
            Namespace: "System",
            Name: "Boolean" or "Char" or "SByte" or "Byte" or "Int16" or "UInt16" or "Int32" or "UInt32" or "Int64" or "UInt64"
                or "IntPtr" or "UIntPtr"
        };

    private StructuredStatement RewriteNested(
        StructuredStatement statement,
        UseCounts uses,
        ImmutableHashSet<int> nonNullParameters)
    {
        switch (statement)
        {
            case StructuredStatement.Block block:
                return RewriteBlock(block, uses, nonNullParameters);
            case StructuredStatement.If conditional:
            {
                var afterCond = AddDereferencedParametersInExpr(nonNullParameters, conditional.Condition);
                return conditional with
                {
                    Then = RewriteBlock(conditional.Then, uses, afterCond),
                    Else = conditional.Else is null
                        ? null
                        : RewriteBlock(conditional.Else, uses, afterCond)
                };
            }
            case StructuredStatement.While loop:
                return loop with
                {
                    Body = RewriteBlock(loop.Body, uses, AddDereferencedParametersInExpr(nonNullParameters, loop.Condition))
                };
            case StructuredStatement.DoWhile loop:
                return IntoCondition(loop with
                {
                    Body = RewriteBlock(loop.Body, uses, nonNullParameters)
                }, id => uses.GetValueOrDefault(id) == 1);
            case StructuredStatement.For loop:
                return loop with
                {
                    Body = RewriteBlock(loop.Body, uses, nonNullParameters)
                };
            case StructuredStatement.ForEach loop:
                return loop with
                {
                    Body = RewriteBlock(loop.Body, uses, AddDereferencedParametersInExpr(nonNullParameters, loop.Collection))
                };
            case StructuredStatement.Using scope:
                return scope with
                {
                    Body = RewriteBlock(scope.Body, uses, AddDereferencedParametersInExpr(nonNullParameters, scope.Initializer))
                };
            case StructuredStatement.Switch selection:
            {
                var afterSelector = AddDereferencedParametersInExpr(nonNullParameters, selection.Selector);
                return selection with
                {
                    Cases = selection.Cases
                        .Select(item => item with { Body = RewriteBlock(item.Body, uses, afterSelector) })
                        .ToImmutableArray(),
                    Default = RewriteBlock(selection.Default, uses, afterSelector)
                };
            }
            case StructuredStatement.Try guarded:
                return guarded with
                {
                    Body = RewriteBlock(guarded.Body, uses, nonNullParameters),
                    Handler = RewriteBlock(guarded.Handler, uses, nonNullParameters),
                    Catches = guarded.Catches.IsDefaultOrEmpty
                        ? guarded.Catches
                        : [.. guarded.Catches.Select(clause => clause with { Body = RewriteBlock(clause.Body, uses, nonNullParameters) })],
                    Finally = guarded.Finally is { } fin ? RewriteBlock(fin, uses, nonNullParameters) : null
                };
            default:
                return statement;
        }
    }

    /// <summary>
    /// 紧邻的使用点仍按原规则代入（调用也可以，副作用顺序不变）。
    /// 值本身无副作用时，还可以隔过不改它依赖的语句：<c>t = this.handle; inputDelta = zero;
    /// t.anchoredPosition = zero</c> 中间那句写的是另一个字段。
    /// C# 转换运算符（ECMA-335 <c>op_Implicit</c> / <c>op_Explicit</c>）和数组元素读
    /// 与字段读一样没有用户可见副作用，因此
    /// <c>t = (T)1; n = 0; arr[i] = t</c> 中间那句也可以越过。
    /// 有副作用的值（调用）只越过惰性的语句（<see cref="IsInert"/>）：LLVM 常把寄存器上的算术排在调用和它的使用之间
    /// （MeshUtility 的 <c>int[] item2 = list[l]; int num15 = num11 + 2; int num16 = item2[num15];</c>）。
    /// </summary>
    private bool TryFindUseIndexed(
        BlockIndex index,
        StmtNode definition,
        int localId,
        SemanticExpression value,
        out StmtNode useNode)
    {
        useNode = definition;
        if (index.FirstUseAfter(localId, definition.Position) is not { } candidate)
        {
            return false;
        }

        useNode = candidate;
        if (ReferenceEquals(candidate, definition.Next))
        {
            return true;
        }

        var lo = definition.Position + 1;
        var hi = candidate.Position - 1;

        // 只读的引擎调用（`deltaTime = Time.deltaTime`）不写托管内存：与纯值一样越过改不到它的语句（它读的引擎状态只有调用改得了）。
        if (!IsPure(value, readOnlyCalls: true))
        {
            return index.AllInertBetween(lo, hi, value, localId);
        }

        if (!index.NoSemanticClobberBetween(lo, hi, value, localId))
        {
            return false;
        }

        if (!index.HasCompoundBetween(lo, hi))
        {
            return true;
        }

        // 若目标语句是普通语义语句，先用 O(1) 最左求值序校验过滤掉不可能代入的候选，避免白扫复合语句。
        if (candidate.Statement is StructuredStatement.Semantic
            && !TrySubstitute(candidate.Statement, localId, value, out _))
        {
            return false;
        }

        return index.CompoundStatementsPreserveBetween(lo, hi, value, localId);
    }

    /// <summary>
    /// 唯一的使用点在复合语句里面（if 的一臂、循环体 / 条件、switch 的某个 case）：把定义挪进去，在那一层接着代。
    /// 挪进去等于有条件地算、或者每圈重算：只有不会抛、读到的东西在那里不会变的值（<see cref="SemanticSubstitution.CannotThrow"/>）才可以，
    /// 复合语句里不改写这个局部和它读的局部 / 形参（<see cref="Touches"/>——别处还有定义也挡在这里）、不改写它读的 this 字段
    /// （<see cref="MayWriteReadFields"/>）。使用点在循环条件里时直接代进去；在块里时放到那个块开头，由那一层的代入接着收。
    /// 挪进循环收原子读（<see cref="IsAtomicRead"/>：clang 把循环里每圈都读的字段 / 拷贝提到了循环外，RopeVisual 的
    /// <c>float[] rest = _rest; for (…) num += rest[k];</c>）与操作数都是原子读的一次运算（<see cref="IsSingleOperation"/>：<c>length / num</c>、
    /// <c>count - 1</c>、<c>Mathf.Max(t, 0f)</c>——循环不变量外提的典型）：源码若把它写成了有名字的局部（TrackTerrain 的 <c>float stepAlong = pathLength / alongSegs;</c>），
    /// 那个名字我们也起不出来，留着只是一个 num，代进去更好读。多于一次运算的仍留在循环外。分支 / case 里至多算一次，带运算的也挪。
    /// </summary>
    private bool TrySink(
        StructuredStatement use,
        StructuredStatement definition,
        int localId,
        SemanticExpression value,
        UseCounts uses,
        ImmutableHashSet<int> nonNullParameters,
        out StructuredStatement sunk)
    {
        sunk = use;
        if (use is StructuredStatement.Semantic)
        {
            return false;
        }

        // 将紧邻 try 块之前的已知非空对象字段预读（clang 提前提出 try 外的 `x = t.field`）安全下沉到 try 体首句最左求值位：
        // 要求无 finally、catch 不引用该局部、该对象在支配路径上已解引用且未重写，且首句最左代入通过 LeftmostWalker 校验。
        if (use is StructuredStatement.Try guardedTry)
        {
            if (guardedTry.IsFinally
                || guardedTry.Finally is not null
                || guardedTry.Body.Statements.IsDefaultOrEmpty
                || !UsesLocal(guardedTry.Body, localId)
                || guardedTry.AllCatches().Any(c => UsesLocal(c.Body, localId) || (c.Filter is { } f && SemanticExpressionWalk.All(f).Any(n => n is SemanticExpression.Local l && l.Id == localId)))
                || !CanSafelySinkIntoTry(value, nonNullParameters)
                || Touches(guardedTry, value, localId)
                || !TrySubstitute(guardedTry.Body.Statements[0], localId, value, out var firstFolded))
            {
                return false;
            }

            sunk = guardedTry with
            {
                Body = guardedTry.Body with { Statements = guardedTry.Body.Statements.SetItem(0, firstFolded) }
            };
            return true;
        }

        if (!SemanticSubstitution.CannotThrow(value)
            || Touches(use, value, localId)
            || MayWriteReadFields(use, value))
        {
            return false;
        }

        StructuredStatement.Block Into(StructuredStatement.Block block) =>
            RewriteBlock(
                StructuredStatementFactory.Block(block.Statements.Insert(0, definition)),
                uses,
                nonNullParameters,
                childrenAlreadyRewritten: true);

        bool In(StructuredStatement.Block? block) => block is not null && UsesLocal(block, localId);

        bool InExpression(SemanticExpression expression) =>
            SemanticExpressionWalk.All(expression).Any(node => node is SemanticExpression.Local { Id: var id } && id == localId);

        bool Substituted(SemanticExpression expression, out SemanticExpression result) =>
            SemanticSubstitution.TryLeftmost(expression, localId, value, out result, pureValueConstruction: true);

        if (use is StructuredStatement.While or StructuredStatement.DoWhile or StructuredStatement.For or StructuredStatement.ForEach
            && !IsAtomicRead(value)
            && !IsSingleOperation(value))
        {
            return false;
        }

        switch (use)
        {
            case StructuredStatement.If conditional when In(conditional.Then):
                sunk = conditional with { Then = Into(conditional.Then) };
                return true;
            case StructuredStatement.If conditional when In(conditional.Else):
                sunk = conditional with { Else = Into(conditional.Else!) };
                return true;
            case StructuredStatement.While loop when InExpression(loop.Condition):
                if (!Substituted(loop.Condition, out var whileCondition))
                {
                    return false;
                }

                sunk = loop with { Condition = whileCondition };
                return true;
            case StructuredStatement.While loop when In(loop.Body):
                sunk = loop with { Body = Into(loop.Body) };
                return true;
            case StructuredStatement.DoWhile loop when InExpression(loop.Condition):
                if (!Substituted(loop.Condition, out var doCondition))
                {
                    return false;
                }

                sunk = loop with { Condition = doCondition };
                return true;
            case StructuredStatement.DoWhile loop when In(loop.Body):
                sunk = loop with { Body = Into(loop.Body) };
                return true;
            case StructuredStatement.For loop when InExpression(loop.Condition):
                if (!Substituted(loop.Condition, out var forCondition))
                {
                    return false;
                }

                sunk = loop with { Condition = forCondition };
                return true;
            case StructuredStatement.For loop when In(loop.Body):
                sunk = loop with { Body = Into(loop.Body) };
                return true;
            case StructuredStatement.ForEach loop when In(loop.Body):
                sunk = loop with { Body = Into(loop.Body) };
                return true;
            case StructuredStatement.Switch selection:
                for (var index = 0; index < selection.Cases.Length; index++)
                {
                    if (In(selection.Cases[index].Body))
                    {
                        sunk = selection with
                        {
                            Cases = selection.Cases.SetItem(index, selection.Cases[index] with { Body = Into(selection.Cases[index].Body) })
                        };
                        return true;
                    }
                }

                if (In(selection.Default))
                {
                    sunk = selection with { Default = Into(selection.Default) };
                    return true;
                }

                return false;
            default:
                return false;
        }
    }

    /// <summary>
    /// 值读的字段 / 数组 / 纯 getter / 取址内存可能在复合语句里被改写：有调用（按契约无副作用的库函数、转换除外）、分配、未知的内建 / 存储，
    /// 或者写了可能别名到的字段 / 数组元素 / 指针解引用。
    /// </summary>
    private bool MayWriteReadFields(StructuredStatement statement, SemanticExpression value)
    {
        if (!ReadsMutableMemory(value))
        {
            return false;
        }

        return StructuredStatements(statement).SelectMany(Assignments).Any(item =>
                item is SemanticStatement.StoreIntrinsic
                || item is SemanticStatement.Assign { Target: SemanticExpression.Dereference }
                || item is SemanticStatement.Assign { Target: SemanticExpression.Unary unary } && SemanticAliasing.IsAddressTakenUnary(unary)
                || item is SemanticStatement.Assign { Target: var written and (SemanticExpression.Field or SemanticExpression.ArrayElement) }
                    && ManagedAliasing.MayChange(written, value, _fieldLookup))
            || StructuredExpressionWalk.All(statement).Any(node => node switch
            {
                SemanticExpression.Call call => !KnownPureCalls.IsPure(call) && !KnownPureCalls.IsReadOnly(call) && !IsConversionOperator(call)
                    && call.InlinedAccessor != InlinedAccessorKind.Getter,
                SemanticExpression.NewObject created => !KnownPureCalls.IsPure(created),
                SemanticExpression.NewArray or SemanticExpression.Await => true,
                SemanticExpression.RuntimeIntrinsic intrinsic => !SemanticSubstitution.IsSelect(intrinsic.Name) && !IsConversionName(intrinsic.Name),
                _ => false
            });
    }

    private static bool ReadsMutableMemory(SemanticExpression expression) => expression switch
    {
        SemanticExpression.Constant => false,
        SemanticExpression.Local local => local.Type is TypeConstraint.ManagedByRef,
        SemanticExpression.Parameter param => param.Type is TypeConstraint.ManagedByRef,
        SemanticExpression.Field field when KnownPureCalls.IsConstantField(field) => false,
        SemanticExpression.Field { IsStatic: false } field when StructuredLocalWrites.StackRoot(field) is not null => false,
        SemanticExpression.Field { IsStatic: false, Receiver: { Type: TypeConstraint.ManagedValue } receiver } => ReadsMutableMemory(receiver),
        SemanticExpression.Field => true,
        SemanticExpression.ArrayElement => true,
        SemanticExpression.Dereference => true,
        SemanticExpression.AddressOf => true,
        SemanticExpression.Binary binary => ReadsMutableMemory(binary.Left) || ReadsMutableMemory(binary.Right),
        SemanticExpression.Unary unary => ReadsMutableMemory(unary.Operand),
        SemanticExpression.Call call =>
            call.InlinedAccessor == InlinedAccessorKind.Getter
            || KnownPureCalls.IsReadOnly(call)
            || (call.Receiver is { } recv && ReadsMutableMemory(recv))
            || call.Arguments.Any(ReadsMutableMemory),
        SemanticExpression.NewObject created => created.Arguments.Any(ReadsMutableMemory),
        SemanticExpression.NewArray arr => (arr.ExtraLengths.IsDefaultOrEmpty ? false : arr.ExtraLengths.Any(ReadsMutableMemory)) || ReadsMutableMemory(arr.Length),
        SemanticExpression.RuntimeIntrinsic intrinsic => intrinsic.Arguments.Any(ReadsMutableMemory),
        _ => false
    };

    /// <summary>这一句自己的语义语句（for 的初值、步进及 Extra* 也算）；子语句由调用方另走。</summary>
    private static IEnumerable<SemanticStatement> Assignments(StructuredStatement statement)
    {
        switch (statement)
        {
            case StructuredStatement.Semantic semantic:
                yield return semantic.Statement;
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

                yield return loop.Iterator;
                if (!loop.ExtraIterators.IsDefaultOrEmpty)
                {
                    foreach (var extra in loop.ExtraIterators)
                    {
                        yield return extra;
                    }
                }

                break;
        }
    }

    /// <summary>
    /// 一次运算、操作数都是不带运算的读：二元运算（<c>length / num</c>、<c>pos.z * noiseFrequency</c>）或一次调用（<c>Mathf.Max(t, 0f)</c>、
    /// <c>Math.Max(length, 0)</c>）。会不会抛、有没有副作用由调用方按 <see cref="SemanticSubstitution.CannotThrow"/> 另查——过得去的调用只有按契约无副作用、不抛的库函数。
    /// </summary>
    private static bool IsSingleOperation(SemanticExpression value) =>
        value is SemanticExpression.Binary binary && IsAtomicRead(binary.Left) && IsAtomicRead(binary.Right)
        || value is SemanticExpression.Call call && call.Arguments.All(IsAtomicRead);

    /// <summary>不带运算的读：常数、局部、形参、字段（哪些字段读挪得动由 <see cref="SemanticSubstitution.CannotThrow"/> 定），及它们的数值转换。</summary>
    private static bool IsAtomicRead(SemanticExpression value) => value switch
    {
        SemanticExpression.Constant or SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Field => true,
        SemanticExpression.Unary { Operator: "cast" or "int_convert" or "uint_convert" or "float_convert" or "truncate" or "zero_extend" or "sign_extend" } unary =>
            IsAtomicRead(unary.Operand),
        _ => false
    };

    /// <summary>
    /// do-while 的条件紧接着体末求值：体末一句 <c>t = E</c>、t 只在条件里读这一次时代进条件
    /// （SkinsManager 的 <c>do { …; num++; num2 = skinCase.Length; } while (num &lt; num2)</c> 成 <c>while (num &lt; skinCase.Length)</c>，
    /// 后面才收得成 for）。E 在两种写法里都是每圈测条件之前求一次，有副作用（调用）也一样；条件里排在 t 前面的部分按最左代入的规则核对
    /// （E 不越过会改它所读之物的求值、E 自己会写就不越过读）。体里没有本循环的 continue——它直接去测条件、跳过那句赋值，
    /// 条件读到的是上一轮的 t。<paramref name="readOnce"/>：整份体里 t 只被读这一次。
    /// </summary>
    private static StructuredStatement.DoWhile IntoCondition(StructuredStatement.DoWhile loop, Func<int, bool> readOnce)
    {
        var last = StructuredContinuation.PreviousVisible(loop.Body.Statements, loop.Body.Statements.Length);
        if (last < 0
            || loop.Body.Statements[last] is not StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Assign { Target: SemanticExpression.Local local, Value: var value }
            }
            || !readOnce(local.Id)
            || NarrowsObject(local, value)
            || loop.Body.Statements.Any(ContinuesHere)
            || !SemanticSubstitution.TryLeftmost(loop.Condition, local.Id, value, out var condition, pureValueConstruction: true))
        {
            return loop;
        }

        return loop with
        {
            Body = StructuredStatementFactory.Block(loop.Body.Statements.RemoveAt(last)),
            Condition = condition
        };
    }

    /// <summary>
    /// 循环旋转留下的条件预载：<c>v = E; while (C(v)) { …; v = E; }</c>，v 只在条件里读这一次——每次测条件之前都刚好求过一次 E
    /// （进循环前一次、每圈回边前一次），写回条件 <c>while (C(E)) { … }</c> 求值的次数与时刻都不变，E 有副作用（调用）也一样
    /// （MeshUtility 的 <c>int[] item = list[l]; while (n &lt; item.Length) { …; item = list[l]; }</c>，源码 <c>n &lt; submeshes[i].Length</c>）。
    /// 两份 <c>v = E</c> 与循环入口 / 体末之间只许有惰性的语句（<see cref="IsInert"/>：归纳变量的 <c>i = 0</c>、<c>i = j + 2</c>）与一句收尾的 continue。
    /// 条件里排在 v 前面的部分按最左代入的规则核对；体里别处没有本循环的 continue（它不经过体末那句就去测条件）、没有标签 / 跳转，
    /// 体的其余部分不写 v。返回循环前那份的位置与改好的循环。
    /// </summary>
    private (StmtNode Preload, StructuredStatement.While Loop)? LatchedConditionIndexed(
        BlockIndex index,
        StmtNode atNode,
        StructuredStatement.While loop,
        UseCounts uses)
    {
        var body = loop.Body.Statements;
        var trailing = body.Length > 0 && body[^1] is StructuredStatement.Continue;
        foreach (var id in SemanticExpressionWalk.All(loop.Condition).OfType<SemanticExpression.Local>().Select(local => local.Id).Distinct())
        {
            if (uses.GetValueOrDefault(id) != 1)
            {
                continue;
            }

            var latch = Reaching(body, trailing ? body.Length - 1 : body.Length, id, uses.Guarded);
            if (latch < 0)
            {
                continue;
            }

            var preloadNode = index.ReachingBefore(atNode, id);
            if (preloadNode is null
                || preloadNode.Statement is not StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign { Target: SemanticExpression.Local local, Value: var value }
                }
                || body[latch] is not StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Value: var again } }
                || !StructuralEquality.Equal(value, again)
                || NarrowsObject(local, value))
            {
                continue;
            }

            var rest = body.RemoveAt(latch);
            if ((trailing ? rest.RemoveAt(rest.Length - 1) : rest).Any(ContinuesHere)
                || StructuredLabels.ContainsJumpOrLabel(loop)
                || StructuredLocalWrites.Writes(StructuredStatementFactory.Block(rest), id)
                || !SemanticSubstitution.TryLeftmost(loop.Condition, id, value, out var condition, pureValueConstruction: true))
            {
                continue;
            }

            return (preloadNode, loop with { Condition = condition, Body = StructuredStatementFactory.Block(rest) });
        }

        return null;
    }

    /// <summary>
    /// <paramref name="end"/> 之前最近一句给局部 <paramref name="id"/> 赋值的 <c>v = E</c> 的位置：它与 end 之间的语句都不提到 v、
    /// 对 E 惰性（<see cref="IsInert"/>）；没有这样一句为 -1。
    /// </summary>
    private int Reaching(IReadOnlyList<StructuredStatement> items, int end, int id, IReadOnlySet<int> guarded)
    {
        var index = end - 1;
        while (index >= 0 && !StructuredExpressionWalk.All(items[index]).Any(node => node is SemanticExpression.Local { Id: var mentioned } && mentioned == id))
        {
            index--;
        }

        if (index < 0
            || items[index] is not StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var target }, Value: var value }
            }
            || target != id)
        {
            return -1;
        }

        for (var between = index + 1; between < end; between++)
        {
            if (!IsInert(items[between], value, id, guarded))
            {
                return -1;
            }
        }

        return index;
    }

    /// <summary>本循环的 continue：内层循环与 finally 里的属于它们自己，switch 与 catch 里的仍是本循环的。</summary>
    private static bool ContinuesHere(StructuredStatement statement) =>
        statement switch
        {
            StructuredStatement.Continue => true,
            StructuredStatement.Block block => block.Statements.Any(ContinuesHere),
            StructuredStatement.If conditional => ContinuesHere(conditional.Then) || conditional.Else is { } otherwise && ContinuesHere(otherwise),
            StructuredStatement.Using scope => ContinuesHere(scope.Body),
            StructuredStatement.Try guarded => ContinuesHere(guarded.Body)
                || (!guarded.IsFault && guarded.AllCatches().Any(clause => ContinuesHere(clause.Body))),
            StructuredStatement.Switch selection => selection.Cases.Any(item => ContinuesHere(item.Body)) || ContinuesHere(selection.Default),
            _ => false
        };

    /// <summary>
    /// 只在寄存器上算：非 byref 局部、形参、常数与它们的运算 / 转换 / 选择，以及按契约无副作用的库函数（<see cref="KnownPureCalls"/>），
    /// 不读内存、不调用有副作用的东西。
    /// </summary>
    private static bool IsRegisterValue(SemanticExpression expression) => expression switch
    {
        SemanticExpression.Constant => true,
        SemanticExpression.Local { Type: not TypeConstraint.ManagedByRef } => true,
        SemanticExpression.Parameter { Type: not TypeConstraint.ManagedByRef } => true,
        // 按契约不变的静态字段、寄存器上算出的值类型临时值里取一段（`Vector3.up.z`）：同样读不到会变的内存。
        SemanticExpression.Field constant when KnownPureCalls.IsConstantField(constant) => true,
        SemanticExpression.Field field when ManagedAliasing.ProjectedValue(field) is { } projected => IsRegisterValue(projected),
        SemanticExpression.Binary { Operator: "/" or "%" or "/u" or "%u" or "div" or "rem" or "udiv" or "urem" or "sdiv" or "srem" or "div.un" or "rem.un" } div =>
            div.Operator is "/" or "%" or "div" or "rem"
            && div.Type is TypeConstraint.Float
            && IsRegisterValue(div.Left)
            && IsRegisterValue(div.Right),
        SemanticExpression.Binary binary => IsRegisterValue(binary.Left) && IsRegisterValue(binary.Right),
        SemanticExpression.Unary unary =>
            ConditionEvaluation.IsRegisterOperator(unary) && IsRegisterValue(unary.Operand),
        SemanticExpression.RuntimeIntrinsic select when SemanticSubstitution.IsSelect(select.Name) => select.Arguments.All(IsRegisterValue),
        SemanticExpression.Call call when KnownPureCalls.IsPure(call) => call.Arguments.All(IsRegisterValue),
        _ => false
    };

    /// <summary>复合语句可能改到 <paramref name="value"/> 读的局部 / 形参或被代的局部：写（含 ref / out / AddressOf / NewObject）、跳转 / 标签、提到它们的 lambda。</summary>
    private bool Touches(StructuredStatement statement, SemanticExpression value, int localId)
    {
        var reads = SemanticExpressionWalk.All(value).ToList();
        var locals = reads.OfType<SemanticExpression.Local>().Select(local => local.Id).Append(localId).ToHashSet();
        var parameters = reads.OfType<SemanticExpression.Parameter>().Select(parameter => parameter.Index).ToHashSet();
        if (StructuredLabels.ContainsJumpOrLabel(statement)
            || ReadsCaptured(value) && StructuredExpressionWalk.All(statement).Any(node => node is SemanticExpression.Call or SemanticExpression.NewObject)
            || locals.Any(id => StructuredLocalWrites.Writes(statement, id))
            || StructuredExpressionWalk.All(statement).OfType<SemanticExpression.Lambda>().Any(lambda =>
                SemanticExpressionWalk.All(lambda).Any(node =>
                    node is SemanticExpression.Local local && locals.Contains(local.Id)
                    || node is SemanticExpression.Parameter parameter && parameters.Contains(parameter.Index))))
        {
            return true;
        }

        if (parameters.Count > 0)
        {
            var aliasedLocals = new HashSet<int>();
            var aliasedParams = new HashSet<int>();
            SemanticAliasing.CollectAliased(statement, AliasPinOptions.ForStructuringAliasPinning, aliasedLocals, aliasedParams);
            if (parameters.Any(index => aliasedParams.Contains(index)
                    || StructuredStatements(statement).SelectMany(Assignments).Any(item => WritesParameter(item, index))
                    || StructuredExpressionWalk.All(statement).Any(expr => ExpressionWritesParameter(expr, index))))
            {
                return true;
            }
        }

        return false;
    }

    /// <summary>语句写 <paramref name="value"/> 读的局部 / 形参：整句赋值的目标，或经 ref / out（值类型局部按地址）交给调用。</summary>
    private static bool WritesRead(SemanticStatement statement, SemanticExpression value) =>
        SemanticExpressionWalk.All(value).Any(node => node switch
        {
            SemanticExpression.Local local => StructuredLocalWrites.Writes(statement, local.Id),
            SemanticExpression.Parameter parameter => WritesParameter(statement, parameter.Index),
            _ => false
        });

    private static bool WritesParameter(SemanticStatement statement, int index) =>
        statement is SemanticStatement.Assign { Target: var target } && RootedAtParameter(target, index)
        || (statement is SemanticStatement.StoreIntrinsic store
            && store.Arguments
                .Skip(store.KnownAddressStart ?? Math.Clamp(store.ValueCount, 0, store.Arguments.Length))
                .Any(arg => (store.Name.Contains("writeback", StringComparison.Ordinal)
                        || arg.Type is TypeConstraint.ManagedValue or TypeConstraint.ManagedByRef
                        || arg is SemanticExpression.AddressOf)
                    && RootedAtParameter(arg, index)))
        || SemanticExpressionWalk.All(statement).Any(expr => ExpressionWritesParameter(expr, index));

    private static bool ExpressionWritesParameter(SemanticExpression expression, int index) =>
        expression switch
        {
            SemanticExpression.Call call => PassesParameter(call.Arguments, call.ParameterTypes, index)
                || (call.StructureReturn is { } sret && RootedAtParameter(sret, index))
                || (call.Receiver is { Type: TypeConstraint.ManagedValue or TypeConstraint.ManagedByRef } recv
                    && call.InlinedAccessor != InlinedAccessorKind.Getter
                    && !Semantics.ByRefFieldAddressFolding.IsReadOnlyInstanceMethod(call)
                    && RootedAtParameter(recv, index)),
            SemanticExpression.NewObject created => PassesParameter(created.Arguments, created.ParameterTypes, index),
            SemanticExpression.AddressOf address => RootedAtParameter(address.Target, index),
            SemanticExpression.Unary unary when SemanticAliasing.IsAddressTakenUnary(unary) || SemanticAliasing.IsMutatingUnary(unary) =>
                RootedAtParameter(unary.Operand, index),
            SemanticExpression.RuntimeIntrinsic intrinsic when intrinsic.StructureReturn is { } sret && RootedAtParameter(sret, index) => true,
            _ => false
        };

    /// <summary>
    /// 写到这个位置就是改写形参 <paramref name="index"/>：形参本身，或按值 / byref / 未定型传入的复合存储里的字段 / 数组元素。
    /// 引用类型形参的字段写改的是对象，不算（但按地址/byref 取其字段除外）。
    /// </summary>
    private static bool RootedAtParameter(SemanticExpression target, int index) => target switch
    {
        SemanticExpression.Parameter parameter => parameter.Index == index,
        SemanticExpression.Field { IsStatic: false, Receiver: { Type: TypeConstraint.ManagedValue or TypeConstraint.ManagedByRef or TypeConstraint.Unknown } receiver } =>
            RootedAtParameter(receiver, index),
        SemanticExpression.ArrayElement { Array: { Type: TypeConstraint.ManagedValue or TypeConstraint.ManagedByRef or TypeConstraint.Unknown } array } =>
            RootedAtParameter(array, index),
        SemanticExpression.AddressOf { Target: var inner } => RootedAtParameter(inner, index),
        SemanticExpression.Unary unary when SemanticAliasing.IsAddressTakenUnary(unary) => RootedAtParameter(unary.Operand, index),
        SemanticExpression.Dereference { Pointer: SemanticExpression.AddressOf { Target: var inner } } => RootedAtParameter(inner, index),
        _ => false
    };

    /// <summary>形参 <paramref name="index"/> 按 ref / out 交给这次调用或构造。</summary>
    private static bool PassesParameter(
        ImmutableArray<SemanticExpression> arguments,
        ImmutableArray<TypeConstraint> parameterTypes,
        int index)
    {
        for (var position = 0; position < arguments.Length; position++)
        {
            var isByRef = !parameterTypes.IsDefaultOrEmpty && position < parameterTypes.Length
                ? parameterTypes[position] is TypeConstraint.ManagedByRef { Direction: not ByRefDirection.In }
                : arguments[position].Type is TypeConstraint.ManagedByRef { Direction: not ByRefDirection.In };
            if (isByRef && RootedAtParameter(arguments[position], index))
            {
                return true;
            }
        }

        return false;
    }

    private static bool UsesLocal(StructuredStatement statement, int localId)
    {
        var uses = new Dictionary<int, int>();
        CountStatement(statement, uses);
        return uses.GetValueOrDefault(localId) > 0;
    }

    /// <summary><paramref name="readOnlyCalls"/>：只读的引擎调用（<see cref="KnownPureCalls.IsReadOnly"/>）也算——它不写，但读引擎状态。</summary>
    private static bool IsPure(SemanticExpression expression, bool readOnlyCalls = false)
    {
        bool Pure(SemanticExpression item) => IsPure(item, readOnlyCalls);
        return expression switch
        {
            SemanticExpression.Constant or SemanticExpression.Local
                or SemanticExpression.Parameter => true,
            SemanticExpression.Field field =>
                field.Receiver is null || Pure(field.Receiver),
            SemanticExpression.ArrayElement element =>
                Pure(element.Array)
                && Pure(element.Index)
                && (element.Second is null || Pure(element.Second))
                && (element.ExtraIndices.IsDefaultOrEmpty || element.ExtraIndices.All(Pure)),
            SemanticExpression.Binary binary =>
                Pure(binary.Left) && Pure(binary.Right),
            SemanticExpression.Unary unary =>
                ConditionEvaluation.IsRegisterOperator(unary) && Pure(unary.Operand),
            SemanticExpression.Call call when IsConversionOperator(call) =>
                (call.Receiver is null || Pure(call.Receiver))
                && call.Arguments.All(Pure),
            SemanticExpression.RuntimeIntrinsic intrinsic when IsConversionName(intrinsic.Name) =>
                intrinsic.Arguments.All(Pure),
            // 选择只在算好的值里挑一个；按契约无副作用的库函数只是实参的函数（Mathf.Max、Vector3 运算）。
            SemanticExpression.RuntimeIntrinsic select when SemanticSubstitution.IsSelect(select.Name) => select.Arguments.All(Pure),
            SemanticExpression.Call call when KnownPureCalls.IsPure(call) => call.Arguments.All(Pure),
            SemanticExpression.Call call when KnownPureCalls.IsPureValueQuery(call) =>
                Pure(call.Receiver!) && call.Arguments.All(Pure),
            // 内联访问器折回的取值（二进制里只是一次实例字段读）与字段读一样。
            SemanticExpression.Call call when InlinedAccessorPurity.IsPureLoad(call) => Pure(call.Receiver!),
            SemanticExpression.Call call when readOnlyCalls && KnownPureCalls.IsReadOnly(call) =>
                (call.Receiver is null || Pure(call.Receiver)) && call.Arguments.All(Pure),
            // Unity 数学值类型的构造：就地构造、不分配，构造器只写这颗新值的字段。
            SemanticExpression.NewObject created when KnownPureCalls.IsPure(created) => created.Arguments.All(Pure),
            _ => false
        };
    }

    /// <summary>
    /// 仅把已知无副作用的 BCL / Unity 数学值类型转换运算符和内建 IR 转换视作纯转换；
    /// 任意用户自定义的 <c>op_Implicit</c>/<c>op_Explicit</c> 可能抛异常、写状态或读可变字段，绝不盲目当成纯调用！
    /// </summary>
    private static bool IsConversionOperator(SemanticExpression.Call call)
    {
        var name = call.Method?.Name ?? call.DisplayName;
        var dot = name.LastIndexOf('.');
        var simple = dot < 0 ? name : name[(dot + 1)..];
        if (simple is "int_convert" or "float_convert" or "abi.return_cast")
        {
            return true;
        }

        if (simple is not ("op_Implicit" or "op_Explicit" or "op_CheckedExplicit" or "op_UncheckedExplicit"))
        {
            return false;
        }

        if (call.Method is not { DeclaringType: var owner })
        {
            return false;
        }

        if ((owner.Namespace == "UnityEngine"
                && owner.Name is "Vector2" or "Vector3" or "Vector4" or "Color" or "Color32" or "Vector2Int" or "Vector3Int" or "LayerMask")
            || (owner.Namespace == "System"
                && owner.Name is "Decimal" or "IntPtr" or "UIntPtr" or "Index" or "Range" or "Half" or "Int128" or "UInt128"))
        {
            return true;
        }

        // 值类型包装（如 ObscuredInt / WrappedInt / SafeFloat）与基元或值类型之间的单实参转换运算符：
        // 只做按值解码/封装；引用类型用户自定义转换（可能读堆/抛 NRE）绝不放行。
        return call.Receiver is null
            && call.Arguments.Length == 1
            && (call.Type is TypeConstraint.ManagedValue or TypeConstraint.Integer or TypeConstraint.Float or TypeConstraint.Enum)
            && (call.Type is TypeConstraint.ManagedValue || call.Arguments[0].Type is TypeConstraint.ManagedValue);
    }

    private static bool IsConversionName(string name)
    {
        var dot = name.LastIndexOf('.');
        var simple = dot < 0 ? name : name[(dot + 1)..];
        return simple is "int_convert" or "float_convert" or "abi.return_cast";
    }

    private bool Clobbers(
        SemanticStatement statement,
        SemanticExpression value,
        int localId)
    {
        if (statement is SemanticStatement.Assign
            {
                Target: SemanticExpression.Local target
            }
            && (target.Id == localId || ReadsLocal(value, target.Id)))
        {
            return true;
        }

        // 给值读的形参赋值、经 ref / out 改写值读的局部 / 形参（`t = p; p = 5; Use(t)`、`t = n; Fill(out n); Use(t)`）：越过去就读到新值。
        if (WritesRead(statement, value))
        {
            return true;
        }

        // 写堆上的字段 / 数组元素：按托管别名判会不会改到值读的位置（ManagedAliasing）——不同字段、不同元素类型、值类型里的兄弟子字段
        // 互不重叠，clang 正是凭这些把字段读排到了别的存储前面（RopeVisual：`radialSin = _radialSin; _radialCos[i] = Cos(a); radialSin[i] = …`）。
        // 同一个字段在任何两个对象上都可能是同一处：以前只在接收者相同时才挡，`t = p.x; q.x = 5; Use(t)` 会被代过去；写 `this.pos.x`
        // 也挡不住读整颗 `this.pos`。写元素里的字段（`_prev[i].z = z`）同样是写那个元素。未建模的存储可能写任何地方。
        if (statement is SemanticStatement.Assign { Target: var written and (SemanticExpression.Field or SemanticExpression.ArrayElement) }
                && ManagedAliasing.MayChange(written, value, _fieldLookup)
            || statement is SemanticStatement.StoreIntrinsic && TouchesHeap(value))
        {
            return true;
        }

        return (TouchesHeap(value) || ReadsCaptured(value)) && HasCall(statement)
            || SemanticExpressionWalk.All(value).Any(node => StructuredLocalWrites.StackRoot(node) is { } root
                && StructuredLocalWrites.HandsOut(statement, root));
    }


    /// <summary>
    /// 复合语句改不了纯值 <paramref name="value"/> 读的内存：落到它后面的路上每句都不 Clobbers 它、条件里没有调用（只读取值、按契约无副作用的库函数除外）；
    /// 走不到后面的臂（以 return / throw 结尾，不在内层循环里时以 break / continue 结尾）不用管——守卫子句 `if (n == 0) { Log(); return; }`。
    /// 内层循环的体每圈都走，整个要改不了；foreach / using / switch / try 这类带隐含调用或多出口的不认。
    /// 读本身会不会抛（空引用）不在这里管，与越过字段写、算术的那条约定相同：只保证读到的值不变。
    /// </summary>
    private bool Preserves(StructuredStatement statement, SemanticExpression value, int localId, bool inLoop)
    {
        bool Quiet(SemanticExpression condition) => !HasCall(new SemanticStatement.Expression(condition, condition.Evidence));
        // 严禁把可能抛异常的表达式（如 x.Field / arr[i] / a / b）下沉越过早退臂（return / throw）：
        // 否则原本在早退之前必抛异常的代码会被静默改变可观察语义。
        bool Arm(StructuredStatement.Block arm) =>
            (Leaves(arm, inLoop) && SemanticSubstitution.CannotThrow(value))
            || Preserves(arm, value, localId, inLoop);
        return statement switch
        {
            StructuredStatement.Semantic semantic => !Clobbers(semantic.Statement, value, localId),
            StructuredStatement.Block block => block.Statements.All(item => Preserves(item, value, localId, inLoop)),
            StructuredStatement.If branch => Quiet(branch.Condition) && Arm(branch.Then) && (branch.Else is null || Arm(branch.Else)),
            StructuredStatement.While loop => Quiet(loop.Condition) && Preserves(loop.Body, value, localId, true),
            StructuredStatement.DoWhile loop => Quiet(loop.Condition) && Preserves(loop.Body, value, localId, true),
            StructuredStatement.For loop => !Clobbers(loop.Initializer, value, localId)
                && (loop.ExtraInitializers.IsDefaultOrEmpty || loop.ExtraInitializers.All(extra => !Clobbers(extra, value, localId)))
                && !Clobbers(loop.Iterator, value, localId)
                && (loop.ExtraIterators.IsDefaultOrEmpty || loop.ExtraIterators.All(extra => !Clobbers(extra, value, localId)))
                && Quiet(loop.Condition)
                && Preserves(loop.Body, value, localId, true),
            StructuredStatement.Break or StructuredStatement.Continue => true,
            _ => false
        };
    }

    /// <summary>块走不到后面：末句是 return / throw；不在内层循环里时 break / continue 也是（跳出的是外面那层，后面那句这一圈不执行）。</summary>
    private static bool Leaves(StructuredStatement.Block block, bool inLoop) =>
        block.Statements.Length > 0
        && block.Statements[^1] switch
        {
            StructuredStatement.Semantic { Statement: SemanticStatement.Return or SemanticStatement.Throw } => true,
            StructuredStatement.Break or StructuredStatement.Continue => !inLoop,
            StructuredStatement.Block inner => Leaves(inner, inLoop),
            _ => false
        };

    /// <summary>
    /// 有副作用的值挪到它后面求值也看不出差别的语句：给一个局部赋只在寄存器上算、不会抛的值（不调用、不碰内存），
    /// 值不读这个局部，值也不经 ref / out 改写这句读的局部 / 形参；这个局部不在 try 体里赋值
    /// （<paramref name="guarded"/>：值抛出时 catch 与之后的代码看得到它赋没赋上）。
    /// </summary>
    /// <summary>
    /// 一句只给寄存器局部赋值、改不了值 <paramref name="value"/> 的语句，定义能越过它代到后面。
    /// 赋的正是被代的局部 <paramref name="localId"/> 时不行：后面读到的是这次的新值（g3 TournamentManager 排序 lambda 的
    /// <c>t = default; t = p2; return t.score.CompareTo(…)</c> 曾代成 <c>default(TournamentPlayer).score</c>，静默错码）。
    /// </summary>
    private bool IsInert(StructuredStatement statement, SemanticExpression value, int localId, IReadOnlySet<int> guarded)
    {
        if (statement is not StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var assigned }
            }
            || target.Id == localId
            || guarded.Contains(target.Id)
            || (captured is { Count: > 0 } cap && cap.Contains(target.Id))
            || !IsRegisterValue(assigned)
            || !SemanticSubstitution.CannotThrow(assigned))
        {
            return false;
        }

        // 值经 ref / out 写这个局部也得提到它：ReadsLocal 一并挡住。
        return !ReadsLocal(value, target.Id) && !WritesRead(new SemanticStatement.Expression(value, value.Evidence), assigned);
    }

    private static bool ReadsLocal(SemanticExpression expression, int localId) =>
        SemanticExpressionWalk.All(expression).Any(item =>
            item is SemanticExpression.Local local && local.Id == localId);

    /// <summary>
    /// 读内存的求值。按值存放的值类型局部 / 形参里的字段（逐层，<c>forward.y</c>）不算：那是这一帧自己的存储，与读整颗局部一样，
    /// 调用只有拿到它的地址才改得到（<see cref="StructuredLocalWrites.HandsOut"/>）。clang 把 <c>speed * forward</c> 的三路乘法排在
    /// <c>transform.position</c> 的取值之前，以前分量局部因此代不进构造。读的东西不会变的字段读（值类型临时值里取一段、按契约不变的静态字段，
    /// <c>Vector3.up.z</c>，<see cref="ManagedAliasing.ProjectedValue"/>）也不算：没有哪次写改得到它，临时值本身读不读内存另按节点算。
    /// </summary>
    private static bool TouchesHeap(SemanticExpression expression) =>
        SemanticExpressionWalk.All(expression).Any(item => item
            is SemanticExpression.ArrayElement
            or SemanticExpression.NewArray
            or SemanticExpression.Await
            || item is SemanticExpression.Field field && StructuredLocalWrites.StackRoot(field) is null && ManagedAliasing.ProjectedValue(field) is null
            || item is SemanticExpression.NewObject created && !KnownPureCalls.IsPure(created)
            || item is SemanticExpression.Call call && !KnownPureCalls.IsPure(call)
            || item is SemanticExpression.RuntimeIntrinsic { Name: var name } && name != "Default" && !SemanticSubstitution.IsSelect(name));

    /// <summary>
    /// 语句里有可能改写状态的求值：调用（按契约无副作用的库函数、只读的引擎取值、内联访问器折回的取值——二进制里只是一次字段读——除外）、
    /// 分配、lambda、await 挂起点、未建模的内建（选择、Default 除外）。
    /// </summary>
    private static bool HasCall(SemanticStatement statement) =>
        SemanticExpressionWalk.All(statement).Any(item => item
            is SemanticExpression.NewArray
            or SemanticExpression.Lambda
            or SemanticExpression.Await
            || item is SemanticExpression.NewObject created && !KnownPureCalls.IsPure(created)
            || item is SemanticExpression.Call call && !KnownPureCalls.IsPure(call) && !KnownPureCalls.IsReadOnly(call)
                && call.InlinedAccessor != InlinedAccessorKind.Getter
            || item is SemanticExpression.RuntimeIntrinsic { Name: var name } && name != "Default" && !SemanticSubstitution.IsSelect(name));

    private static bool TrySubstitute(
        StructuredStatement statement,
        int localId,
        SemanticExpression value,
        out StructuredStatement folded)
    {
        folded = statement;
        switch (statement)
        {
            case StructuredStatement.Semantic semantic:
                if (!SemanticSubstitution.TryLeftmost(
                        semantic.Statement,
                        localId,
                        value,
                        out var rewritten,
                        pureValueConstruction: true))
                {
                    return false;
                }

                folded = semantic with { Statement = rewritten };
                return true;
            case StructuredStatement.If conditional:
                if (!SemanticSubstitution.TryLeftmost(
                        conditional.Condition,
                        localId,
                        value,
                        out var condition,
                        pureValueConstruction: true))
                {
                    return false;
                }

                folded = conditional with { Condition = condition };
                return true;
            case StructuredStatement.Switch selection:
                if (!SemanticSubstitution.TryLeftmost(
                        selection.Selector,
                        localId,
                        value,
                        out var selector,
                        pureValueConstruction: true))
                {
                    return false;
                }

                folded = selection with { Selector = selector };
                return true;
            case StructuredStatement.For loop:
                if (!SemanticSubstitution.TryLeftmost(
                        loop.Initializer,
                        localId,
                        value,
                        out var initializer,
                        pureValueConstruction: true)
                    || initializer is not SemanticStatement.Assign start)
                {
                    return false;
                }

                folded = loop with { Initializer = start };
                return true;
            // foreach 的集合、using 的初值都只在进入时求值一次，与 for 的初值同理（源码 `foreach (var g in GetChildren())`）。
            case StructuredStatement.ForEach loop:
                if (!SemanticSubstitution.TryLeftmost(loop.Collection, localId, value, out var collection, pureValueConstruction: true))
                {
                    return false;
                }

                folded = loop with { Collection = collection };
                return true;
            case StructuredStatement.Using scoped:
                if (!SemanticSubstitution.TryLeftmost(scoped.Initializer, localId, value, out var resource, pureValueConstruction: true))
                {
                    return false;
                }

                folded = scoped with { Initializer = resource };
                return true;
            default:
                return false;
        }
    }

    private static void CountBlock(
        StructuredStatement.Block block,
        Dictionary<int, int> uses)
    {
        foreach (var statement in block.Statements)
        {
            CountStatement(statement, uses);
        }
    }

    private static void CountStatement(
        StructuredStatement statement,
        Dictionary<int, int> uses)
    {
        switch (statement)
        {
            case StructuredStatement.Semantic semantic:
                SemanticSubstitution.CountUses(semantic.Statement, uses);
                break;
            case StructuredStatement.Block block:
                CountBlock(block, uses);
                break;
            case StructuredStatement.If conditional:
                SemanticSubstitution.CountUses(conditional.Condition, uses);
                CountBlock(conditional.Then, uses);
                if (conditional.Else is { } alternative)
                {
                    CountBlock(alternative, uses);
                }

                break;
            case StructuredStatement.While loop:
                SemanticSubstitution.CountUses(loop.Condition, uses);
                CountBlock(loop.Body, uses);
                break;
            case StructuredStatement.DoWhile loop:
                SemanticSubstitution.CountUses(loop.Condition, uses);
                CountBlock(loop.Body, uses);
                break;
            case StructuredStatement.For loop:
                SemanticSubstitution.CountUses(loop.Initializer, uses);
                if (!loop.ExtraInitializers.IsDefaultOrEmpty)
                {
                    foreach (var extra in loop.ExtraInitializers)
                    {
                        SemanticSubstitution.CountUses(extra, uses);
                    }
                }

                SemanticSubstitution.CountUses(loop.Condition, uses);
                SemanticSubstitution.CountUses(loop.Iterator, uses);
                if (!loop.ExtraIterators.IsDefaultOrEmpty)
                {
                    foreach (var extra in loop.ExtraIterators)
                    {
                        SemanticSubstitution.CountUses(extra, uses);
                    }
                }

                CountBlock(loop.Body, uses);
                break;
            // foreach 的集合、using 的初值也是读（循环变量 / 资源局部由语句自己定义，不算）。漏数了会把
            // `list2 = GetChildren(); list.AddRange(list2); foreach (var g in list2)` 当成只用一次代进 AddRange。
            case StructuredStatement.ForEach loop:
                SemanticSubstitution.CountUses(loop.Collection, uses);
                CountBlock(loop.Body, uses);
                break;
            case StructuredStatement.Using scoped:
                SemanticSubstitution.CountUses(scoped.Initializer, uses);
                CountBlock(scoped.Body, uses);
                break;
            case StructuredStatement.Switch selection:
                SemanticSubstitution.CountUses(selection.Selector, uses);
                foreach (var item in selection.Cases)
                {
                    foreach (var match in item.Matches)
                    {
                        SemanticSubstitution.CountUses(match, uses);
                    }

                    CountBlock(item.Body, uses);
                }

                CountBlock(selection.Default, uses);
                break;
            case StructuredStatement.Try guarded:
                CountBlock(guarded.Body, uses);
                if (!guarded.Catches.IsDefaultOrEmpty)
                {
                    foreach (var clause in guarded.Catches)
                    {
                        if (clause.Filter is { } filter)
                        {
                            SemanticSubstitution.CountUses(filter, uses);
                        }

                        CountBlock(clause.Body, uses);
                    }

                    if (guarded.EffectiveFinally is { } fin)
                    {
                        CountBlock(fin, uses);
                    }
                }
                else
                {
                    CountBlock(guarded.Handler, uses);
                    if (guarded.Finally is { } extraFin && !ReferenceEquals(extraFin, guarded.Handler))
                    {
                        CountBlock(extraFin, uses);
                    }
                }

                break;
        }
    }

    private static HashSet<int> CollectWrittenParameters(StructuredStatement.Block body)
    {
        var written = new HashSet<int>();
        foreach (var statement in StructuredStatements(body))
        {
            foreach (var semantic in Assignments(statement))
            {
                foreach (var param in SemanticExpressionWalk.All(semantic).OfType<SemanticExpression.Parameter>())
                {
                    if (WritesParameter(semantic, param.Index))
                    {
                        written.Add(param.Index);
                    }
                }
            }
        }

        return written;
    }

    private ImmutableHashSet<int> AddDereferencedParameters(
        ImmutableHashSet<int> nonNull,
        StructuredStatement statement)
    {
        switch (statement)
        {
            case StructuredStatement.Semantic { Statement: SemanticStatement.Assign assign }:
                return AddDereferencedParametersInExpr(AddDereferencedParametersInExpr(nonNull, assign.Target), assign.Value);
            case StructuredStatement.Semantic { Statement: SemanticStatement.Expression expr }:
                return AddDereferencedParametersInExpr(nonNull, expr.Value);
            case StructuredStatement.Semantic { Statement: SemanticStatement.Return { Value: { } val } }:
                return AddDereferencedParametersInExpr(nonNull, val);
            case StructuredStatement.Semantic { Statement: SemanticStatement.Throw thrown }:
                return AddDereferencedParametersInExpr(nonNull, thrown.Value);
            case StructuredStatement.If conditional:
                return AddDereferencedParametersInExpr(nonNull, conditional.Condition);
            case StructuredStatement.Switch selection:
                nonNull = AddDereferencedParametersInExpr(nonNull, selection.Selector);
                foreach (var item in selection.Cases)
                {
                    foreach (var match in item.Matches)
                    {
                        nonNull = AddDereferencedParametersInExpr(nonNull, match);
                    }
                }

                return nonNull;
            case StructuredStatement.While loop:
                return AddDereferencedParametersInExpr(nonNull, loop.Condition);
            case StructuredStatement.DoWhile loop:
                return AddDereferencedParametersInExpr(nonNull, loop.Condition);
            case StructuredStatement.For loop:
                nonNull = AddDereferencedParametersInExpr(AddDereferencedParametersInExpr(nonNull, loop.Initializer.Target), loop.Initializer.Value);
                if (!loop.ExtraInitializers.IsDefaultOrEmpty)
                {
                    foreach (var extra in loop.ExtraInitializers)
                    {
                        nonNull = AddDereferencedParametersInExpr(AddDereferencedParametersInExpr(nonNull, extra.Target), extra.Value);
                    }
                }

                return AddDereferencedParametersInExpr(nonNull, loop.Condition);
            case StructuredStatement.ForEach loop:
                return AddDereferencedParametersInExpr(nonNull, loop.Collection);
            case StructuredStatement.Using scope:
                return AddDereferencedParametersInExpr(nonNull, scope.Initializer);
            case StructuredStatement.GotoCase { CaseValue: { } caseValue }:
                return AddDereferencedParametersInExpr(nonNull, caseValue);
            default:
                return nonNull;
        }
    }

    private ImmutableHashSet<int> AddDereferencedParametersInExpr(
        ImmutableHashSet<int> nonNull,
        SemanticExpression expression)
    {
        switch (expression)
        {
            case SemanticExpression.Field { IsStatic: false, Receiver: { } receiver }:
                if (receiver is SemanticExpression.Parameter p
                    && p.Index >= 0
                    && !_writtenParameters.Contains(p.Index))
                {
                    nonNull = nonNull.Add(p.Index);
                }

                return AddDereferencedParametersInExpr(nonNull, receiver);
            case SemanticExpression.Call call:
                if (call.Receiver is { } callRecv)
                {
                    if (callRecv is SemanticExpression.Parameter cp
                        && cp.Index >= 0
                        && cp.Type is TypeConstraint.ManagedReference
                        && !_writtenParameters.Contains(cp.Index))
                    {
                        nonNull = nonNull.Add(cp.Index);
                    }

                    nonNull = AddDereferencedParametersInExpr(nonNull, callRecv);
                }

                foreach (var arg in call.Arguments)
                {
                    nonNull = AddDereferencedParametersInExpr(nonNull, arg);
                }

                return nonNull;
            case SemanticExpression.Binary { Operator: "&&" or "||" or "??" } shortCircuit:
                return AddDereferencedParametersInExpr(nonNull, shortCircuit.Left);
            case SemanticExpression.Binary binary:
                return AddDereferencedParametersInExpr(AddDereferencedParametersInExpr(nonNull, binary.Left), binary.Right);
            case SemanticExpression.Unary unary:
                return AddDereferencedParametersInExpr(nonNull, unary.Operand);
            case SemanticExpression.RuntimeIntrinsic select when SemanticSubstitution.IsSelect(select.Name) && select.Arguments.Length == 3:
                return AddDereferencedParametersInExpr(nonNull, select.Arguments[0]);
            case SemanticExpression.RuntimeIntrinsic intrinsic:
                foreach (var arg in intrinsic.Arguments)
                {
                    nonNull = AddDereferencedParametersInExpr(nonNull, arg);
                }

                return nonNull;
            case SemanticExpression.NewObject created:
                foreach (var arg in created.Arguments)
                {
                    nonNull = AddDereferencedParametersInExpr(nonNull, arg);
                }

                return nonNull;
            case SemanticExpression.ArrayElement element:
                if (element.Array is SemanticExpression.Parameter arrParam
                    && arrParam.Index >= 0
                    && !_writtenParameters.Contains(arrParam.Index))
                {
                    nonNull = nonNull.Add(arrParam.Index);
                }

                nonNull = AddDereferencedParametersInExpr(nonNull, element.Array);
                nonNull = AddDereferencedParametersInExpr(nonNull, element.Index);
                if (element.Second is { } second)
                {
                    nonNull = AddDereferencedParametersInExpr(nonNull, second);
                }

                if (!element.ExtraIndices.IsDefaultOrEmpty)
                {
                    foreach (var extra in element.ExtraIndices)
                    {
                        nonNull = AddDereferencedParametersInExpr(nonNull, extra);
                    }
                }

                return nonNull;
            case SemanticExpression.Dereference deref:
                return AddDereferencedParametersInExpr(nonNull, deref.Pointer);
            case SemanticExpression.NewArray array:
                nonNull = AddDereferencedParametersInExpr(nonNull, array.Length);
                if (!array.ExtraLengths.IsDefaultOrEmpty)
                {
                    foreach (var extra in array.ExtraLengths)
                    {
                        nonNull = AddDereferencedParametersInExpr(nonNull, extra);
                    }
                }

                if (!array.Elements.IsDefaultOrEmpty)
                {
                    foreach (var elem in array.Elements)
                    {
                        nonNull = AddDereferencedParametersInExpr(nonNull, elem);
                    }
                }

                return nonNull;
            default:
                return nonNull;
        }
    }

    private bool TryAbsorbTrailingStoreIntoTry(
        StructuredStatement.Try guarded,
        StructuredStatement next,
        UseCounts uses,
        ImmutableHashSet<int> nonNullParameters,
        out StructuredStatement.Try absorbed)
    {
        absorbed = guarded;
        if (guarded.IsFinally
            || guarded.Finally is not null
            || guarded.Body.Statements.IsDefaultOrEmpty
            || guarded.Body.Statements[^1] is not StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Assign { Target: SemanticExpression.Local tmp }
            }
            || uses.GetValueOrDefault(tmp.Id) != 1
            || next is not StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Assign { Target: var target, Value: SemanticExpression.Local rhs }
            }
            || rhs.Id != tmp.Id)
        {
            return false;
        }

        var tryNonNull = BodyNonNullParameters(guarded.Body, nonNullParameters);
        if (!IsPlainStoreTarget(target, tryNonNull))
        {
            return false;
        }

        var catches = guarded.AllCatches().ToList();
        if (catches.Count == 0
            || !catches.All(clause => AlwaysExits(clause.Body))
            || catches.Any(clause => UsesLocal(clause.Body, tmp.Id) || (clause.Filter is { } f && SemanticExpressionWalk.All(f).Any(n => n is SemanticExpression.Local l && l.Id == tmp.Id))))
        {
            return false;
        }

        var extendedBody = RewriteBlock(
            StructuredStatementFactory.Block(guarded.Body.Statements.Add(next)),
            uses,
            nonNullParameters,
            childrenAlreadyRewritten: true);
        absorbed = guarded with { Body = extendedBody };
        return true;
    }

    private static bool AlwaysExits(StructuredStatement.Block block)
    {
        foreach (var statement in block.Statements)
        {
            switch (statement)
            {
                case StructuredStatement.Semantic { Statement: SemanticStatement.Return or SemanticStatement.Throw }:
                case StructuredStatement.Break:
                case StructuredStatement.Continue:
                case StructuredStatement.Goto:
                case StructuredStatement.GotoCase:
                    return true;
                case StructuredStatement.Block inner when AlwaysExits(inner):
                    return true;
                case StructuredStatement.If { Else: { } otherwise } conditional
                    when AlwaysExits(conditional.Then) && AlwaysExits(otherwise):
                    return true;
            }
        }

        return false;
    }

    private bool IsPlainStoreTarget(SemanticExpression target, ImmutableHashSet<int> nonNullParameters) =>
        target switch
        {
            SemanticExpression.Local { Type: not TypeConstraint.ManagedByRef } => true,
            SemanticExpression.Field { IsStatic: false, Receiver: { } receiver } => IsPlainStoreReceiver(receiver, nonNullParameters),
            _ => false
        };

    private bool IsPlainStoreReceiver(SemanticExpression receiver, ImmutableHashSet<int> nonNullParameters) =>
        receiver switch
        {
            SemanticExpression.Parameter { Index: -1 } => true,
            SemanticExpression.Parameter { Index: >= 0 } p =>
                nonNullParameters.Contains(p.Index) && !_writtenParameters.Contains(p.Index),
            SemanticExpression.Local { Type: TypeConstraint.ManagedValue } => true,
            SemanticExpression.Field { IsStatic: false, Receiver: { Type: TypeConstraint.ManagedValue } inner } =>
                IsPlainStoreReceiver(inner, nonNullParameters),
            _ => false
        };

    private ImmutableHashSet<int> BodyNonNullParameters(
        StructuredStatement.Block body,
        ImmutableHashSet<int> seed)
    {
        var known = seed;
        foreach (var statement in body.Statements)
        {
            if (statement is not StructuredStatement.Semantic)
            {
                break;
            }

            known = AddDereferencedParameters(known, statement);
        }

        return known;
    }

    private bool CanSafelySinkIntoTry(SemanticExpression value, ImmutableHashSet<int> nonNullParameters) =>
        SemanticSubstitution.CannotThrow(value)
        || value is SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.Parameter p }
            && (p.Index == -1 || (p.Index >= 0 && nonNullParameters.Contains(p.Index) && !_writtenParameters.Contains(p.Index)));

    private sealed class StmtNode(int position, StructuredStatement statement, ImmutableHashSet<int> nonNullParameters)
    {
        public int Position { get; } = position;
        public StructuredStatement Statement { get; set; } = statement;
        public ImmutableHashSet<int> NonNullParameters { get; } = nonNullParameters;
        public StmtNode? Prev { get; set; }
        public StmtNode? Next { get; set; }

        public int[] UsedLocals { get; set; } = [];
        public int[] MentionedLocals { get; set; } = [];
        public int[] WrittenLocals { get; set; } = [];
        public int[] HandOutLocals { get; set; } = [];
        public int[] MentionedParams { get; set; } = [];
        public int[] WrittenParams { get; set; } = [];
        public int[] HandOutParams { get; set; } = [];
        public int? TargetLocalId { get; set; }
        public (string LeafType, string FieldName)? StaticFieldWriteKey { get; set; }
        public (string LeafType, Model.FieldKey Field)? InstanceFieldWriteKey { get; set; }
        public int? ElementWriteBucket { get; set; }
        public bool IsNonBaseInert { get; set; }
        public bool IsCompound { get; set; }
        public bool IsAlwaysBlockingCompound { get; set; }
        public bool IsUnsupportedPreservesCompound { get; set; }
        public bool IsStoreIntrinsic { get; set; }
        public bool HasSemanticCall { get; set; }
        public bool IsOpaqueHeapWrite { get; set; }
        public bool IsAnyHeapWrite { get; set; }
        public SemanticExpression? HeapWriteTarget { get; set; }
    }

    /// <summary>
    /// 块内语句的双向链表与基于位置（<see cref="SortedSet{T}"/>）的读写/别名索引，
    /// 使 5,000+ 句大型 <c>.cctor</c>/<c>.ctor</c> 块的单用前向内联在 <c>O(S log S)</c> 时间内完成。
    /// </summary>
    private sealed class BlockIndex(
        ExpressionInliningPass owner,
        IReadOnlySet<int> guarded,
        int capacity)
    {
        private static readonly SemanticExpression OpaqueWriteProbe =
            new SemanticExpression.Field(
                new Model.FieldKey(new Model.TypeKey("System.Private.CoreLib", "System", "Int32"), "m_value"),
                new SemanticExpression.Dereference(
                    new SemanticExpression.Constant(0L, new TypeConstraint.Integer(64, Signedness.Unsigned, Evidence.EvidenceSet.Empty), Evidence.EvidenceSet.Empty),
                    new TypeConstraint.ManagedValue(new Model.TypeKey("System.Private.CoreLib", "System", "Int32"), Evidence.EvidenceSet.Empty),
                    Evidence.EvidenceSet.Empty),
                IsStatic: false,
                new TypeConstraint.Integer(32, Signedness.Signed, Evidence.EvidenceSet.Empty),
                Evidence.EvidenceSet.Empty);

        private static readonly SemanticExpression UnrelatedStaticFieldProbe =
            new SemanticExpression.Field(
                new Model.FieldKey(new Model.TypeKey("__khymics_probe__", "__khymics_probe__", "__Sentinel__"), "__f__"),
                null,
                IsStatic: true,
                new TypeConstraint.Integer(32, Signedness.Signed, Evidence.EvidenceSet.Empty),
                Evidence.EvidenceSet.Empty);

        private readonly List<StmtNode?> _byPosition = new(capacity);
        private readonly Dictionary<int, int> _scratchUses = [];
        private readonly Dictionary<int, SortedSet<int>> _localUses = [];
        private readonly Dictionary<int, SortedSet<int>> _localMentions = [];
        private readonly Dictionary<int, SortedSet<int>> _localAssignTargets = [];
        private readonly Dictionary<int, SortedSet<int>> _semanticLocalWrites = [];
        private readonly Dictionary<int, SortedSet<int>> _semanticLocalHandOuts = [];
        private readonly Dictionary<int, SortedSet<int>> _paramMentions = [];
        private readonly Dictionary<int, SortedSet<int>> _semanticParamWrites = [];
        private readonly Dictionary<int, SortedSet<int>> _semanticParamHandOuts = [];
        private readonly Dictionary<(string LeafType, string FieldName), SortedSet<int>> _staticFieldWrites = [];
        private readonly Dictionary<(string LeafType, string FieldName), SortedSet<int>> _instanceFieldByNameWrites = [];
        private readonly Dictionary<string, SortedSet<int>> _instanceFieldByTypeWrites = [];
        private readonly Dictionary<string, Dictionary<string, Model.FieldKey>> _writtenFieldsPerType = [];
        private readonly Dictionary<string, TypeFieldLayoutCache> _typeLayoutCache = [];
        private readonly Dictionary<int, SortedSet<int>> _elementWritesByBucket = [];
        private readonly SortedSet<int> _nonBaseInertPositions = [];
        private readonly SortedSet<int> _compoundPositions = [];
        private readonly SortedSet<int> _alwaysBlockingCompoundPositions = [];
        private readonly SortedSet<int> _unsupportedPreservesCompoundPositions = [];
        private readonly SortedSet<int> _storeIntrinsicPositions = [];
        private readonly SortedSet<int> _semanticCallPositions = [];
        private readonly SortedSet<int> _opaqueHeapWritePositions = [];
        private readonly SortedSet<int> _anyHeapWritePositions = [];
        private int _activeCount;

        public StmtNode? Head { get; private set; }
        public StmtNode? Tail { get; private set; }

        public void Append(StructuredStatement statement, ImmutableHashSet<int> nonNullParameters)
        {
            var pos = _byPosition.Count;
            var node = new StmtNode(pos, statement, nonNullParameters);
            _byPosition.Add(node);
            if (Tail is null)
            {
                Head = Tail = node;
            }
            else
            {
                Tail.Next = node;
                node.Prev = Tail;
                Tail = node;
            }

            _activeCount++;
            IndexNode(node);
        }

        public void Replace(StmtNode node, StructuredStatement newStatement)
        {
            UnindexNode(node);
            node.Statement = newStatement;
            IndexNode(node);
        }

        public void Remove(StmtNode node)
        {
            UnindexNode(node);
            _byPosition[node.Position] = null;
            if (node.Prev is { } prev)
            {
                prev.Next = node.Next;
            }
            else
            {
                Head = node.Next;
            }

            if (node.Next is { } next)
            {
                next.Prev = node.Prev;
            }
            else
            {
                Tail = node.Prev;
            }

            node.Prev = null;
            node.Next = null;
            _activeCount--;
        }

        public List<StructuredStatement> ToList()
        {
            var result = new List<StructuredStatement>(_activeCount);
            for (var cur = Head; cur is not null; cur = cur.Next)
            {
                result.Add(cur.Statement);
            }

            return result;
        }

        public StmtNode? FirstUseAfter(int localId, int position)
        {
            if (!_localUses.TryGetValue(localId, out var set) || set.Count == 0 || set.Max <= position)
            {
                return null;
            }

            var view = set.GetViewBetween(position + 1, set.Max);
            return view.Count == 0 ? null : _byPosition[view.Min];
        }

        public StmtNode? ReachingBefore(StmtNode endNode, int localId)
        {
            if (!_localMentions.TryGetValue(localId, out var set) || set.Count == 0 || set.Min >= endNode.Position)
            {
                return null;
            }

            var view = set.GetViewBetween(set.Min, endNode.Position - 1);
            if (view.Count == 0)
            {
                return null;
            }

            var defPos = view.Max;
            if (_byPosition[defPos] is not { } defNode
                || defNode.Statement is not StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var targetId }, Value: var value }
                }
                || targetId != localId)
            {
                return null;
            }

            if (defPos + 1 <= endNode.Position - 1
                && !AllInertBetween(defPos + 1, endNode.Position - 1, value, localId))
            {
                return null;
            }

            return defNode;
        }

        public bool AllInertBetween(int lo, int hi, SemanticExpression value, int localId)
        {
            if (lo > hi)
            {
                return true;
            }

            if (HasAny(_nonBaseInertPositions, lo, hi)
                || HasInMap(_localAssignTargets, localId, lo, hi))
            {
                return false;
            }

            SemanticStatement.Expression? asExprStmt = null;
            foreach (var node in SemanticExpressionWalk.All(value))
            {
                switch (node)
                {
                    case SemanticExpression.Local readLocal:
                        if (HasInMap(_localAssignTargets, readLocal.Id, lo, hi))
                        {
                            return false;
                        }

                        asExprStmt ??= new SemanticStatement.Expression(value, value.Evidence);
                        if (StructuredLocalWrites.Writes(asExprStmt, readLocal.Id)
                            && HasInMap(_localUses, readLocal.Id, lo, hi))
                        {
                            return false;
                        }

                        break;

                    case SemanticExpression.Parameter readParam:
                        asExprStmt ??= new SemanticStatement.Expression(value, value.Evidence);
                        if (WritesParameter(asExprStmt, readParam.Index)
                            && HasInMap(_paramMentions, readParam.Index, lo, hi))
                        {
                            return false;
                        }

                        break;
                }
            }

            return true;
        }

        public bool NoSemanticClobberBetween(int lo, int hi, SemanticExpression value, int localId)
        {
            if (lo > hi)
            {
                return true;
            }

            if (HasInMap(_semanticLocalWrites, localId, lo, hi)
                || HasInMap(_localAssignTargets, localId, lo, hi))
            {
                return false;
            }

            var touchesHeap = TouchesHeap(value);
            var readsCaptured = owner.ReadsCaptured(value);
            if (touchesHeap && HasAny(_storeIntrinsicPositions, lo, hi))
            {
                return false;
            }

            if ((touchesHeap || readsCaptured) && HasAny(_semanticCallPositions, lo, hi))
            {
                return false;
            }

            foreach (var node in SemanticExpressionWalk.All(value))
            {
                switch (node)
                {
                    case SemanticExpression.Local readLocal:
                        if (HasInMap(_semanticLocalWrites, readLocal.Id, lo, hi)
                            || HasInMap(_localAssignTargets, readLocal.Id, lo, hi))
                        {
                            return false;
                        }

                        break;

                    case SemanticExpression.Parameter readParam:
                        if (HasInMap(_semanticParamWrites, readParam.Index, lo, hi))
                        {
                            return false;
                        }

                        break;
                }

                if (StructuredLocalWrites.StackRoot(node) is { } stackRoot)
                {
                    switch (stackRoot)
                    {
                        case SemanticExpression.Local rootLocal when HasInMap(_semanticLocalHandOuts, rootLocal.Id, lo, hi):
                        case SemanticExpression.Parameter rootParam when HasInMap(_semanticParamHandOuts, rootParam.Index, lo, hi):
                            return false;
                    }
                }
            }

            if (!HasAny(_anyHeapWritePositions, lo, hi)
                || !ManagedAliasing.MayChange(OpaqueWriteProbe, value, owner._fieldLookup))
            {
                return true;
            }

            if (HasAny(_opaqueHeapWritePositions, lo, hi)
                || ManagedAliasing.MayChange(UnrelatedStaticFieldProbe, value, owner._fieldLookup))
            {
                return false;
            }

            foreach (var node in SemanticExpressionWalk.All(value))
            {
                switch (node)
                {
                    case SemanticExpression.Field { IsStatic: true } sf:
                        if (AnyAliasingCandidate(_staticFieldWrites, (LeafTypeName(sf.Key.DeclaringType), sf.Key.Name), lo, hi, value))
                        {
                            return false;
                        }

                        break;

                    case SemanticExpression.Field { IsStatic: false } instField:
                        if (AnyAliasingInstanceField(instField.Key, lo, hi, value))
                        {
                            return false;
                        }

                        break;

                    case SemanticExpression.ArrayElement elem:
                        if (AnyAliasingElement(elem.Type, lo, hi, value))
                        {
                            return false;
                        }

                        break;

                    case SemanticExpression.Call { InlinedField: { } inlined }:
                        if (AnyAliasingInstanceField(inlined, lo, hi, value))
                        {
                            return false;
                        }

                        break;

                    case SemanticExpression.Call { Method: { DeclaringType: { Namespace: "System.Collections.Generic", Name: "List`1" } list, Name: var acc } } call
                        when Model.TypeKey.IsCoreLibAssembly(list.Assembly) && KnownPureCalls.ReadsManagedMemory(call):
                        if (AnyAliasingInstanceField(new Model.FieldKey(list, "_size"), lo, hi, value))
                        {
                            return false;
                        }

                        if (acc == "get_Item"
                            && (AnyAliasingInstanceField(new Model.FieldKey(list, "_items"), lo, hi, value)
                                || AnyAliasingElement(call.Type, lo, hi, value)))
                        {
                            return false;
                        }

                        break;
                }
            }

            return true;
        }

        public bool HasCompoundBetween(int lo, int hi) =>
            lo <= hi && HasAny(_compoundPositions, lo, hi);

        public bool CompoundStatementsPreserveBetween(int lo, int hi, SemanticExpression value, int localId)
        {
            if (lo > hi || !HasAny(_compoundPositions, lo, hi))
            {
                return true;
            }

            if (HasAny(_alwaysBlockingCompoundPositions, lo, hi))
            {
                return false;
            }

            var isRegister = IsRegisterValue(value);
            if (!isRegister && HasAny(_unsupportedPreservesCompoundPositions, lo, hi))
            {
                return false;
            }

            foreach (var pos in _compoundPositions.GetViewBetween(lo, hi))
            {
                var comp = _byPosition[pos]!.Statement;
                if (owner.Touches(comp, value, localId)
                    || (!isRegister && !owner.Preserves(comp, value, localId, false)))
                {
                    return false;
                }
            }

            return true;
        }

        private bool AnyAliasingCandidate<TKey>(
            Dictionary<TKey, SortedSet<int>> map,
            TKey key,
            int lo,
            int hi,
            SemanticExpression value)
            where TKey : notnull
        {
            if (!map.TryGetValue(key, out var set) || !HasAny(set, lo, hi))
            {
                return false;
            }

            foreach (var pos in set.GetViewBetween(lo, hi))
            {
                if (_byPosition[pos]?.HeapWriteTarget is { } written
                    && ManagedAliasing.MayChange(written, value, owner._fieldLookup))
                {
                    return true;
                }
            }

            return false;
        }

        private bool AnyAliasingInstanceField(Model.FieldKey readField, int lo, int hi, SemanticExpression value)
        {
            var leaf = LeafTypeName(readField.DeclaringType);
            if (!_instanceFieldByTypeWrites.TryGetValue(leaf, out var typeSet) || !HasAny(typeSet, lo, hi))
            {
                return false;
            }

            if (AnyAliasingCandidate(_instanceFieldByNameWrites, (leaf, readField.Name), lo, hi, value))
            {
                return true;
            }

            if (owner._fieldLookup is not { } lookup)
            {
                return false;
            }

            if (!MayHaveExplicitSiblingOverlap(leaf, readField, lookup))
            {
                return false;
            }

            foreach (var pos in typeSet.GetViewBetween(lo, hi))
            {
                if (_byPosition[pos]?.HeapWriteTarget is { } written
                    && ManagedAliasing.MayChange(written, value, lookup))
                {
                    return true;
                }
            }

            return false;
        }

        private bool MayHaveExplicitSiblingOverlap(string leaf, Model.FieldKey readField, IInstanceFieldLookup lookup)
        {
            if (!_writtenFieldsPerType.TryGetValue(leaf, out var writtenFields) || writtenFields.Count == 0)
            {
                return false;
            }

            if (writtenFields.Count <= 6)
            {
                foreach (var (name, candidate) in writtenFields)
                {
                    if (name != readField.Name
                        && Model.TypeKey.SameDefinition(candidate.DeclaringType, readField.DeclaringType)
                        && SemanticValueStability.FieldsOverlapExplicitly(candidate, readField, lookup, readField.DeclaringType))
                    {
                        return true;
                    }
                }

                return false;
            }

            if (!_typeLayoutCache.TryGetValue(leaf, out var layout) || layout.FieldCount != writtenFields.Count)
            {
                layout = BuildTypeLayoutCache(writtenFields, lookup);
                _typeLayoutCache[leaf] = layout;
            }

            if (layout.HasOverlappingOrUnknownOffsets)
            {
                return true;
            }

            if (lookup.InstanceFieldOffset(readField) is not { } readOffset)
            {
                return true;
            }

            var idx = Array.BinarySearch(layout.Offsets, readOffset);
            if (idx < 0)
            {
                idx = ~idx;
            }

            if (idx > 0)
            {
                var prev = layout.Fields[idx - 1];
                if (prev.Name != readField.Name
                    && SemanticValueStability.FieldsOverlapExplicitly(prev, readField, lookup, readField.DeclaringType))
                {
                    return true;
                }
            }

            if (idx < layout.Fields.Length)
            {
                var cur = layout.Fields[idx];
                if (cur.Name != readField.Name
                    && SemanticValueStability.FieldsOverlapExplicitly(cur, readField, lookup, readField.DeclaringType))
                {
                    return true;
                }
            }

            return false;
        }

        private static TypeFieldLayoutCache BuildTypeLayoutCache(
            Dictionary<string, Model.FieldKey> writtenFields,
            IInstanceFieldLookup lookup)
        {
            var items = new List<(long Offset, Model.FieldKey Field)>(writtenFields.Count);
            Model.TypeKey? firstType = null;
            foreach (var (_, fk) in writtenFields)
            {
                if (firstType is { } seen && !Model.TypeKey.SameDefinition(seen, fk.DeclaringType))
                {
                    return new TypeFieldLayoutCache(writtenFields.Count, true, [], []);
                }

                firstType ??= fk.DeclaringType;
                if (lookup.InstanceFieldOffset(fk) is not { } off)
                {
                    return new TypeFieldLayoutCache(writtenFields.Count, true, [], []);
                }

                items.Add((off, fk));
            }

            items.Sort((a, b) => a.Offset.CompareTo(b.Offset));
            for (var i = 0; i + 1 < items.Count; i++)
            {
                if (items[i].Offset == items[i + 1].Offset
                    || SemanticValueStability.FieldsOverlapExplicitly(items[i].Field, items[i + 1].Field, lookup, items[i].Field.DeclaringType))
                {
                    return new TypeFieldLayoutCache(writtenFields.Count, true, [], []);
                }
            }

            return new TypeFieldLayoutCache(
                writtenFields.Count,
                false,
                [.. items.Select(x => x.Offset)],
                [.. items.Select(x => x.Field)]);
        }

        private bool AnyAliasingElement(TypeConstraint readElemType, int lo, int hi, SemanticExpression value)
        {
            var readBucket = ElementBucket(readElemType);
            if (readBucket == 0)
            {
                foreach (var (_, set) in _elementWritesByBucket)
                {
                    if (AnyElementInSet(set, lo, hi, value))
                    {
                        return true;
                    }
                }

                return false;
            }

            if (_elementWritesByBucket.TryGetValue(0, out var wildcardSet) && AnyElementInSet(wildcardSet, lo, hi, value))
            {
                return true;
            }

            if (_elementWritesByBucket.TryGetValue(readBucket, out var sameBucket) && AnyElementInSet(sameBucket, lo, hi, value))
            {
                return true;
            }

            // ManagedValue (bucket 7) may be an enum aliasing Integer (buckets 1..4) in ManagedAliasing.ElementsMayAlias.
            if (readBucket is >= 1 and <= 4)
            {
                if (_elementWritesByBucket.TryGetValue(7, out var valSet) && AnyElementInSet(valSet, lo, hi, value))
                {
                    return true;
                }
            }
            else if (readBucket == 7)
            {
                for (var intBucket = 1; intBucket <= 4; intBucket++)
                {
                    if (_elementWritesByBucket.TryGetValue(intBucket, out var intSet) && AnyElementInSet(intSet, lo, hi, value))
                    {
                        return true;
                    }
                }
            }

            return false;
        }

        private bool AnyElementInSet(SortedSet<int> set, int lo, int hi, SemanticExpression value)
        {
            if (!HasAny(set, lo, hi))
            {
                return false;
            }

            foreach (var pos in set.GetViewBetween(lo, hi))
            {
                if (_byPosition[pos]?.HeapWriteTarget is { } written
                    && ManagedAliasing.MayChange(written, value, owner._fieldLookup))
                {
                    return true;
                }
            }

            return false;
        }

        private void IndexNode(StmtNode node)
        {
            var pos = node.Position;
            var stmt = node.Statement;

            _scratchUses.Clear();
            CountStatement(stmt, _scratchUses);
            if (_scratchUses.Count > 0)
            {
                var used = new List<int>(_scratchUses.Count);
                foreach (var (id, count) in _scratchUses)
                {
                    if (count > 0)
                    {
                        used.Add(id);
                        AddToMap(_localUses, id, pos);
                    }
                }

                node.UsedLocals = [.. used];
            }
            else
            {
                node.UsedLocals = [];
            }

            var mentionedLocals = new Dictionary<int, SemanticExpression.Local>();
            var mentionedParams = new Dictionary<int, SemanticExpression.Parameter>();
            foreach (var expr in StructuredExpressionWalk.All(stmt))
            {
                switch (expr)
                {
                    case SemanticExpression.Local loc:
                        mentionedLocals.TryAdd(loc.Id, loc);
                        break;
                    case SemanticExpression.Parameter param:
                        mentionedParams.TryAdd(param.Index, param);
                        break;
                }
            }

            if (mentionedLocals.Count > 0)
            {
                node.MentionedLocals = [.. mentionedLocals.Keys];
                foreach (var id in node.MentionedLocals)
                {
                    AddToMap(_localMentions, id, pos);
                }
            }
            else
            {
                node.MentionedLocals = [];
            }

            if (mentionedParams.Count > 0)
            {
                node.MentionedParams = [.. mentionedParams.Keys];
                foreach (var pIdx in node.MentionedParams)
                {
                    AddToMap(_paramMentions, pIdx, pos);
                }
            }
            else
            {
                node.MentionedParams = [];
            }

            node.TargetLocalId = null;
            node.WrittenLocals = [];
            node.HandOutLocals = [];
            node.WrittenParams = [];
            node.HandOutParams = [];
            node.StaticFieldWriteKey = null;
            node.InstanceFieldWriteKey = null;
            node.ElementWriteBucket = null;
            node.HeapWriteTarget = null;
            node.IsStoreIntrinsic = false;
            node.HasSemanticCall = false;
            node.IsOpaqueHeapWrite = false;
            node.IsAnyHeapWrite = false;
            node.IsCompound = false;
            node.IsAlwaysBlockingCompound = false;
            node.IsUnsupportedPreservesCompound = false;

            var isBaseInert = stmt is StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign { Target: SemanticExpression.Local inertTarget, Value: var inertVal }
                }
                && !guarded.Contains(inertTarget.Id)
                && !(owner.captured is { Count: > 0 } cap && cap.Contains(inertTarget.Id))
                && IsRegisterValue(inertVal)
                && SemanticSubstitution.CannotThrow(inertVal);

            node.IsNonBaseInert = !isBaseInert;
            if (node.IsNonBaseInert)
            {
                _nonBaseInertPositions.Add(pos);
            }

            if (stmt is not StructuredStatement.Semantic semantic)
            {
                node.IsCompound = true;
                _compoundPositions.Add(pos);
                if (StructuredLabels.ContainsJumpOrLabel(stmt))
                {
                    node.IsAlwaysBlockingCompound = true;
                    _alwaysBlockingCompoundPositions.Add(pos);
                }

                if (stmt is not (StructuredStatement.Block
                    or StructuredStatement.If
                    or StructuredStatement.While
                    or StructuredStatement.DoWhile
                    or StructuredStatement.For
                    or StructuredStatement.Break
                    or StructuredStatement.Continue))
                {
                    node.IsUnsupportedPreservesCompound = true;
                    _unsupportedPreservesCompoundPositions.Add(pos);
                }

                return;
            }

            var sem = semantic.Statement;
            if (sem is SemanticStatement.Assign { Target: SemanticExpression.Local targetLocal })
            {
                node.TargetLocalId = targetLocal.Id;
                AddToMap(_localAssignTargets, targetLocal.Id, pos);
            }

            if (mentionedLocals.Count > 0)
            {
                List<int>? written = null;
                List<int>? handOuts = null;
                foreach (var (id, sampleLocal) in mentionedLocals)
                {
                    if (StructuredLocalWrites.Writes(sem, id))
                    {
                        (written ??= []).Add(id);
                        AddToMap(_semanticLocalWrites, id, pos);
                    }

                    if (sampleLocal.Type is TypeConstraint.ManagedValue
                        && StructuredLocalWrites.HandsOut(sem, sampleLocal))
                    {
                        (handOuts ??= []).Add(id);
                        AddToMap(_semanticLocalHandOuts, id, pos);
                    }
                }

                if (written is not null)
                {
                    node.WrittenLocals = [.. written];
                }

                if (handOuts is not null)
                {
                    node.HandOutLocals = [.. handOuts];
                }
            }

            if (mentionedParams.Count > 0)
            {
                List<int>? writtenP = null;
                List<int>? handOutP = null;
                foreach (var (pIdx, sampleParam) in mentionedParams)
                {
                    if (WritesParameter(sem, pIdx))
                    {
                        (writtenP ??= []).Add(pIdx);
                        AddToMap(_semanticParamWrites, pIdx, pos);
                    }

                    if (pIdx >= 0
                        && sampleParam.Type is TypeConstraint.ManagedValue
                        && StructuredLocalWrites.HandsOut(sem, sampleParam))
                    {
                        (handOutP ??= []).Add(pIdx);
                        AddToMap(_semanticParamHandOuts, pIdx, pos);
                    }
                }

                if (writtenP is not null)
                {
                    node.WrittenParams = [.. writtenP];
                }

                if (handOutP is not null)
                {
                    node.HandOutParams = [.. handOutP];
                }
            }

            if (sem is SemanticStatement.StoreIntrinsic)
            {
                node.IsStoreIntrinsic = true;
                _storeIntrinsicPositions.Add(pos);
            }

            if (HasCall(sem))
            {
                node.HasSemanticCall = true;
                _semanticCallPositions.Add(pos);
            }

            if (sem is SemanticStatement.Assign { Target: var writtenTarget and (SemanticExpression.Field or SemanticExpression.ArrayElement) }
                && ManagedAliasing.MayChange(writtenTarget, OpaqueWriteProbe, owner._fieldLookup))
            {
                node.HeapWriteTarget = writtenTarget;
                node.IsAnyHeapWrite = true;
                _anyHeapWritePositions.Add(pos);

                if (ManagedAliasing.MayChange(writtenTarget, UnrelatedStaticFieldProbe, owner._fieldLookup))
                {
                    node.IsOpaqueHeapWrite = true;
                    _opaqueHeapWritePositions.Add(pos);
                }
                else
                {
                    var root = PeelValueSubfields(writtenTarget);
                    switch (root)
                    {
                        case SemanticExpression.Field { IsStatic: true } sf:
                        {
                            var key = (LeafTypeName(sf.Key.DeclaringType), sf.Key.Name);
                            node.StaticFieldWriteKey = key;
                            AddToMap(_staticFieldWrites, key, pos);
                            break;
                        }

                        case SemanticExpression.ArrayElement elem:
                        {
                            var bucket = ElementBucket(elem.Type);
                            node.ElementWriteBucket = bucket;
                            AddToMap(_elementWritesByBucket, bucket, pos);
                            break;
                        }

                        case SemanticExpression.Field instField:
                        {
                            var leaf = LeafTypeName(instField.Key.DeclaringType);
                            node.InstanceFieldWriteKey = (leaf, instField.Key);
                            AddToMap(_instanceFieldByNameWrites, (leaf, instField.Key.Name), pos);
                            AddToMap(_instanceFieldByTypeWrites, leaf, pos);
                            if (!_writtenFieldsPerType.TryGetValue(leaf, out var fieldDict))
                            {
                                fieldDict = [];
                                _writtenFieldsPerType[leaf] = fieldDict;
                            }

                            fieldDict.TryAdd(instField.Key.Name, instField.Key);
                            break;
                        }

                        default:
                            node.IsOpaqueHeapWrite = true;
                            _opaqueHeapWritePositions.Add(pos);
                            break;
                    }
                }
            }
        }

        private void UnindexNode(StmtNode node)
        {
            var pos = node.Position;
            foreach (var id in node.UsedLocals)
            {
                RemoveFromMap(_localUses, id, pos);
            }

            foreach (var id in node.MentionedLocals)
            {
                RemoveFromMap(_localMentions, id, pos);
            }

            foreach (var pIdx in node.MentionedParams)
            {
                RemoveFromMap(_paramMentions, pIdx, pos);
            }

            if (node.TargetLocalId is { } targetId)
            {
                RemoveFromMap(_localAssignTargets, targetId, pos);
            }

            foreach (var id in node.WrittenLocals)
            {
                RemoveFromMap(_semanticLocalWrites, id, pos);
            }

            foreach (var id in node.HandOutLocals)
            {
                RemoveFromMap(_semanticLocalHandOuts, id, pos);
            }

            foreach (var pIdx in node.WrittenParams)
            {
                RemoveFromMap(_semanticParamWrites, pIdx, pos);
            }

            foreach (var pIdx in node.HandOutParams)
            {
                RemoveFromMap(_semanticParamHandOuts, pIdx, pos);
            }

            if (node.IsNonBaseInert)
            {
                _nonBaseInertPositions.Remove(pos);
            }

            if (node.IsCompound)
            {
                _compoundPositions.Remove(pos);
            }

            if (node.IsAlwaysBlockingCompound)
            {
                _alwaysBlockingCompoundPositions.Remove(pos);
            }

            if (node.IsUnsupportedPreservesCompound)
            {
                _unsupportedPreservesCompoundPositions.Remove(pos);
            }

            if (node.IsStoreIntrinsic)
            {
                _storeIntrinsicPositions.Remove(pos);
            }

            if (node.HasSemanticCall)
            {
                _semanticCallPositions.Remove(pos);
            }

            if (node.IsOpaqueHeapWrite)
            {
                _opaqueHeapWritePositions.Remove(pos);
            }

            if (node.IsAnyHeapWrite)
            {
                _anyHeapWritePositions.Remove(pos);
            }

            if (node.StaticFieldWriteKey is { } sfKey)
            {
                RemoveFromMap(_staticFieldWrites, sfKey, pos);
            }

            if (node.InstanceFieldWriteKey is var (leaf, instKey))
            {
                RemoveFromMap(_instanceFieldByNameWrites, (leaf, instKey.Name), pos);
                RemoveFromMap(_instanceFieldByTypeWrites, leaf, pos);
            }

            if (node.ElementWriteBucket is { } elemBucket)
            {
                RemoveFromMap(_elementWritesByBucket, elemBucket, pos);
            }
        }

        private static SemanticExpression PeelValueSubfields(SemanticExpression access)
        {
            var cur = access;
            while (cur is SemanticExpression.Field { Receiver: { Type: TypeConstraint.ManagedValue } receiver }
                   && receiver is SemanticExpression.Field or SemanticExpression.ArrayElement)
            {
                cur = receiver;
            }

            return cur;
        }

        private static string LeafTypeName(Model.TypeKey key)
        {
            var name = key.Name ?? string.Empty;
            if (name.EndsWith('>'))
            {
                var depth = 0;
                for (var i = name.Length - 1; i > 0; i--)
                {
                    if (name[i] == '>')
                    {
                        depth++;
                    }
                    else if (name[i] == '<')
                    {
                        depth--;
                        if (depth == 0)
                        {
                            name = name[..i];
                            break;
                        }
                    }
                }
            }

            var dot = name.LastIndexOf('.');
            if (dot >= 0)
            {
                name = name[(dot + 1)..];
            }

            var tick = name.IndexOf('`');
            return tick >= 0 ? name[..tick] : name;
        }

        private static int ElementBucket(TypeConstraint elementType) =>
            elementType switch
            {
                TypeConstraint.Integer { Width: > 0 and <= 8 } => 1,
                TypeConstraint.Integer { Width: 16 } => 2,
                TypeConstraint.Integer { Width: 32 } => 3,
                TypeConstraint.Integer { Width: 64 } => 4,
                TypeConstraint.Float { Width: 32 } => 5,
                TypeConstraint.Float { Width: 64 } => 6,
                TypeConstraint.ManagedValue => 7,
                TypeConstraint.ManagedReference => 8,
                _ => 0
            };

        private static void AddToMap<TKey>(Dictionary<TKey, SortedSet<int>> map, TKey key, int pos)
            where TKey : notnull
        {
            if (!map.TryGetValue(key, out var set))
            {
                set = [];
                map[key] = set;
            }

            set.Add(pos);
        }

        private static void RemoveFromMap<TKey>(Dictionary<TKey, SortedSet<int>> map, TKey key, int pos)
            where TKey : notnull
        {
            if (map.TryGetValue(key, out var set))
            {
                set.Remove(pos);
            }
        }

        private static bool HasAny(SortedSet<int> set, int lo, int hi) =>
            set.Count > 0 && set.Max >= lo && set.Min <= hi && set.GetViewBetween(lo, hi).Count > 0;

        private static bool HasInMap<TKey>(Dictionary<TKey, SortedSet<int>> map, TKey key, int lo, int hi)
            where TKey : notnull =>
            map.TryGetValue(key, out var set) && HasAny(set, lo, hi);

        private sealed record TypeFieldLayoutCache(
            int FieldCount,
            bool HasOverlappingOrUnknownOffsets,
            long[] Offsets,
            Model.FieldKey[] Fields);
    }
}
