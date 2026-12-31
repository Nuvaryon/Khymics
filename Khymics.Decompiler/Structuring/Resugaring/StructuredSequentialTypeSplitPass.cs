using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 把同一寄存器槽上、类型互相冲突的顺序赋值拆成不同局部。
///
/// il2cpp（2020–6000）在 ARM 上复用 caller-saved：先装一个值类型，
/// 再装 <c>ToString()</c> 的字符串，SSA 仍是同一个 id。发射就会写成
/// <c>struct x = …; string y = (string)((object)x)</c>。
/// 拆开之后，后一次赋值才能按自己的类型内联。
///
/// 只拆「本块直线上、后一次有效类型与前一次不兼容」。
/// 汇合下标那种多次赋整数、Conflict / Unknown 认不出类型的，不动。
/// 不绑脚本或 Unity 版本。
/// </summary>
public sealed class StructuredSequentialTypeSplitPass : IStructuredResugaringPass
{
    public StructuredStatement.Block Rewrite(
        StructuredStatement.Block body,
        StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        var nextLocalId = MaxId(body) + 1;
        return RewriteScope(body, context, new HashSet<int>(), ref nextLocalId);
    }

    private static StructuredStatement.Block RewriteScope(
        StructuredStatement.Block body,
        StructuredResugaringContext context,
        IReadOnlySet<int> outerCaptured,
        ref int nextLocalId)
    {
        var gotos = new Dictionary<string, int>(StringComparer.Ordinal);
        StructuredLabels.CountGotos(body, gotos);
        var banned = new HashSet<SemanticStatement>(ReferenceEqualityComparer.Instance);
        // 仅当局部同时在当前作用域（lambda 外）与内层 lambda / 局部函数体内出现时，才是按引用捕获的外层变量，不可按顺序赋值拆开
        // （g3 MaxMediationAdapter.Initialize 的回调先赋 null、再赋在体里 `-= 自己` 的 lambda）。
        // 严格只存在于 lambda 体内部的局部不是捕获变量，在下面递归处理 lambda 体时可以正常拆分。
        var outerLocals = new HashSet<int>();
        CollectNonLambdaLocals(body, outerLocals);
        var lambdaLocals = new HashSet<int>();
        foreach (var lambda in StructuredExpressionWalk.All(body).OfType<SemanticExpression.Lambda>())
        {
            foreach (var local in SemanticExpressionWalk.All(lambda).OfType<SemanticExpression.Local>())
            {
                lambdaLocals.Add(local.Id);
            }
        }

        var captured = new HashSet<int>(outerCaptured);
        foreach (var id in lambdaLocals)
        {
            if (outerLocals.Contains(id))
            {
                captured.Add(id);
            }
        }

        CollectAliasedOrMutatedLocals(body, captured);

        StructuredStatement.Block result = body;
        for (var round = 0; round < MaximumRounds; round++)
        {
            var nextId = new Counter(nextLocalId)
            {
                Gotos = gotos,
                Original = body,
                Banned = banned,
                Captured = captured,
                Context = context
            };
            var promotions = new Dictionary<int, TypeConstraint.ManagedValue>();
            var rewritten = RewriteBlock(
                body,
                new Dictionary<int, int>(),
                new Dictionary<int, TypeConstraint>(),
                nextId,
                promotions);
            var leaking = LeakingSplits(rewritten, nextId.Splits);
            if (leaking.Count == 0)
            {
                nextLocalId = Math.Max(nextLocalId, nextId.Value);
                result = ApplyPromotions(
                    rewritten,
                    promotions,
                    context.FieldLookup as IValueTypePartLookup);
                break;
            }

            banned.UnionWith(leaking);
        }

        // 递归拆分嵌套 lambda 的结构化体（保持外层已捕获变量不被拆，允许 lambda 自己的局部槽按类型拆分）。
        var sharedNext = nextLocalId;
        var hasNestedLambda = StructuredExpressionWalk.All(result)
            .OfType<SemanticExpression.Lambda>()
            .Any(lambda => lambda.StructuredBody is not null);
        if (hasNestedLambda)
        {
            result = StructuredExpressionMap.Map(
                result,
                expr => expr is SemanticExpression.Lambda { StructuredBody: { } nestedBody } lambda
                    ? lambda with { StructuredBody = RewriteScope(nestedBody, context, captured, ref sharedNext) }
                    : expr);
            nextLocalId = sharedNext;
        }

        return result;
    }

    private static void CollectNonLambdaLocals(StructuredStatement statement, HashSet<int> target)
    {
        switch (statement)
        {
            case StructuredStatement.Semantic semantic:
                foreach (var root in SemanticExpressionWalk.Roots(semantic.Statement))
                {
                    CollectNonLambdaLocals(root, target);
                }

                break;
            case StructuredStatement.Block block:
                foreach (var item in block.Statements)
                {
                    CollectNonLambdaLocals(item, target);
                }

                break;
            case StructuredStatement.If conditional:
                CollectNonLambdaLocals(conditional.Condition, target);
                CollectNonLambdaLocals(conditional.Then, target);
                if (conditional.Else is { } otherwise)
                {
                    CollectNonLambdaLocals(otherwise, target);
                }

                break;
            case StructuredStatement.While loop:
                CollectNonLambdaLocals(loop.Condition, target);
                CollectNonLambdaLocals(loop.Body, target);
                break;
            case StructuredStatement.DoWhile loop:
                CollectNonLambdaLocals(loop.Body, target);
                CollectNonLambdaLocals(loop.Condition, target);
                break;
            case StructuredStatement.For loop:
                foreach (var root in SemanticExpressionWalk.Roots(loop.Initializer))
                {
                    CollectNonLambdaLocals(root, target);
                }

                if (!loop.ExtraInitializers.IsDefaultOrEmpty)
                {
                    foreach (var extra in loop.ExtraInitializers)
                    {
                        foreach (var root in SemanticExpressionWalk.Roots(extra))
                        {
                            CollectNonLambdaLocals(root, target);
                        }
                    }
                }

                CollectNonLambdaLocals(loop.Condition, target);
                foreach (var root in SemanticExpressionWalk.Roots(loop.Iterator))
                {
                    CollectNonLambdaLocals(root, target);
                }

                if (!loop.ExtraIterators.IsDefaultOrEmpty)
                {
                    foreach (var extra in loop.ExtraIterators)
                    {
                        foreach (var root in SemanticExpressionWalk.Roots(extra))
                        {
                            CollectNonLambdaLocals(root, target);
                        }
                    }
                }

                CollectNonLambdaLocals(loop.Body, target);
                break;
            case StructuredStatement.ForEach loop:
                if (loop.Item is { } itemLocal)
                {
                    target.Add(itemLocal.Id);
                }

                CollectNonLambdaLocals(loop.Collection, target);
                CollectNonLambdaLocals(loop.Body, target);
                break;
            case StructuredStatement.Using scope:
                target.Add(scope.Resource.Id);
                CollectNonLambdaLocals(scope.Body, target);
                break;
            case StructuredStatement.Switch selection:
                CollectNonLambdaLocals(selection.Selector, target);
                foreach (var item in selection.Cases)
                {
                    foreach (var match in item.Matches)
                    {
                        CollectNonLambdaLocals(match, target);
                    }

                    CollectNonLambdaLocals(item.Body, target);
                }

                CollectNonLambdaLocals(selection.Default, target);
                break;
            case StructuredStatement.Try guarded:
                if (guarded.Exception is { } exception)
                {
                    target.Add(exception.Id);
                }

                CollectNonLambdaLocals(guarded.Body, target);
                CollectNonLambdaLocals(guarded.Handler, target);
                if (!guarded.Catches.IsDefaultOrEmpty)
                {
                    foreach (var clause in guarded.Catches)
                    {
                        if (clause.Exception is { } clauseEx)
                        {
                            target.Add(clauseEx.Id);
                        }

                        if (clause.Filter is { } filter)
                        {
                            CollectNonLambdaLocals(filter, target);
                        }

                        CollectNonLambdaLocals(clause.Body, target);
                    }
                }

                if (guarded.Finally is { } fin)
                {
                    CollectNonLambdaLocals(fin, target);
                }

                break;
        }
    }

    private static void CollectNonLambdaLocals(SemanticExpression expression, HashSet<int> target)
    {
        if (expression is SemanticExpression.Lambda)
        {
            return;
        }

        if (expression is SemanticExpression.Local local)
        {
            target.Add(local.Id);
            return;
        }

        foreach (var child in SemanticExpressionWalk.Children(expression))
        {
            CollectNonLambdaLocals(child, target);
        }
    }

    private const int MaximumRounds = 4;

    /// <summary>
    /// 改名只管到定义所在块的末尾；旧编号若在新定义之后仍可能被读（块外、经回边回到循环前段、
    /// break / continue 之后），那次读原来看到的是这次定义的值，改名之后就成了更早的旧值。
    /// 在改写后的树上逐个核对：旧编号在新定义之后不活跃才算数，否则返回那条原定义，下一轮不再拆它。
    /// </summary>
    private static List<SemanticStatement> LeakingSplits(
        StructuredStatement.Block rewritten,
        List<(SemanticStatement Rewritten, int Old, SemanticStatement Original)> splits)
    {
        var leaking = new List<SemanticStatement>();
        if (splits.Count == 0)
        {
            return leaking;
        }

        var wrappers = new Dictionary<SemanticStatement, StructuredStatement>(ReferenceEqualityComparer.Instance);
        CollectWrappers(rewritten, wrappers);
        var liveness = new StructuredLiveness(rewritten);
        foreach (var (statement, old, original) in splits)
        {
            if (!wrappers.TryGetValue(statement, out var wrapper) || liveness.LiveAfter(wrapper, old))
            {
                leaking.Add(original);
            }
        }

        return leaking;
    }

    private static void CollectWrappers(
        StructuredStatement statement,
        Dictionary<SemanticStatement, StructuredStatement> wrappers)
    {
        switch (statement)
        {
            case StructuredStatement.Semantic semantic:
                wrappers.TryAdd(semantic.Statement, semantic);
                return;
            case StructuredStatement.Block block:
                foreach (var item in block.Statements)
                {
                    CollectWrappers(item, wrappers);
                }

                return;
            case StructuredStatement.If conditional:
                CollectWrappers(conditional.Then, wrappers);
                if (conditional.Else is { } otherwise)
                {
                    CollectWrappers(otherwise, wrappers);
                }

                return;
            case StructuredStatement.While loop:
                CollectWrappers(loop.Body, wrappers);
                return;
            case StructuredStatement.DoWhile loop:
                CollectWrappers(loop.Body, wrappers);
                return;
            case StructuredStatement.For loop:
                CollectWrappers(loop.Body, wrappers);
                return;
            case StructuredStatement.ForEach loop:
                CollectWrappers(loop.Body, wrappers);
                return;
            case StructuredStatement.Using scope:
                CollectWrappers(scope.Body, wrappers);
                return;
            case StructuredStatement.Switch selection:
                foreach (var item in selection.Cases)
                {
                    CollectWrappers(item.Body, wrappers);
                }

                CollectWrappers(selection.Default, wrappers);
                return;
            case StructuredStatement.Try guarded:
                CollectWrappers(guarded.Body, wrappers);
                CollectWrappers(guarded.Handler, wrappers);
                if (!guarded.Catches.IsDefaultOrEmpty)
                {
                    foreach (var clause in guarded.Catches)
                    {
                        CollectWrappers(clause.Body, wrappers);
                    }
                }

                if (guarded.Finally is { } fin)
                {
                    CollectWrappers(fin, wrappers);
                }

                return;
        }
    }

    private sealed class Counter(int value)
    {
        public int Value = value;

        /// <summary>整个方法体里每个标签的 goto 次数。</summary>
        public IReadOnlyDictionary<string, int> Gotos { get; init; } = new Dictionary<string, int>();

        /// <summary>改写前的方法体：沿 goto 跳出改名段之后，落点按旧编号求活跃性。</summary>
        public StructuredStatement.Block? Original { get; init; }

        /// <summary>上一轮核对出改名会漏出去的原定义（按引用），这一轮不再拆。</summary>
        public IReadOnlySet<SemanticStatement> Banned { get; init; } = new HashSet<SemanticStatement>();

        /// <summary>lambda / 局部函数体里读到的局部（按引用捕获，不拆）。</summary>
        public IReadOnlySet<int> Captured { get; init; } = new HashSet<int>();

        public StructuredResugaringContext? Context { get; init; }

        /// <summary>这一轮拆出来的定义：改写后的语句、旧编号、原语句。</summary>
        public List<(SemanticStatement Rewritten, int Old, SemanticStatement Original)> Splits { get; } = [];

        /// <summary>
        /// 正在改写的语句之后、同一块里所有有外来 goto 的落点处可能活着的局部（没有时为空）。
        /// 改名从这句一直管到块尾，从那些落点进来的路径上值还在旧局部里，这些局部不拆。
        /// </summary>
        public IReadOnlySet<int>? LiveAtLaterLabels;

        /// <summary>正在改写的语句之后、同一块里跳到这段之外的 goto 目标（没有时为空）。</summary>
        public IReadOnlySet<string>? OutgoingTargets;

        private StructuredLiveness? liveness;

        /// <summary>
        /// 从这句起改名会被 goto 两头错开：外来落点处它还活着，或者跳出去的落点按旧编号还要读它。
        /// </summary>
        public bool CrossesLabels(int local) =>
            LiveAtLaterLabels?.Contains(local) == true
            || OutgoingTargets is { } targets
                && Original is { } original
                && targets.Any(target => (liveness ??= new StructuredLiveness(original)).LiveAtLabel(target, local));
    }

    private static StructuredStatement.Block RewriteBlock(
        StructuredStatement.Block block,
        Dictionary<int, int> map,
        Dictionary<int, TypeConstraint> lastType,
        Counter nextId,
        Dictionary<int, TypeConstraint.ManagedValue> promotions)
    {
        var statements = new List<StructuredStatement>(block.Statements.Length);
        var labeled = nextId.Gotos.Count > 0;
        var live = labeled
            ? StructuredLabels.LiveAtLaterForeignLabels(block, nextId.Gotos)
            : new IReadOnlySet<int>?[block.Statements.Length];
        var outgoing = labeled
            ? StructuredLabels.OutgoingTargetsAfter(block)
            : new IReadOnlySet<string>?[block.Statements.Length];
        var savedLive = nextId.LiveAtLaterLabels;
        var savedOutgoing = nextId.OutgoingTargets;
        for (var index = 0; index < block.Statements.Length; index++)
        {
            nextId.LiveAtLaterLabels = live[index];
            nextId.OutgoingTargets = outgoing[index];
            statements.Add(Rewrite(block.Statements[index], map, lastType, nextId, promotions));
        }

        nextId.LiveAtLaterLabels = savedLive;
        nextId.OutgoingTargets = savedOutgoing;
        return StructuredStatementFactory.Block(statements);
    }

    private static StructuredStatement Rewrite(
        StructuredStatement statement,
        Dictionary<int, int> map,
        Dictionary<int, TypeConstraint> lastType,
        Counter nextId,
        Dictionary<int, TypeConstraint.ManagedValue> promotions) =>
        statement switch
        {
            StructuredStatement.Semantic semantic => semantic with
            {
                Statement = Rewrite(semantic.Statement, map, lastType, nextId, promotions)
            },
            StructuredStatement.Block nested =>
                RewriteBlock(nested, new Dictionary<int, int>(map), new Dictionary<int, TypeConstraint>(lastType), nextId, promotions),
            StructuredStatement.If conditional => new StructuredStatement.If(
                Replace(conditional.Condition, map),
                RewriteBlock(
                    conditional.Then,
                    new Dictionary<int, int>(map),
                    new Dictionary<int, TypeConstraint>(lastType),
                    nextId,
                    promotions),
                conditional.Else is { } otherwise
                    ? RewriteBlock(
                        otherwise,
                        new Dictionary<int, int>(map),
                        new Dictionary<int, TypeConstraint>(lastType),
                        nextId,
                        promotions)
                    : null,
                conditional.Evidence),
            StructuredStatement.While loop => loop with
            {
                Condition = Replace(loop.Condition, map),
                Body = RewriteBlock(
                    loop.Body,
                    new Dictionary<int, int>(map),
                    new Dictionary<int, TypeConstraint>(lastType),
                    nextId,
                    promotions)
            },
            StructuredStatement.DoWhile loop => loop with
            {
                Body = RewriteBlock(
                    loop.Body,
                    new Dictionary<int, int>(map),
                    new Dictionary<int, TypeConstraint>(lastType),
                    nextId,
                    promotions),
                Condition = Replace(loop.Condition, map)
            },
            StructuredStatement.For loop => RewriteFor(loop, map, lastType, nextId, promotions),
            StructuredStatement.ForEach loop => RewriteForEach(loop, map, lastType, nextId, promotions),
            StructuredStatement.Using scope => RewriteUsing(scope, map, lastType, nextId, promotions),
            StructuredStatement.Switch selection => selection with
            {
                Selector = Replace(selection.Selector, map),
                Cases = selection.Cases
                    .Select(item => item with
                    {
                        Body = RewriteBlock(
                            item.Body,
                            new Dictionary<int, int>(map),
                            new Dictionary<int, TypeConstraint>(lastType),
                            nextId,
                            promotions)
                    })
                    .ToImmutableArray(),
                Default = RewriteBlock(
                    selection.Default,
                    new Dictionary<int, int>(map),
                    new Dictionary<int, TypeConstraint>(lastType),
                    nextId,
                    promotions)
            },
            StructuredStatement.Try guarded => RewriteTry(guarded, map, lastType, nextId, promotions),
            _ => statement
        };

    private static StructuredStatement.ForEach RewriteForEach(
        StructuredStatement.ForEach loop,
        Dictionary<int, int> map,
        Dictionary<int, TypeConstraint> lastType,
        Counter nextId,
        Dictionary<int, TypeConstraint.ManagedValue> promotions)
    {
        var bodyMap = new Dictionary<int, int>(map);
        var bodyLastType = new Dictionary<int, TypeConstraint>(lastType);
        if (loop.Item is { } item)
        {
            bodyMap.Remove(item.Id);
            bodyLastType.Remove(item.Id);
        }

        return loop with
        {
            Collection = Replace(loop.Collection, map),
            Body = RewriteBlock(loop.Body, bodyMap, bodyLastType, nextId, promotions)
        };
    }

    private static StructuredStatement.Using RewriteUsing(
        StructuredStatement.Using scope,
        Dictionary<int, int> map,
        Dictionary<int, TypeConstraint> lastType,
        Counter nextId,
        Dictionary<int, TypeConstraint.ManagedValue> promotions)
    {
        var bodyMap = new Dictionary<int, int>(map);
        var bodyLastType = new Dictionary<int, TypeConstraint>(lastType);
        bodyMap.Remove(scope.Resource.Id);
        bodyLastType.Remove(scope.Resource.Id);
        return scope with
        {
            Initializer = Replace(scope.Initializer, map),
            Body = RewriteBlock(scope.Body, bodyMap, bodyLastType, nextId, promotions)
        };
    }

    private static StructuredStatement.Try RewriteTry(
        StructuredStatement.Try guarded,
        Dictionary<int, int> map,
        Dictionary<int, TypeConstraint> lastType,
        Counter nextId,
        Dictionary<int, TypeConstraint.ManagedValue> promotions)
    {
        var handlerMap = new Dictionary<int, int>(map);
        var handlerLastType = new Dictionary<int, TypeConstraint>(lastType);
        if (guarded.Exception is { } ex)
        {
            handlerMap.Remove(ex.Id);
            handlerLastType.Remove(ex.Id);
        }

        return guarded with
        {
            Body = RewriteBlock(
                guarded.Body,
                new Dictionary<int, int>(map),
                new Dictionary<int, TypeConstraint>(lastType),
                nextId,
                promotions),
            Handler = RewriteBlock(
                guarded.Handler,
                handlerMap,
                handlerLastType,
                nextId,
                promotions),
            Catches = guarded.Catches.IsDefaultOrEmpty
                ? guarded.Catches
                : [.. guarded.Catches.Select(clause =>
                {
                    var clauseMap = new Dictionary<int, int>(map);
                    var clauseLastType = new Dictionary<int, TypeConstraint>(lastType);
                    if (clause.Exception is { } clauseEx)
                    {
                        clauseMap.Remove(clauseEx.Id);
                        clauseLastType.Remove(clauseEx.Id);
                    }

                    return clause with
                    {
                        Filter = clause.Filter is { } f ? Replace(f, clauseMap) : null,
                        Body = RewriteBlock(clause.Body, clauseMap, clauseLastType, nextId, promotions)
                    };
                })],
            Finally = guarded.Finally is { } fin
                ? RewriteBlock(
                    fin,
                    new Dictionary<int, int>(map),
                    new Dictionary<int, TypeConstraint>(lastType),
                    nextId,
                    promotions)
                : null
        };
    }

    private static StructuredStatement RewriteFor(
        StructuredStatement.For loop,
        Dictionary<int, int> map,
        Dictionary<int, TypeConstraint> lastType,
        Counter nextId,
        Dictionary<int, TypeConstraint.ManagedValue> promotions)
    {
        var initializer = Rewrite(loop.Initializer, map, lastType, nextId, promotions);
        var extraInitializers = loop.ExtraInitializers.IsDefaultOrEmpty
            ? loop.ExtraInitializers
            : [.. loop.ExtraInitializers.Select(item => (SemanticStatement.Assign)Rewrite(item, map, lastType, nextId, promotions))];
        var condition = Replace(loop.Condition, map);
        var body = RewriteBlock(
            loop.Body,
            new Dictionary<int, int>(map),
            new Dictionary<int, TypeConstraint>(lastType),
            nextId,
            promotions);
        var iterator = Rewrite(loop.Iterator, map, lastType, nextId, promotions);
        var extraIterators = loop.ExtraIterators.IsDefaultOrEmpty
            ? loop.ExtraIterators
            : [.. loop.ExtraIterators.Select(item => (SemanticStatement.Assign)Rewrite(item, map, lastType, nextId, promotions))];
        return loop with
        {
            Initializer = (SemanticStatement.Assign)initializer,
            ExtraInitializers = extraInitializers,
            Condition = condition,
            Iterator = (SemanticStatement.Assign)iterator,
            ExtraIterators = extraIterators,
            Body = body
        };
    }

    private static SemanticStatement Rewrite(
        SemanticStatement statement,
        Dictionary<int, int> map,
        Dictionary<int, TypeConstraint> lastType,
        Counter nextId,
        Dictionary<int, TypeConstraint.ManagedValue> promotions)
    {
        if (statement is SemanticStatement.Assign
            {
                Target: SemanticExpression.Local local,
                Value: { } value
            } assigned)
        {
            // 循环头的 `x = Uninitialized()` 只是给 φ 占位，类型往往还是寄存器宽度。
            // 把它记成上一次赋值，会把随后的 string / 引用拆到另一个局部，
            // 汇合点就只剩下另一条臂的值。
            if (value is SemanticExpression.RuntimeIntrinsic { Name: "Uninitialized" })
            {
                var kept = map.GetValueOrDefault(local.Id, local.Id);
                return assigned with
                {
                    Target = local with { Id = kept },
                    Value = Replace(value, map)
                };
            }

            var rewritten = Replace(value, map);
            var effective = EffectiveType(rewritten);
            var split = false;
            // 这次之前它在改写后的树里叫什么（外层可能已经拆过一次）：核对漏读时看的是这个编号。
            var previousId = map.GetValueOrDefault(local.Id, local.Id);
            if (lastType.TryGetValue(local.Id, out var previous)
                && Incompatible(previous, effective, nextId.Context))
            {
                // q/d 寄存器先被清成 0，循环里再装 Vector3 / Bounds 分量。
                // 这是同一颗值的回边，不是 struct 之后改放字符串。拆开的话
                // 循环里的读还指着 0，回边写到没人读的新局部。
                if (VectorRegisterView(previous, effective) is { } vectorType)
                {
                    promotions[local.Id] = vectorType;
                    effective = vectorType;
                }
                else if (!nextId.CrossesLabels(local.Id) && !nextId.Banned.Contains(statement) && !nextId.Captured.Contains(local.Id))
                {
                    map[local.Id] = nextId.Value++;
                    split = true;
                }
            }

            lastType[local.Id] = effective;
            var id = map.GetValueOrDefault(local.Id, local.Id);
            // 没拆时保留原定型。查找循环的迭代器常是 i32，右值却是 Conflict 的 0；
            // 盖成 Conflict 之后发射会跟着 ToString 接收者收成枚举，比较就变成 ToPointer。
            var typed = local with
            {
                Id = id,
                Type = split ? effective : local.Type
            };
            var result = assigned with { Target = typed, Value = rewritten };
            if (split)
            {
                nextId.Splits.Add((result, previousId, statement));
            }

            return result;
        }

        return statement switch
        {
            SemanticStatement.Assign leftover => leftover with
            {
                Target = Replace(leftover.Target, map),
                Value = Replace(leftover.Value, map)
            },
            SemanticStatement.Expression expression => expression with
            {
                Value = Replace(expression.Value, map)
            },
            SemanticStatement.Return returned => returned with
            {
                Value = returned.Value is null ? null : Replace(returned.Value, map)
            },
            SemanticStatement.Throw thrown => thrown with
            {
                Value = Replace(thrown.Value, map)
            },
            _ => statement
        };
    }

    private static SemanticExpression Replace(
        SemanticExpression expression,
        IReadOnlyDictionary<int, int> map)
    {
        if (expression is SemanticExpression.Local local
            && map.TryGetValue(local.Id, out var id)
            && id != local.Id)
        {
            return local with { Id = id };
        }

        return expression switch
        {
            SemanticExpression.Binary binary => binary with
            {
                Left = Replace(binary.Left, map),
                Right = Replace(binary.Right, map)
            },
            SemanticExpression.Unary unary => unary with
            {
                Operand = Replace(unary.Operand, map)
            },
            SemanticExpression.Call call => call with
            {
                Receiver = call.Receiver is null ? null : Replace(call.Receiver, map),
                Arguments = call.Arguments.Select(item => Replace(item, map)).ToImmutableArray()
            },
            SemanticExpression.RuntimeIntrinsic intrinsic => intrinsic with
            {
                Arguments = intrinsic.Arguments.Select(item => Replace(item, map)).ToImmutableArray()
            },
            SemanticExpression.Field field => field with
            {
                Receiver = field.Receiver is null ? null : Replace(field.Receiver, map)
            },
            SemanticExpression.ArrayElement element => element with
            {
                Array = Replace(element.Array, map),
                Index = Replace(element.Index, map),
                Second = element.Second is { } trailing ? Replace(trailing, map) : null,
                ExtraIndices = element.ExtraIndices.IsDefaultOrEmpty
                    ? element.ExtraIndices
                    : [.. element.ExtraIndices.Select(item => Replace(item, map))]
            },
            SemanticExpression.NewObject created => created with
            {
                Arguments = created.Arguments.Select(item => Replace(item, map)).ToImmutableArray()
            },
            SemanticExpression.NewArray array => array.MapOperands(item => Replace(item, map)),
            SemanticExpression.Dereference deref => deref with { Pointer = Replace(deref.Pointer, map) },
            SemanticExpression.AddressOf addr => addr with { Target = Replace(addr.Target, map) },
            SemanticExpression.StackAlloc alloc => alloc with { Count = Replace(alloc.Count, map) },
            SemanticExpression.Await awaited => awaited with { Expression = Replace(awaited.Expression, map) },
            _ => expression
        };
    }

    /// <summary>
    /// 宽浮点寄存器和值类型是同一颗 HFA 的两种看法：清零是 f128，
    /// 下一次赋值才标成 Vector3。不是「值类型用完再拿去放字符串」。
    /// </summary>
    private static TypeConstraint.ManagedValue? VectorRegisterView(
        TypeConstraint previous,
        TypeConstraint incoming)
    {
        if (previous is TypeConstraint.Float { Width: >= 64 }
            && incoming is TypeConstraint.ManagedValue vector)
        {
            return vector;
        }

        if (incoming is TypeConstraint.Float { Width: >= 64 }
            && previous is TypeConstraint.ManagedValue earlier)
        {
            return earlier;
        }

        return null;
    }

    private static StructuredStatement.Block ApplyPromotions(
        StructuredStatement.Block block,
        Dictionary<int, TypeConstraint.ManagedValue> promotions,
        IValueTypePartLookup? parts)
    {
        if (promotions.Count == 0)
        {
            return block;
        }

        return (StructuredStatement.Block)Promote(block, promotions, parts);
    }

    private static StructuredStatement Promote(
        StructuredStatement statement,
        Dictionary<int, TypeConstraint.ManagedValue> promotions,
        IValueTypePartLookup? parts) =>
        statement switch
        {
            StructuredStatement.Block block => StructuredStatementFactory.Block(
                block.Statements.Select(item => Promote(item, promotions, parts))),
            StructuredStatement.Semantic semantic => semantic with
            {
                Statement = Promote(semantic.Statement, promotions, parts)
            },
            StructuredStatement.If conditional => conditional with
            {
                Condition = Promote(conditional.Condition, promotions, parts),
                Then = (StructuredStatement.Block)Promote(conditional.Then, promotions, parts),
                Else = conditional.Else is { } otherwise
                    ? (StructuredStatement.Block)Promote(otherwise, promotions, parts)
                    : null
            },
            StructuredStatement.While loop => loop with
            {
                Condition = Promote(loop.Condition, promotions, parts),
                Body = (StructuredStatement.Block)Promote(loop.Body, promotions, parts)
            },
            StructuredStatement.DoWhile loop => loop with
            {
                Condition = Promote(loop.Condition, promotions, parts),
                Body = (StructuredStatement.Block)Promote(loop.Body, promotions, parts)
            },
            StructuredStatement.For loop => loop with
            {
                Initializer = (SemanticStatement.Assign)Promote(loop.Initializer, promotions, parts),
                ExtraInitializers = loop.ExtraInitializers.IsDefaultOrEmpty
                    ? loop.ExtraInitializers
                    : [.. loop.ExtraInitializers.Select(item => (SemanticStatement.Assign)Promote(item, promotions, parts))],
                Condition = Promote(loop.Condition, promotions, parts),
                Iterator = (SemanticStatement.Assign)Promote(loop.Iterator, promotions, parts),
                ExtraIterators = loop.ExtraIterators.IsDefaultOrEmpty
                    ? loop.ExtraIterators
                    : [.. loop.ExtraIterators.Select(item => (SemanticStatement.Assign)Promote(item, promotions, parts))],
                Body = (StructuredStatement.Block)Promote(loop.Body, promotions, parts)
            },
            StructuredStatement.ForEach loop => loop with
            {
                Collection = Promote(loop.Collection, promotions, parts),
                Body = (StructuredStatement.Block)Promote(loop.Body, promotions, parts)
            },
            StructuredStatement.Using scope => scope with
            {
                Initializer = Promote(scope.Initializer, promotions, parts),
                Body = (StructuredStatement.Block)Promote(scope.Body, promotions, parts)
            },
            StructuredStatement.Switch selection => selection with
            {
                Selector = Promote(selection.Selector, promotions, parts),
                Cases = selection.Cases
                    .Select(item => item with
                    {
                        Body = (StructuredStatement.Block)Promote(item.Body, promotions, parts)
                    })
                    .ToImmutableArray(),
                Default = (StructuredStatement.Block)Promote(selection.Default, promotions, parts)
            },
            StructuredStatement.Try guarded => guarded with
            {
                Body = (StructuredStatement.Block)Promote(guarded.Body, promotions, parts),
                Handler = (StructuredStatement.Block)Promote(guarded.Handler, promotions, parts),
                Catches = guarded.Catches.IsDefaultOrEmpty
                    ? guarded.Catches
                    : [.. guarded.Catches.Select(clause => clause with
                    {
                        Filter = clause.Filter is { } f ? Promote(f, promotions, parts) : null,
                        Body = (StructuredStatement.Block)Promote(clause.Body, promotions, parts)
                    })],
                Finally = guarded.Finally is { } fin ? (StructuredStatement.Block)Promote(fin, promotions, parts) : null
            },
            _ => statement
        };

    private static SemanticStatement Promote(
        SemanticStatement statement,
        Dictionary<int, TypeConstraint.ManagedValue> promotions,
        IValueTypePartLookup? parts) =>
        statement switch
        {
            SemanticStatement.Assign assign => assign with
            {
                Target = Promote(assign.Target, promotions, parts),
                Value = assign.Target is SemanticExpression.Local local
                    && promotions.TryGetValue(local.Id, out var vector)
                    && IsNumericZero(assign.Value)
                    ? new SemanticExpression.RuntimeIntrinsic(
                        "Default",
                        [],
                        vector,
                        assign.Value.Evidence)
                    : Promote(assign.Value, promotions, parts)
            },
            SemanticStatement.Expression expression => expression with
            {
                Value = Promote(expression.Value, promotions, parts)
            },
            SemanticStatement.Return { Value: { } value } returned => returned with
            {
                Value = Promote(value, promotions, parts)
            },
            SemanticStatement.Throw thrown => thrown with
            {
                Value = Promote(thrown.Value, promotions, parts)
            },
            _ => statement
        };

    private static SemanticExpression Promote(
        SemanticExpression expression,
        Dictionary<int, TypeConstraint.ManagedValue> promotions,
        IValueTypePartLookup? parts)
    {
        if (expression is SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.compound_part",
                Arguments: [SemanticExpression.Local host, var lane]
            } part
            && promotions.TryGetValue(host.Id, out var vector)
            && TryLane(lane, out var index)
            && parts?.FindInstanceFieldByLayoutIndex(vector.Type, index) is { } binding)
        {
            return new SemanticExpression.Field(
                binding.Key,
                host with { Type = vector },
                false,
                binding.Type,
                part.Evidence);
        }

        if (expression is SemanticExpression.Local local
            && promotions.TryGetValue(local.Id, out var promoted))
        {
            expression = local with { Type = promoted };
        }

        return expression switch
        {
            SemanticExpression.Binary binary => binary with
            {
                Left = Promote(binary.Left, promotions, parts),
                Right = Promote(binary.Right, promotions, parts)
            },
            SemanticExpression.Unary unary => unary with
            {
                Operand = Promote(unary.Operand, promotions, parts)
            },
            SemanticExpression.Call call => call with
            {
                Receiver = call.Receiver is null ? null : Promote(call.Receiver, promotions, parts),
                Arguments = call.Arguments.Select(item => Promote(item, promotions, parts)).ToImmutableArray()
            },
            SemanticExpression.RuntimeIntrinsic intrinsic => intrinsic with
            {
                Arguments = intrinsic.Arguments.Select(item => Promote(item, promotions, parts)).ToImmutableArray()
            },
            SemanticExpression.Field field => field with
            {
                Receiver = field.Receiver is null ? null : Promote(field.Receiver, promotions, parts)
            },
            SemanticExpression.ArrayElement element => element with
            {
                Array = Promote(element.Array, promotions, parts),
                Index = Promote(element.Index, promotions, parts),
                Second = element.Second is { } trailing ? Promote(trailing, promotions, parts) : null,
                ExtraIndices = element.ExtraIndices.IsDefaultOrEmpty
                    ? element.ExtraIndices
                    : [.. element.ExtraIndices.Select(item => Promote(item, promotions, parts))]
            },
            SemanticExpression.NewObject created => created with
            {
                Arguments = created.Arguments.Select(item => Promote(item, promotions, parts)).ToImmutableArray()
            },
            SemanticExpression.NewArray array => array.MapOperands(item => Promote(item, promotions, parts)),
            SemanticExpression.Dereference deref => deref with { Pointer = Promote(deref.Pointer, promotions, parts) },
            SemanticExpression.AddressOf addr => addr with { Target = Promote(addr.Target, promotions, parts) },
            SemanticExpression.StackAlloc alloc => alloc with { Count = Promote(alloc.Count, promotions, parts) },
            SemanticExpression.Await awaited => awaited with { Expression = Promote(awaited.Expression, promotions, parts) },
            _ => expression
        };
    }

    private static bool TryLane(SemanticExpression lane, out int index)
    {
        index = 0;
        if (lane is not SemanticExpression.Constant { Value: { } raw })
        {
            return false;
        }

        switch (raw)
        {
            case int number when number >= 0:
                index = number;
                return true;
            case long number when number is >= 0 and <= int.MaxValue:
                index = (int)number;
                return true;
            default:
                return false;
        }
    }

    private static bool IsNumericZero(SemanticExpression expression) =>
        expression is SemanticExpression.Constant { Value: 0 or 0L or 0UL or 0u or 0f or 0d };

    private static bool Incompatible(
        TypeConstraint left,
        TypeConstraint right,
        StructuredResugaringContext? context = null)
    {
        var first = KindOf(left);
        var second = KindOf(right);
        if (first is Kind.Other || second is Kind.Other)
        {
            return false;
        }

        // 枚举在机器层就是整数。查找循环 / 连续 switch 会先当 int 自增，再当 E 用。
        if (first is Kind.Enum && second is Kind.Integer
            || first is Kind.Integer && second is Kind.Enum)
        {
            return false;
        }

        if (first != second)
        {
            return true;
        }

        if (first is not (Kind.ManagedValue or Kind.ManagedReference)
            || TypeKeyOf(left) is not { } leftKey
            || TypeKeyOf(right) is not { } rightKey)
        {
            return false;
        }

        if (!TypeKey.SameDefinition(leftKey, rightKey))
        {
            return true;
        }

        // 相同泛型定义的不同闭合实例（如 Action<int> 与 Action<Transform>、List<A> 与 List<B>）：
        // 仅当实参逐项一致或通过型变/继承互相可赋时兼容，否则必须拆成独立局部，杜绝 `(Action<Transform>)(object)` 与 CS1503。
        if (!leftKey.Arguments.IsDefaultOrEmpty
            && !rightKey.Arguments.IsDefaultOrEmpty
            && !SameClosedInstantiation(leftKey, rightKey))
        {
            var lookup = context?.FieldLookup;
            var declaring = context?.Semantic.Method.DeclaringType;
            if (lookup?.IsAssignableTo(leftKey, rightKey, declaring) == true
                || lookup?.IsAssignableTo(rightKey, leftKey, declaring) == true)
            {
                return false;
            }

            return true;
        }

        return false;
    }

    private static bool SameClosedInstantiation(TypeKey left, TypeKey right)
    {
        if (!TypeKey.SameDefinition(left, right))
        {
            return false;
        }

        if (left.Arguments.IsDefaultOrEmpty || right.Arguments.IsDefaultOrEmpty)
        {
            return true;
        }

        if (left.Arguments.Length != right.Arguments.Length)
        {
            return false;
        }

        for (var i = 0; i < left.Arguments.Length; i++)
        {
            if (!SameClosedInstantiation(left.Arguments[i], right.Arguments[i]))
            {
                return false;
            }
        }

        return true;
    }

    private static Kind KindOf(TypeConstraint type) => type switch
    {
        TypeConstraint.Integer => Kind.Integer,
        TypeConstraint.Float => Kind.Float,
        TypeConstraint.NativePointer or TypeConstraint.ManagedByRef => Kind.Pointer,
        TypeConstraint.ManagedReference => Kind.ManagedReference,
        TypeConstraint.ManagedValue => Kind.ManagedValue,
        TypeConstraint.Enum => Kind.Enum,
        _ => Kind.Other
    };

    private static TypeKey? TypeKeyOf(TypeConstraint type) => type switch
    {
        TypeConstraint.ManagedValue value => value.Type,
        TypeConstraint.ManagedReference { Type: { } key } => key,
        TypeConstraint.Enum enumeration => enumeration.Type,
        _ => null
    };

    /// <summary>
    /// 值的 Type 常被 Conflict 污染。ToString / Concat 这类调用的源码类型是
    /// string，按声明名认，不绑某个游戏类型。
    /// </summary>
    private static TypeConstraint EffectiveType(SemanticExpression expression)
    {
        if (expression.Type is not (TypeConstraint.Conflict or TypeConstraint.Unknown)
            && KindOf(expression.Type) is not Kind.Other)
        {
            return expression.Type;
        }

        if (expression is SemanticExpression.Call { DisplayName: var name }
            && IsStringProducer(name)
            || expression is SemanticExpression.Constant { Value: string })
        {
            return new TypeConstraint.ManagedReference(
                new TypeKey("mscorlib.dll", "System", "String"),
                expression.Evidence);
        }

        return expression.Type;
    }

    private static bool IsStringProducer(string name)
    {
        var tail = name;
        var dot = name.LastIndexOf('.');
        if (dot >= 0)
        {
            tail = name[(dot + 1)..];
        }

        return tail is "ToString" or "Concat" or "Format" or "Join" or "Intern";
    }

    private static void CollectAliasedOrMutatedLocals(StructuredStatement.Block body, HashSet<int> pinned)
    {
        foreach (var node in StructuredExpressionWalk.All(body))
        {
            switch (node)
            {
                case SemanticExpression.AddressOf { Target: SemanticExpression.Local loc }:
                    pinned.Add(loc.Id);
                    break;
                case SemanticExpression.Unary { Operand: SemanticExpression.Local loc } unary
                    when SemanticAliasing.IsMutatingUnary(unary) || SemanticAliasing.IsAddressTakenUnary(unary):
                    pinned.Add(loc.Id);
                    break;
                case SemanticExpression.Call call when !call.ParameterTypes.IsDefaultOrEmpty:
                    for (var i = 0; i < call.Arguments.Length && i < call.ParameterTypes.Length; i++)
                    {
                        if (call.ParameterTypes[i] is TypeConstraint.ManagedByRef
                            && call.Arguments[i] is SemanticExpression.Local argLoc)
                        {
                            pinned.Add(argLoc.Id);
                        }
                    }

                    break;
                case SemanticExpression.NewObject created when !created.ParameterTypes.IsDefaultOrEmpty:
                    for (var i = 0; i < created.Arguments.Length && i < created.ParameterTypes.Length; i++)
                    {
                        if (created.ParameterTypes[i] is TypeConstraint.ManagedByRef
                            && created.Arguments[i] is SemanticExpression.Local argLoc)
                        {
                            pinned.Add(argLoc.Id);
                        }
                    }

                    break;
            }
        }
    }

    private static int MaxId(StructuredStatement statement)
    {
        var max = 0;
        foreach (var node in StructuredExpressionWalk.All(statement))
        {
            if (node is SemanticExpression.Local local)
            {
                max = Math.Max(max, local.Id);
            }
        }

        CollectHeaderLocals(statement, ref max);
        return max;
    }

    private static void CollectHeaderLocals(StructuredStatement statement, ref int max)
    {
        switch (statement)
        {
            case StructuredStatement.Block block:
                foreach (var child in block.Statements)
                {
                    CollectHeaderLocals(child, ref max);
                }

                return;
            case StructuredStatement.ForEach { Item: { } item } forEach:
                max = Math.Max(max, item.Id);
                CollectHeaderLocals(forEach.Body, ref max);
                return;
            case StructuredStatement.Using scope:
                max = Math.Max(max, scope.Resource.Id);
                CollectHeaderLocals(scope.Body, ref max);
                return;
            case StructuredStatement.Try guarded:
                if (guarded.Exception is { } ex)
                {
                    max = Math.Max(max, ex.Id);
                }

                if (!guarded.Catches.IsDefaultOrEmpty)
                {
                    foreach (var clause in guarded.Catches)
                    {
                        if (clause.Exception is { } ce)
                        {
                            max = Math.Max(max, ce.Id);
                        }
                    }
                }

                break;
        }

        foreach (var child in StructuredBlocks.Children(statement))
        {
            CollectHeaderLocals(child, ref max);
        }
    }

    private enum Kind
    {
        Other,
        Integer,
        Float,
        Pointer,
        ManagedReference,
        ManagedValue,
        Enum
    }
}
