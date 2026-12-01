using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 把「先 default(T)、再按字段从同一颗值类型抄进来、最后整颗拿去用」
/// 收成对那颗来源的使用。
///
/// il2cpp（2020–6000）把结构体按值交给 <c>op_Implicit</c> / 返回 / 赋值时，
/// 先 <c>ldp</c> 整颗再 <c>stp</c> 进调用方槽。槽或 SSA 丢了之后，结构化里常只
/// 剩下一两个字段：<c>t = default(T); t.f = x.f; (U)t</c>。源码用的是整颗
/// <c>x</c>（数组元素、字段、局部），不是这次残缺拷贝。
///
/// 只在 <c>t</c> 先被 Default / Uninitialized 初始化、且所有字段写都是
/// <c>t.f = x.f</c> 时改。来源本身须纯；矩形下标里的调用可以留下——
/// 那次调用本来就在抄字段那一句求值，整颗折回去不增加次数。抄写和使用点
/// 之间若再出现别的调用，不纯来源会丢掉，避免把下标调用挪过中间副作用。
/// 不绑类型名、字段名、脚本或 Unity 版本。只抄了一个字段也收——其余 lane
/// 往往在丢失栈的 <c>store.compound</c> 里被 DCE 掉了，编译器本意仍是整颗拷贝。
/// 真写成「只改一个字段再转换」的用户代码极少，且与这条 ABI 残形同形。
/// </summary>
public sealed class StructuredProjectedValueCopyPass : IStructuredResugaringPass
{
    public StructuredStatement.Block Rewrite(
        StructuredStatement.Block body,
        StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        var absorbed = new HashSet<int>();
        var rewritten = RewriteBlock(body, new Dictionary<int, Projection>(), absorbed);
        return SweepDeadCopies(rewritten, absorbed);
    }

    private static StructuredStatement.Block RewriteBlock(
        StructuredStatement.Block block,
        Dictionary<int, Projection> along,
        HashSet<int> absorbed)
    {
        var statements = block.Statements
            .Select(statement => RewriteNested(statement, along, absorbed))
            .ToList();
        return StructuredStatementFactory.Block(statements);
    }

    /// <summary>
    /// 分支、循环里的效果（写了 t、写了来源读到的局部、调用改了堆）出来之后同样作数；循环体与条件还要先按整个循环的效果收窄：
    /// 下一圈看到的是上一圈改过的值。标签处别处可能带着别的值跳进来，什么都不认。
    /// </summary>
    private static StructuredStatement RewriteNested(
        StructuredStatement statement,
        Dictionary<int, Projection> along,
        HashSet<int> absorbed)
    {
        if (statement is StructuredStatement.Label)
        {
            along.Clear();
            return statement;
        }

        if (statement is StructuredStatement.Semantic or StructuredStatement.Block)
        {
            return RewriteFlat(statement, along, absorbed);
        }

        // 循环的下一圈、catch / finally（体里任何一处都可能抛出）、分派器（状态之间来回跳）看到的是改过的值。
        // 循环外只清了零、还没抄过字段的投影照留（DifficultyManager 的 scratch 都在方法头 default，体里每圈先抄再用）：
        // 体里要先从这一圈的来源抄过才代换，与循环外的 default; 抄; 用 是同一回事。
        var inside = Clone(along);
        if (statement is StructuredStatement.While or StructuredStatement.DoWhile or StructuredStatement.For
            or StructuredStatement.Try)
        {
            var cleared = statement is StructuredStatement.Try
                ? []
                : inside.Where(item => item.Value.Source is null).ToList();
            InvalidateBy(statement, inside);
            foreach (var (id, projection) in cleared)
            {
                inside[id] = projection;
            }
        }

        var rewritten = RewriteFlat(statement, inside, absorbed);
        // 出来之后同理：只清过零的投影照留（Car 的两次 FromToRotation 各在一个 if 里抄同一个方法头 default 的 scratch）。
        var fresh = along.Where(item => item.Value.Source is null).ToList();
        InvalidateBy(statement, along);
        foreach (var (id, projection) in fresh)
        {
            along[id] = projection;
        }

        return rewritten;
    }

    private static StructuredStatement RewriteFlat(
        StructuredStatement statement,
        Dictionary<int, Projection> along,
        HashSet<int> absorbed) =>
        statement switch
        {
            StructuredStatement.Semantic semantic => semantic with
            {
                Statement = RewriteSemantic(semantic.Statement, along, absorbed)
            },
            StructuredStatement.Block nested => RewriteBlock(nested, along, absorbed),
            StructuredStatement.If conditional => new StructuredStatement.If(
                RewriteValue(conditional.Condition, along, absorbed),
                RewriteBlock(conditional.Then, Clone(along), absorbed),
                conditional.Else is { } otherwise
                    ? RewriteBlock(otherwise, Clone(along), absorbed)
                    : null,
                conditional.Evidence),
            StructuredStatement.While loop => loop with
            {
                Condition = RewriteValue(loop.Condition, along, absorbed),
                Body = RewriteBlock(loop.Body, Clone(along), absorbed)
            },
            StructuredStatement.DoWhile loop => loop with
            {
                Body = RewriteBlock(loop.Body, Clone(along), absorbed),
                Condition = RewriteValue(loop.Condition, along, absorbed)
            },
            StructuredStatement.For loop => loop with
            {
                Initializer = (SemanticStatement.Assign)RewriteSemantic(
                    loop.Initializer,
                    along,
                    absorbed),
                Condition = RewriteValue(loop.Condition, along, absorbed),
                Iterator = (SemanticStatement.Assign)RewriteSemantic(
                    loop.Iterator,
                    along,
                    absorbed),
                Body = RewriteBlock(loop.Body, Clone(along), absorbed)
            },
            StructuredStatement.Switch selection => selection with
            {
                Selector = RewriteValue(selection.Selector, along, absorbed),
                Cases = selection.Cases
                    .Select(item => item with
                    {
                        Matches = item.Matches
                            .Select(match => RewriteValue(match, along, absorbed))
                            .ToImmutableArray(),
                        Body = RewriteBlock(item.Body, Clone(along), absorbed)
                    })
                    .ToImmutableArray(),
                Default = RewriteBlock(selection.Default, Clone(along), absorbed)
            },
            StructuredStatement.Try guarded => guarded with
            {
                Body = RewriteBlock(guarded.Body, Clone(along), absorbed),
                Handler = RewriteBlock(guarded.Handler, Clone(along), absorbed)
            },
            _ => statement
        };

    private static SemanticStatement RewriteSemantic(
        SemanticStatement statement,
        Dictionary<int, Projection> along,
        HashSet<int> absorbed)
    {
        Observe(statement, along);
        return statement switch
        {
            SemanticStatement.Assign assign => assign with
            {
                Value = RewriteValue(assign.Value, along, absorbed)
            },
            SemanticStatement.Expression expression => expression with
            {
                Value = RewriteValue(expression.Value, along, absorbed)
            },
            SemanticStatement.Return returned => returned with
            {
                Value = returned.Value is null
                    ? null
                    : RewriteValue(returned.Value, along, absorbed)
            },
            SemanticStatement.Throw thrown => thrown with
            {
                Value = RewriteValue(thrown.Value, along, absorbed)
            },
            // 写入基址是这次写的目的地，不是读：t 被收成 x 之后，写进 t 的 store 不能变成写进 x。
            SemanticStatement.StoreIntrinsic store => store with
            {
                Arguments = store.Arguments
                    .Select((item, index) => index == StoreBase(store)
                        ? item
                        : RewriteValue(item, along, absorbed))
                    .ToImmutableArray()
            },
            SemanticStatement.ConditionalBranch branch => branch with
            {
                Condition = RewriteValue(branch.Condition, along, absorbed)
            },
            _ => statement
        };
    }

    private static void Observe(SemanticStatement statement, Dictionary<int, Projection> along)
    {
        Invalidate(statement, along, strict: false);
        if (statement is not SemanticStatement.Assign { Target: var target, Value: var value })
        {
            if (HasCall(statement))
            {
                DropImpure(along);
            }

            return;
        }

        if (target is SemanticExpression.Local local)
        {
            if (IsDefault(value))
            {
                along[local.Id] = new Projection();
                return;
            }

            if (HasCall(statement))
            {
                DropImpure(along);
            }

            along.Remove(local.Id);
            return;
        }

        if (!TryProjectedCopy(target, value, out var scratch, out var source)
            || source is SemanticExpression.Local same && same.Id == scratch.Id
            || !IsCopyableSource(source))
        {
            if (ScratchOf(target) is { } invalidated)
            {
                along.Remove(invalidated.Id);
            }

            return;
        }

        if (!along.TryGetValue(scratch.Id, out var projection))
        {
            return;
        }

        if (projection.Source is null)
        {
            along[scratch.Id] = projection with
            {
                Source = source,
                Impure = !IsPure(source)
            };
            return;
        }

        if (!SameSource(projection.Source, source))
        {
            along.Remove(scratch.Id);
        }
    }

    /// <summary>
    /// <c>t.f = x.f</c>，或沿同一串字段更深的 <c>t.a.b = x.a.b</c>（ShovelTool 的 <c>t.Scale.z = _inHandTransformData.Scale.z</c>：
    /// 返回整颗字段只剩一条深层 lane）：两边按同一串字段并行剥到 t 本身，剩下的就是来源 x。
    /// </summary>
    private static bool TryProjectedCopy(
        SemanticExpression target,
        SemanticExpression value,
        out SemanticExpression.Local scratch,
        out SemanticExpression source)
    {
        while (target is SemanticExpression.Field { IsStatic: false, Receiver: { } inner } written
            && value is SemanticExpression.Field { IsStatic: false, Receiver: { } from } copied
            && SameProjectedField(written, copied))
        {
            if (inner is SemanticExpression.Local local)
            {
                scratch = local;
                source = from;
                return true;
            }

            target = inner;
            value = from;
        }

        scratch = null!;
        source = null!;
        return false;
    }

    /// <summary>字段链（<c>t.f</c>、<c>t.a.b</c>）写进的那个局部。</summary>
    private static SemanticExpression.Local? ScratchOf(SemanticExpression target)
    {
        while (target is SemanticExpression.Field { IsStatic: false, Receiver: { } receiver })
        {
            if (receiver is SemanticExpression.Local local)
            {
                return local;
            }

            target = receiver;
        }

        return null;
    }

    private static SemanticExpression RewriteValue(
        SemanticExpression expression,
        IReadOnlyDictionary<int, Projection> along,
        HashSet<int> absorbed)
    {
        if (expression is SemanticExpression.Local local
            && along.TryGetValue(local.Id, out var projection)
            && projection.Source is { } source)
        {
            absorbed.Add(local.Id);
            return source;
        }

        return expression switch
        {
            SemanticExpression.Field field => field with
            {
                Receiver = RewriteFieldReceiver(field.Receiver, along, absorbed)
            },
            SemanticExpression.Call call => call with
            {
                Receiver = call.Receiver is { } receiver
                    ? RewriteValue(receiver, along, absorbed)
                    : null,
                Arguments = call.Arguments
                    .Select(item => RewriteValue(item, along, absorbed))
                    .ToImmutableArray()
            },
            SemanticExpression.Binary binary => binary with
            {
                Left = RewriteValue(binary.Left, along, absorbed),
                Right = RewriteValue(binary.Right, along, absorbed)
            },
            SemanticExpression.Unary unary => unary with
            {
                Operand = RewriteValue(unary.Operand, along, absorbed)
            },
            SemanticExpression.ArrayElement element => element with
            {
                Array = RewriteValue(element.Array, along, absorbed),
                Index = RewriteValue(element.Index, along, absorbed),
                Second = element.Second is { } second
                    ? RewriteValue(second, along, absorbed)
                    : null
            },
            SemanticExpression.RuntimeIntrinsic intrinsic => intrinsic with
            {
                Arguments = intrinsic.Arguments
                    .Select(item => RewriteValue(item, along, absorbed))
                    .ToImmutableArray()
            },
            SemanticExpression.NewObject created => created with
            {
                Arguments = created.Arguments
                    .Select(item => RewriteValue(item, along, absorbed))
                    .ToImmutableArray()
            },
            SemanticExpression.NewArray array => array.MapOperands(operand => RewriteValue(operand, along, absorbed)),
            _ => expression
        };
    }

    private static StructuredStatement.Block SweepDeadCopies(
        StructuredStatement.Block body,
        IReadOnlySet<int> absorbed)
    {
        if (absorbed.Count == 0)
        {
            return body;
        }

        var reads = new HashSet<int>();
        CollectValueReads(body, reads);
        var dead = absorbed.Where(id => !reads.Contains(id)).ToHashSet();
        return dead.Count == 0 ? body : Sweep(body, dead);
    }

    private static StructuredStatement.Block Sweep(
        StructuredStatement.Block block,
        IReadOnlySet<int> dead) =>
        StructuredStatementFactory.Block(
            block.Statements
                .Select(statement => Sweep(statement, dead))
                .OfType<StructuredStatement>());

    private static StructuredStatement? Sweep(StructuredStatement statement, IReadOnlySet<int> dead) =>
        statement switch
        {
            StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local local,
                    Value: var value
                }
            } when dead.Contains(local.Id) && IsDefault(value) => null,
            StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Assign
                {
                    Target: SemanticExpression.Field written,
                    Value: var spilled
                }
            } when ScratchOf(written) is { } scratch && dead.Contains(scratch.Id) && IsPureCopy(spilled) => null,
            // `ldp q,q / stp q,q` 把前几段整块抄进 scratch：scratch 已经收回来源，这次写也是死的。
            StructuredStatement.Semantic { Statement: SemanticStatement.StoreIntrinsic store }
                when IsCopyIntoScratch(store, out var copied) && dead.Contains(copied) => null,
            StructuredStatement.Block nested => Sweep(nested, dead),
            StructuredStatement.If conditional => new StructuredStatement.If(
                conditional.Condition,
                Sweep(conditional.Then, dead),
                conditional.Else is { } otherwise ? Sweep(otherwise, dead) : null,
                conditional.Evidence),
            StructuredStatement.While loop => loop with { Body = Sweep(loop.Body, dead) },
            StructuredStatement.DoWhile loop => loop with { Body = Sweep(loop.Body, dead) },
            StructuredStatement.For loop => loop with { Body = Sweep(loop.Body, dead) },
            StructuredStatement.Switch selection => selection with
            {
                Cases = selection.Cases
                    .Select(item => item with { Body = Sweep(item.Body, dead) })
                    .ToImmutableArray(),
                Default = Sweep(selection.Default, dead)
            },
            StructuredStatement.Try guarded => guarded with
            {
                Body = Sweep(guarded.Body, dead),
                Handler = Sweep(guarded.Handler, dead)
            },
            _ => statement
        };

    private static void CollectValueReads(StructuredStatement statement, HashSet<int> reads)
    {
        switch (statement)
        {
            case StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Assign assign
            }:
                CollectValueReads(assign.Value, reads);
                CollectAssignTargetReads(assign.Target, reads);
                break;
            case StructuredStatement.Semantic { Statement: SemanticStatement.StoreIntrinsic store }
                when IsCopyIntoScratch(store, out _):
                // 写进 scratch 的纯拷贝不算读 scratch。
                foreach (var (argument, index) in store.Arguments.Select((item, index) => (item, index)))
                {
                    if (index != StoreBase(store))
                    {
                        CollectValueReads(argument, reads);
                    }
                }

                break;
            case StructuredStatement.Semantic { Statement: { } semantic }:
                foreach (var expression in SemanticExpressionWalk.All(semantic))
                {
                    CollectLocal(expression, reads);
                }

                break;
            case StructuredStatement.Block block:
                foreach (var child in block.Statements)
                {
                    CollectValueReads(child, reads);
                }

                break;
            case StructuredStatement.If conditional:
                CollectValueReads(conditional.Condition, reads);
                CollectValueReads(conditional.Then, reads);
                if (conditional.Else is { } otherwise)
                {
                    CollectValueReads(otherwise, reads);
                }

                break;
            case StructuredStatement.While loop:
                CollectValueReads(loop.Condition, reads);
                CollectValueReads(loop.Body, reads);
                break;
            case StructuredStatement.DoWhile loop:
                CollectValueReads(loop.Condition, reads);
                CollectValueReads(loop.Body, reads);
                break;
            case StructuredStatement.For loop:
                CollectValueReads(loop.Initializer.Value, reads);
                CollectAssignTargetReads(loop.Initializer.Target, reads);
                CollectValueReads(loop.Condition, reads);
                CollectValueReads(loop.Iterator.Value, reads);
                CollectAssignTargetReads(loop.Iterator.Target, reads);
                CollectValueReads(loop.Body, reads);
                break;
            case StructuredStatement.Switch selection:
                CollectValueReads(selection.Selector, reads);
                foreach (var item in selection.Cases)
                {
                    foreach (var match in item.Matches)
                    {
                        CollectValueReads(match, reads);
                    }

                    CollectValueReads(item.Body, reads);
                }

                CollectValueReads(selection.Default, reads);
                break;
            case StructuredStatement.Try guarded:
                CollectValueReads(guarded.Body, reads);
                CollectValueReads(guarded.Handler, reads);
                break;
        }
    }

    private static void CollectValueReads(SemanticExpression expression, HashSet<int> reads)
    {
        foreach (var node in SemanticExpressionWalk.All(expression))
        {
            CollectLocal(node, reads);
        }
    }

    private static void CollectAssignTargetReads(SemanticExpression target, HashSet<int> reads)
    {
        if (target is SemanticExpression.Local)
        {
            return;
        }

        // 写进局部（或它深层的字段）不是读它。
        if (ScratchOf(target) is not null)
        {
            return;
        }

        CollectValueReads(target, reads);
    }

    private static void CollectLocal(SemanticExpression expression, HashSet<int> reads)
    {
        if (expression is SemanticExpression.Local local)
        {
            reads.Add(local.Id);
        }
    }

    private static Dictionary<int, Projection> Clone(Dictionary<int, Projection> along) =>
        new(along);

    /// <summary>
    /// 这句让哪些投影不再成立：
    /// <list type="bullet">
    /// <item>调用按引用拿走了投影局部或它的字段（<c>Vector3.OrthoNormalize(ref normal, ref tangent)</c>）：那是写，之后的 t 不再等于来源，
    /// 这次实参更不能换成来源（换了就成了改写来源）。metadata 标了 In 的形参（<c>Internal_LookRotation_Injected([In] ref Vector3 …)</c>）
    /// 被调方只读，与按值传一样。</item>
    /// <item>写了来源里读到的局部（<c>t.x = arr[i].x; i++; Use(t)</c>，含按引用传出、非拷贝的 store 写进局部）：来源再求值就是别的值。</item>
    /// <item>来源读的是堆（引用上的字段、数组元素、静态字段），这句又有调用或写堆：来源可能已经变了。<paramref name="strict"/> 为假时，
    /// 这句自己读 t 的代换发生在这句求值里、调用执行之前，照收。</item>
    /// </list>
    /// </summary>
    private static void Invalidate(SemanticStatement statement, Dictionary<int, Projection> along, bool strict)
    {
        if (along.Count == 0)
        {
            return;
        }

        var written = new HashSet<int>();
        if (statement is SemanticStatement.Assign { Target: var target } && StackRoot(target) is { } assigned)
        {
            written.Add(assigned);
        }

        if (statement is SemanticStatement.StoreIntrinsic store
            && !IsCopyIntoScratch(store, out _)
            && store.Arguments.Length > 0
            && IntoStack(store.Arguments[StoreBase(store)])
            && StackRoot(store.Arguments[StoreBase(store)]) is { } stored)
        {
            written.Add(stored);
            along.Remove(stored);
        }

        foreach (var call in SemanticExpressionWalk.All(statement).OfType<SemanticExpression.Call>())
        {
            if (call.ParameterTypes.IsDefaultOrEmpty)
            {
                continue;
            }

            for (var index = 0; index < call.Arguments.Length && index < call.ParameterTypes.Length; index++)
            {
                if (call.ParameterTypes[index] is TypeConstraint.ManagedByRef { Direction: not ByRefDirection.In }
                    && StackRoot(call.Arguments[index]) is { } passed)
                {
                    written.Add(passed);
                    along.Remove(passed);
                }
            }
        }

        var effects = HasCall(statement) || WritesHeap(statement);
        var mentioned = strict
            ? null
            : SemanticExpressionWalk.All(statement).OfType<SemanticExpression.Local>().Select(local => local.Id).ToHashSet();
        foreach (var (id, projection) in along.ToList())
        {
            if (projection.Source is not { } source)
            {
                continue;
            }

            if (SemanticExpressionWalk.All(source).OfType<SemanticExpression.Local>().Any(local => written.Contains(local.Id))
                || effects && ReadsHeap(source) && (mentioned is null || !mentioned.Contains(id)))
            {
                along.Remove(id);
            }
        }
    }

    /// <summary>嵌套语句里每一句（含条件、for 的初始化与步进）的效果；写到的局部本身的投影也作废。</summary>
    private static void InvalidateBy(StructuredStatement nested, Dictionary<int, Projection> along)
    {
        if (nested is StructuredStatement.Label)
        {
            along.Clear();
            return;
        }

        foreach (var statement in Inner(nested))
        {
            if (along.Count == 0)
            {
                return;
            }

            Invalidate(statement, along, strict: true);
            if (statement is SemanticStatement.Assign { Target: var target } && StackRoot(target) is { } root)
            {
                along.Remove(root);
            }
        }
    }

    private static IEnumerable<SemanticStatement> Inner(StructuredStatement statement) =>
        statement switch
        {
            StructuredStatement.Semantic semantic => [semantic.Statement],
            StructuredStatement.Block block => block.Statements.SelectMany(Inner),
            StructuredStatement.If conditional => Inner(conditional.Then)
                .Concat(conditional.Else is { } otherwise ? Inner(otherwise) : [])
                .Prepend(Probe(conditional.Condition)),
            StructuredStatement.While loop => Inner(loop.Body).Prepend(Probe(loop.Condition)),
            StructuredStatement.DoWhile loop => Inner(loop.Body).Append(Probe(loop.Condition)),
            StructuredStatement.For loop => Inner(loop.Body)
                .Prepend(Probe(loop.Condition))
                .Prepend(loop.Initializer)
                .Append(loop.Iterator),
            StructuredStatement.Switch selection => selection.Cases
                .SelectMany(item => item.Matches.Select(Probe).Concat(Inner(item.Body)))
                .Concat(Inner(selection.Default))
                .Prepend(Probe(selection.Selector)),
            StructuredStatement.Try guarded => Inner(guarded.Body).Concat(Inner(guarded.Handler)),
            // foreach 每圈调 MoveNext / Current，using 末尾调 Dispose：都按一次调用算，再加上体里的效果。
            StructuredStatement.ForEach loop => Inner(loop.Body)
                .Prepend(Probe(Opaque(loop.Evidence)))
                .Prepend(loop.Item is { } item ? new SemanticStatement.Assign(item, Opaque(loop.Evidence), loop.Evidence) : Probe(loop.Collection)),
            StructuredStatement.Using scope => Inner(scope.Body)
                .Prepend(new SemanticStatement.Assign(scope.Resource, scope.Initializer, scope.Evidence))
                .Append(Probe(Opaque(scope.Evidence))),
            _ => []
        };

    private static SemanticExpression Opaque(Khymics.Decompiler.Evidence.EvidenceSet evidence) =>
        new SemanticExpression.Call(null, "<opaque>", null, [], CallDispatch.Direct, new TypeConstraint.Unknown(evidence), evidence);

    private static SemanticStatement Probe(SemanticExpression value) =>
        new SemanticStatement.Expression(value, value.Evidence);

    /// <summary>写到的是哪个局部：局部本身，或它（值类型）身上的字段。引用上的字段写的是堆，不算。</summary>
    private static int? StackRoot(SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.Local local => local.Id,
            SemanticExpression.Field { IsStatic: false, Receiver: { Type: TypeConstraint.ManagedValue } receiver } => StackRoot(receiver),
            _ => null
        };

    /// <summary>store 的目的地是栈上的值类型局部（或它身上的字段）；写进引用、指针指向的地方是写堆。</summary>
    private static bool IntoStack(SemanticExpression destination) =>
        destination is SemanticExpression.Local { Type: TypeConstraint.ManagedValue }
        || destination is SemanticExpression.Field && StackRoot(destination) is not null;

    /// <summary>来源读堆：数组元素、静态字段、引用上的字段。值类型局部 / 形参身上的字段在栈上。</summary>
    private static bool ReadsHeap(SemanticExpression source) =>
        SemanticExpressionWalk.All(source).Any(item => item switch
        {
            SemanticExpression.ArrayElement => true,
            SemanticExpression.Field { IsStatic: true } => true,
            SemanticExpression.Field { Receiver: { } receiver } => receiver.Type is not TypeConstraint.ManagedValue,
            _ => false
        });

    /// <summary>写堆：store 进的不是栈上的值类型局部（往别的 scratch 里抄不算），或赋值目标不落在栈上的局部里。</summary>
    private static bool WritesHeap(SemanticStatement statement) =>
        statement switch
        {
            SemanticStatement.StoreIntrinsic store => store.Arguments.Length == 0 || !IntoStack(store.Arguments[StoreBase(store)]),
            SemanticStatement.Assign { Target: not SemanticExpression.Local } assign => StackRoot(assign.Target) is null,
            _ => false
        };

    private static bool IsDefault(SemanticExpression expression) =>
        expression is SemanticExpression.RuntimeIntrinsic
        {
            Name: "Default" or "Uninitialized"
        };

    private static bool SameProjectedField(
        SemanticExpression.Field left,
        SemanticExpression.Field right) =>
        string.Equals(left.Key.Name, right.Key.Name, StringComparison.Ordinal)
        && TypeKey.SameDefinition(left.Key.DeclaringType, right.Key.DeclaringType);

    private static bool SameSource(SemanticExpression? left, SemanticExpression? right) =>
        (left, right) switch
        {
            (null, null) => true,
            (null, _) or (_, null) => false,
            (SemanticExpression.Local first, SemanticExpression.Local second) =>
                first.Id == second.Id,
            (SemanticExpression.Parameter first, SemanticExpression.Parameter second) =>
                first.Index == second.Index,
            (SemanticExpression.Field first, SemanticExpression.Field second) =>
                string.Equals(first.Key.Name, second.Key.Name, StringComparison.Ordinal)
                && TypeKey.SameDefinition(first.Key.DeclaringType, second.Key.DeclaringType)
                && first.IsStatic == second.IsStatic
                && SameSource(first.Receiver, second.Receiver),
            (SemanticExpression.ArrayElement first, SemanticExpression.ArrayElement second) =>
                SameSource(first.Array, second.Array)
                && SameSource(first.Index, second.Index)
                && SameSource(first.Second, second.Second),
            (SemanticExpression.Unary first, SemanticExpression.Unary second) =>
                first.Operator == second.Operator
                && SameSource(first.Operand, second.Operand),
            (SemanticExpression.Constant first, SemanticExpression.Constant second) =>
                Equals(first.Value, second.Value),
            _ => false
        };

    private static bool IsCopyableSource(SemanticExpression expression)
    {
        if (expression is not (SemanticExpression.ArrayElement
            or SemanticExpression.Local
            or SemanticExpression.Parameter
            or SemanticExpression.Field))
        {
            return false;
        }

        return IsPure(expression) || IsArrayWithEvaluatedIndices(expression);
    }

    /// <summary>
    /// 矩形下标常先算完再抄字段。第二维内联进元素之后来源带调用，
    /// 但这次调用本来就在抄字段那一句求值，整颗折回去不增加次数。
    /// </summary>
    private static bool IsArrayWithEvaluatedIndices(SemanticExpression expression) =>
        expression is SemanticExpression.ArrayElement element
        && IsPure(element.Array)
        && IsEvaluatedIndex(element.Index)
        && (element.Second is null || IsEvaluatedIndex(element.Second));

    private static bool IsEvaluatedIndex(SemanticExpression expression) =>
        IsPure(expression)
        || expression is SemanticExpression.Call
        || expression is SemanticExpression.Unary unary && IsEvaluatedIndex(unary.Operand)
        || expression is SemanticExpression.Binary binary
            && IsEvaluatedIndex(binary.Left)
            && IsEvaluatedIndex(binary.Right);

    private static void DropImpure(Dictionary<int, Projection> along)
    {
        foreach (var id in along.Where(item => item.Value.Impure).Select(item => item.Key).ToList())
        {
            along.Remove(id);
        }
    }

    private static bool HasCall(SemanticStatement statement) =>
        SemanticExpressionWalk.All(statement).Any(item => item switch
        {
            SemanticExpression.Call call => !IsConversionOperator(call),
            SemanticExpression.NewObject or SemanticExpression.NewArray => true,
            _ => false
        });

    private static SemanticExpression? RewriteFieldReceiver(
        SemanticExpression? receiver,
        IReadOnlyDictionary<int, Projection> along,
        HashSet<int> absorbed)
    {
        if (receiver is null)
        {
            return null;
        }

        // 字段读仍挂在抄写局部上：t.g 在只抄了 t.f 时不能变成 x.g。
        if (receiver is SemanticExpression.Local projected
            && along.TryGetValue(projected.Id, out var bound)
            && bound.Source is not null)
        {
            return projected;
        }

        return RewriteValue(receiver, along, absorbed);
    }

    /// <summary>store 的写入基址：<c>(值…, 基址, 位移)</c> 是倒数第二个，<c>(值, 目标)</c> 是最后一个。</summary>
    private static int StoreBase(SemanticStatement.StoreIntrinsic store) =>
        store.Arguments.Length >= 3 ? store.Arguments.Length - 2 : store.Arguments.Length - 1;

    /// <summary>写进一个局部（scratch）、写入的值都是纯拷贝的 store。</summary>
    private static bool IsCopyIntoScratch(SemanticStatement.StoreIntrinsic store, out int scratch)
    {
        scratch = 0;
        var basis = StoreBase(store);
        if (basis < 1 || store.Arguments[basis] is not SemanticExpression.Local local)
        {
            return false;
        }

        for (var index = 0; index < basis; index++)
        {
            if (!IsPureCopy(store.Arguments[index]))
            {
                return false;
            }
        }

        scratch = local.Id;
        return true;
    }

    private static bool IsPureCopy(SemanticExpression expression)
    {
        if (expression is SemanticExpression.Unary unary)
        {
            return IsPureCopy(unary.Operand);
        }

        if (expression is not (SemanticExpression.Field
            or SemanticExpression.ArrayElement
            or SemanticExpression.Local
            or SemanticExpression.Parameter
            or SemanticExpression.Constant))
        {
            return false;
        }

        if (IsPure(expression))
        {
            return true;
        }

        var root = expression is SemanticExpression.Field { Receiver: { } receiver }
            ? receiver
            : expression;
        return IsArrayWithEvaluatedIndices(root);
    }

    private static bool IsPure(SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.Constant
                or SemanticExpression.Local
                or SemanticExpression.Parameter => true,
            SemanticExpression.Field field =>
                field.Receiver is null || IsPure(field.Receiver),
            SemanticExpression.ArrayElement element =>
                IsPure(element.Array)
                && IsPure(element.Index)
                && (element.Second is null || IsPure(element.Second)),
            SemanticExpression.Binary binary =>
                IsPure(binary.Left) && IsPure(binary.Right),
            SemanticExpression.Unary unary => IsPure(unary.Operand),
            SemanticExpression.Call call when IsConversionOperator(call) =>
                (call.Receiver is null || IsPure(call.Receiver))
                && call.Arguments.All(IsPure),
            _ => false
        };

    private static bool IsConversionOperator(SemanticExpression.Call call)
    {
        var name = call.Method?.Name ?? call.DisplayName;
        var dot = name.LastIndexOf('.');
        var simple = dot < 0 ? name : name[(dot + 1)..];
        return simple is "op_Implicit" or "op_Explicit"
            or "op_CheckedExplicit" or "op_UncheckedExplicit";
    }

    private readonly record struct Projection(SemanticExpression? Source = null, bool Impure = false);
}
