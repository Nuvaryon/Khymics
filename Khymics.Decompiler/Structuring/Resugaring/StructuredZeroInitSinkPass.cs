using System.Collections.Immutable;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 把清零占位（<c>v = Default()</c>，<c>.locals init</c> 与帧变量恢复在方法头写的）挪到同一块里第一次提到 v 的语句前面：
/// 中间的语句都不提 v，零值写没有副作用，挪过去值不变；声明也就落在用它的地方，不在方法头一字排开
/// （PathfindingArrowHandler 的 <c>Vector3 vector3 = default</c> 在第一句 <c>if (…) return;</c> 之前）。
/// 第一次提到 v 的是一次不读 v 的整颗赋值时，这句清零是死写，直接删。标签 / goto（别处可能跳进来）按提到了算，清零不越过它。
/// 第一次提到 v 的是循环、v 在这句清零与该循环之外再没被提到、且循环里每圈现写现用（<see cref="StructuredIterationFreshness"/>）时，
/// 清零挪进循环体开头接着沉：每圈先清零与只在循环前清一次读到的值相同（TrackSection 循环里逐字段写的 <c>Vector3</c>）。
/// </summary>
public sealed class StructuredZeroInitSinkPass : IStructuredResugaringPass
{
    public StructuredStatement.Block Rewrite(StructuredStatement.Block body, StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        return Block(body, StructuredExpressionWalk.CountLocals(body), CollectEscaped(body));
    }

    private static HashSet<int> CollectEscaped(StructuredStatement.Block body)
    {
        var escaped = new HashSet<int>();
        void PinRoot(SemanticExpression expr)
        {
            while (expr is SemanticExpression.Field { IsStatic: false, Receiver: { } rec })
            {
                expr = rec;
            }

            if (expr is SemanticExpression.Local l)
            {
                escaped.Add(l.Id);
            }
        }

        foreach (var node in StructuredExpressionWalk.All(body))
        {
            switch (node)
            {
                case SemanticExpression.AddressOf addr:
                    PinRoot(addr.Target);
                    break;
                case SemanticExpression.Unary unary when SemanticAliasing.IsAddressTakenUnary(unary) || SemanticAliasing.IsMutatingUnary(unary):
                    PinRoot(unary.Operand);
                    break;
                case SemanticExpression.Call call when !call.ParameterTypes.IsDefaultOrEmpty:
                    for (var i = 0; i < call.Arguments.Length && i < call.ParameterTypes.Length; i++)
                    {
                        if (call.ParameterTypes[i] is TypeConstraint.ManagedByRef { Direction: not ByRefDirection.In })
                        {
                            PinRoot(call.Arguments[i]);
                        }
                    }

                    if (call.StructureReturn is { } sret)
                    {
                        PinRoot(sret);
                    }

                    break;
                case SemanticExpression.NewObject created when !created.ParameterTypes.IsDefaultOrEmpty:
                    for (var i = 0; i < created.Arguments.Length && i < created.ParameterTypes.Length; i++)
                    {
                        if (created.ParameterTypes[i] is TypeConstraint.ManagedByRef { Direction: not ByRefDirection.In })
                        {
                            PinRoot(created.Arguments[i]);
                        }
                    }

                    break;
                case SemanticExpression.Lambda lambda:
                    foreach (var l in SemanticExpressionWalk.All(lambda).OfType<SemanticExpression.Local>())
                    {
                        escaped.Add(l.Id);
                    }

                    break;
            }
        }

        foreach (var sem in StructuredExpressionWalk.Semantics(body))
        {
            if (sem is SemanticStatement.StoreIntrinsic store)
            {
                foreach (var l in store.Arguments.Skip(1).SelectMany(SemanticExpressionWalk.All).OfType<SemanticExpression.Local>())
                {
                    escaped.Add(l.Id);
                }
            }
        }

        return escaped;
    }

    /// <param name="counts">整个方法体里每个局部被提到的次数（改写前算的；挪动不改次数，删掉的清零只会让它偏大，判据随之更保守）。</param>
    private static StructuredStatement.Block Block(
        StructuredStatement.Block block,
        IReadOnlyDictionary<int, int> counts,
        IReadOnlySet<int> aliased)
    {
        var statements = block.Statements.Select(statement => Statement(statement, counts, aliased)).ToList();
        for (var index = statements.Count - 1; index >= 0; index--)
        {
            if (statements[index] is not StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local local,
                        Value: SemanticExpression.RuntimeIntrinsic { Name: "Default" }
                    }
                } zero
                || aliased.Contains(local.Id))
            {
                continue;
            }

            var next = index + 1;
            while (next < statements.Count && !Mentions(statements[next], local.Id))
            {
                next++;
            }

            if (next >= statements.Count)
            {
                continue;
            }

            if (statements[next] is StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign { Target: SemanticExpression.Local overwritten, Value: var value }
                }
                && overwritten.Id == local.Id
                && !ReadsLocal(value, local.Id))
            {
                statements.RemoveAt(index);
                continue;
            }

            // 下一个提到 v 的是 if：条件不提 v、只有一臂提到、if 之后再也不提，就挪进那一臂接着沉
            // （另一臂上 v 根本不用，那条路上少一次清零无所谓）。循环不进：每圈都清零会改值。
            if (statements[next] is StructuredStatement.If conditional
                && !ReadsLocal(conditional.Condition, local.Id)
                && statements.Skip(next + 1).All(statement => !Mentions(statement, local.Id))
                && Branch(conditional, local.Id) is { } branch)
            {
                var sunk = Block(branch.Block with { Statements = branch.Block.Statements.Insert(0, zero) }, counts, aliased);
                statements[next] = branch.Then
                    ? conditional with { Then = sunk }
                    : conditional with { Else = sunk };
                statements.RemoveAt(index);
                continue;
            }

            // 下一个提到 v 的是循环，循环之外（除这句清零）再没提到 v，且每圈现写现用：挪进循环体开头接着沉。
            if (statements[next] is StructuredStatement.While or StructuredStatement.DoWhile or StructuredStatement.For or StructuredStatement.ForEach
                && !MentionsHeader(statements[next], local.Id)
                && counts.GetValueOrDefault(local.Id) == Occurrences(statements[next], local.Id) + 1
                && StructuredIterationFreshness.FreshEachIteration(statements[next], local.Id))
            {
                statements[next] = Enter(statements[next], zero, counts, aliased);
                statements.RemoveAt(index);
                continue;
            }

            if (next == index + 1)
            {
                continue;
            }

            statements.RemoveAt(index);
            statements.Insert(next - 1, zero);
        }

        return block with { Statements = [.. statements] };
    }

    private static StructuredStatement Statement(
        StructuredStatement statement,
        IReadOnlyDictionary<int, int> counts,
        IReadOnlySet<int> aliased) =>
        statement switch
        {
            StructuredStatement.Block block => Block(block, counts, aliased),
            StructuredStatement.If conditional => conditional with
            {
                Then = Block(conditional.Then, counts, aliased),
                Else = conditional.Else is { } otherwise ? Block(otherwise, counts, aliased) : null
            },
            StructuredStatement.While loop => loop with { Body = Block(loop.Body, counts, aliased) },
            StructuredStatement.DoWhile loop => loop with { Body = Block(loop.Body, counts, aliased) },
            StructuredStatement.For loop => loop with { Body = Block(loop.Body, counts, aliased) },
            StructuredStatement.ForEach loop => loop with { Body = Block(loop.Body, counts, aliased) },
            StructuredStatement.Using scope => scope with { Body = Block(scope.Body, counts, aliased) },
            StructuredStatement.Switch selection => selection with
            {
                Cases = [.. selection.Cases.Select(item => item with { Body = Block(item.Body, counts, aliased) })],
                Default = Block(selection.Default, counts, aliased)
            },
            StructuredStatement.Try guarded => guarded with
            {
                Body = Block(guarded.Body, counts, aliased),
                Handler = Block(guarded.Handler, counts, aliased),
                Catches = guarded.Catches.IsDefaultOrEmpty
                    ? guarded.Catches
                    : [.. guarded.Catches.Select(catchClause => catchClause with { Body = Block(catchClause.Body, counts, aliased) })],
                Finally = guarded.Finally is { } finallyBlock ? Block(finallyBlock, counts, aliased) : null
            },
            _ => statement
        };

    /// <summary>把清零放到循环体开头，再在体里接着沉。</summary>
    private static StructuredStatement Enter(
        StructuredStatement loop,
        StructuredStatement zero,
        IReadOnlyDictionary<int, int> counts,
        IReadOnlySet<int> aliased)
    {
        StructuredStatement.Block Prepend(StructuredStatement.Block body) =>
            Block(body with { Statements = body.Statements.Insert(0, zero) }, counts, aliased);

        return loop switch
        {
            StructuredStatement.While item => item with { Body = Prepend(item.Body) },
            StructuredStatement.DoWhile item => item with { Body = Prepend(item.Body) },
            StructuredStatement.For item => item with { Body = Prepend(item.Body) },
            StructuredStatement.ForEach item => item with { Body = Prepend(item.Body) },
            _ => loop
        };
    }

    private static bool MentionsHeader(StructuredStatement statement, int id) =>
        statement switch
        {
            StructuredStatement.While loop => ReadsLocal(loop.Condition, id),
            StructuredStatement.DoWhile loop => ReadsLocal(loop.Condition, id),
            StructuredStatement.For loop =>
                ReadsLocal(loop.Condition, id)
                || ReadsSemanticLocal(loop.Initializer, id)
                || (!loop.ExtraInitializers.IsDefaultOrEmpty && loop.ExtraInitializers.Any(init => ReadsSemanticLocal(init, id)))
                || ReadsSemanticLocal(loop.Iterator, id)
                || (!loop.ExtraIterators.IsDefaultOrEmpty && loop.ExtraIterators.Any(iter => ReadsSemanticLocal(iter, id))),
            StructuredStatement.ForEach loop => loop.Item?.Id == id || ReadsLocal(loop.Collection, id),
            _ => false
        };

    private static bool ReadsSemanticLocal(SemanticStatement statement, int id) =>
        SemanticExpressionWalk.All(statement).OfType<SemanticExpression.Local>().Any(local => local.Id == id);

    private static int Occurrences(StructuredStatement statement, int id) =>
        StructuredExpressionWalk.All(statement).Count(expression => expression is SemanticExpression.Local local && local.Id == id);

    private static bool Mentions(StructuredStatement statement, int id) =>
        StructuredExpressionWalk.All(statement).OfType<SemanticExpression.Local>().Any(local => local.Id == id)
        || HasHeaderLocal(statement, id)
        || StructuredLabels.ContainsJumpOrLabel(statement);

    private static bool HasHeaderLocal(StructuredStatement statement, int id) =>
        statement switch
        {
            StructuredStatement.ForEach forEach => forEach.Item?.Id == id || HasHeaderLocal(forEach.Body, id),
            StructuredStatement.Using scoped => scoped.Resource?.Id == id || HasHeaderLocal(scoped.Body, id),
            StructuredStatement.Try guarded =>
                guarded.Exception?.Id == id
                || (!guarded.Catches.IsDefaultOrEmpty && guarded.Catches.Any(catchClause => catchClause.Exception?.Id == id || HasHeaderLocal(catchClause.Body, id)))
                || HasHeaderLocal(guarded.Body, id)
                || HasHeaderLocal(guarded.Handler, id)
                || (guarded.Finally is { } finallyBlock && HasHeaderLocal(finallyBlock, id)),
            StructuredStatement.Block block => block.Statements.Any(child => HasHeaderLocal(child, id)),
            StructuredStatement.If conditional => HasHeaderLocal(conditional.Then, id) || (conditional.Else is { } els && HasHeaderLocal(els, id)),
            StructuredStatement.While loop => HasHeaderLocal(loop.Body, id),
            StructuredStatement.DoWhile loop => HasHeaderLocal(loop.Body, id),
            StructuredStatement.For loop => HasHeaderLocal(loop.Body, id),
            StructuredStatement.Switch selection =>
                selection.Cases.Any(arm => HasHeaderLocal(arm.Body, id)) || HasHeaderLocal(selection.Default, id),
            _ => false
        };

    /// <summary>if 里只有一臂提到 v 时返回那一臂（Then 为真表示 then 臂）。</summary>
    private static (StructuredStatement.Block Block, bool Then)? Branch(StructuredStatement.If conditional, int id)
    {
        var then = Mentions(conditional.Then, id);
        var otherwise = conditional.Else is { } elseBlock && Mentions(elseBlock, id);
        return (then, otherwise) switch
        {
            (true, false) => (conditional.Then, true),
            (false, true) => (conditional.Else!, false),
            _ => null
        };
    }

    private static bool ReadsLocal(SemanticExpression expression, int id) =>
        SemanticExpressionWalk.All(expression).OfType<SemanticExpression.Local>().Any(local => local.Id == id);
}
