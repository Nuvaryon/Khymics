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
        return Block(body, StructuredExpressionWalk.CountLocals(body));
    }

    /// <param name="counts">整个方法体里每个局部被提到的次数（改写前算的；挪动不改次数，删掉的清零只会让它偏大，判据随之更保守）。</param>
    private static StructuredStatement.Block Block(StructuredStatement.Block block, IReadOnlyDictionary<int, int> counts)
    {
        var statements = block.Statements.Select(statement => Statement(statement, counts)).ToList();
        for (var index = statements.Count - 1; index >= 0; index--)
        {
            if (statements[index] is not StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local local,
                        Value: SemanticExpression.RuntimeIntrinsic { Name: "Default" }
                    }
                } zero)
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
                var sunk = Block(branch.Block with { Statements = branch.Block.Statements.Insert(0, zero) }, counts);
                statements[next] = branch.Then
                    ? conditional with { Then = sunk }
                    : conditional with { Else = sunk };
                statements.RemoveAt(index);
                continue;
            }

            // 下一个提到 v 的是循环，循环之外（除这句清零）再没提到 v，且每圈现写现用：挪进循环体开头接着沉。
            if (statements[next] is StructuredStatement.While or StructuredStatement.DoWhile or StructuredStatement.For or StructuredStatement.ForEach
                && counts.GetValueOrDefault(local.Id) == Occurrences(statements[next], local.Id) + 1
                && StructuredIterationFreshness.FreshEachIteration(statements[next], local.Id))
            {
                statements[next] = Enter(statements[next], zero, counts);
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

    private static StructuredStatement Statement(StructuredStatement statement, IReadOnlyDictionary<int, int> counts) =>
        statement switch
        {
            StructuredStatement.Block block => Block(block, counts),
            StructuredStatement.If conditional => conditional with
            {
                Then = Block(conditional.Then, counts),
                Else = conditional.Else is { } otherwise ? Block(otherwise, counts) : null
            },
            StructuredStatement.While loop => loop with { Body = Block(loop.Body, counts) },
            StructuredStatement.DoWhile loop => loop with { Body = Block(loop.Body, counts) },
            StructuredStatement.For loop => loop with { Body = Block(loop.Body, counts) },
            StructuredStatement.ForEach loop => loop with { Body = Block(loop.Body, counts) },
            StructuredStatement.Using scope => scope with { Body = Block(scope.Body, counts) },
            StructuredStatement.Switch selection => selection with
            {
                Cases = [.. selection.Cases.Select(item => item with { Body = Block(item.Body, counts) })],
                Default = Block(selection.Default, counts)
            },
            StructuredStatement.Try guarded => guarded with { Body = Block(guarded.Body, counts), Handler = Block(guarded.Handler, counts) },
            _ => statement
        };

    /// <summary>把清零放到循环体开头，再在体里接着沉。</summary>
    private static StructuredStatement Enter(StructuredStatement loop, StructuredStatement zero, IReadOnlyDictionary<int, int> counts)
    {
        StructuredStatement.Block Prepend(StructuredStatement.Block body) =>
            Block(body with { Statements = body.Statements.Insert(0, zero) }, counts);

        return loop switch
        {
            StructuredStatement.While item => item with { Body = Prepend(item.Body) },
            StructuredStatement.DoWhile item => item with { Body = Prepend(item.Body) },
            StructuredStatement.For item => item with { Body = Prepend(item.Body) },
            StructuredStatement.ForEach item => item with { Body = Prepend(item.Body) },
            _ => loop
        };
    }

    private static int Occurrences(StructuredStatement statement, int id) =>
        StructuredExpressionWalk.All(statement).Count(expression => expression is SemanticExpression.Local local && local.Id == id);

    private static bool Mentions(StructuredStatement statement, int id) =>
        StructuredExpressionWalk.All(statement).OfType<SemanticExpression.Local>().Any(local => local.Id == id)
        || ContainsJump(statement);

    /// <summary>嵌套里的标签 / goto：别处可能跳进来或跳出去，按提到了算（停在它前面）。</summary>
    private static bool ContainsJump(StructuredStatement statement) =>
        statement switch
        {
            StructuredStatement.Label or StructuredStatement.Goto => true,
            StructuredStatement.Block block => block.Statements.Any(ContainsJump),
            StructuredStatement.If conditional => ContainsJump(conditional.Then) || conditional.Else is { } otherwise && ContainsJump(otherwise),
            StructuredStatement.While loop => ContainsJump(loop.Body),
            StructuredStatement.DoWhile loop => ContainsJump(loop.Body),
            StructuredStatement.For loop => ContainsJump(loop.Body),
            StructuredStatement.ForEach loop => ContainsJump(loop.Body),
            StructuredStatement.Using scope => ContainsJump(scope.Body),
            StructuredStatement.Switch selection => selection.Cases.Any(item => ContainsJump(item.Body)) || ContainsJump(selection.Default),
            StructuredStatement.Try guarded => ContainsJump(guarded.Body) || ContainsJump(guarded.Handler),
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
