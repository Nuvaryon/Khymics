using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 汇合处的第二层拷贝：<c>T t; if (c) { t = a; } else { t = b; } x = t;</c> 就是两臂直接写 x。
/// 公共尾巴（LLVM 抄进几条路的 <c>x.Equals(y)</c>）一层层并回来时，每并一层多一个汇合局部，外层的 if 也因为臂里多了这一句而成不了 else-if 链。
/// 条件：t 除了这句拷贝只出现在紧挨着的这条 if 里；落得出去的路都写过 t；x 不出现在 if 里（否则改写之后的写会让它的读看到新值）；两边类型相同。
/// </summary>
public sealed class StructuredJoinTempPass : IStructuredResugaringPass
{
    public StructuredStatement.Block Rewrite(StructuredStatement.Block body, StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        var mentions = new Dictionary<int, int>();
        Count(body, mentions);
        return Block(body, mentions);
    }

    private static void Count(StructuredStatement statement, Dictionary<int, int> mentions) =>
        StructuredExpressionMap.Map(statement, expression =>
        {
            if (expression is SemanticExpression.Local local)
            {
                mentions[local.Id] = mentions.GetValueOrDefault(local.Id) + 1;
            }

            return expression;
        });

    private static StructuredStatement.Block Block(StructuredStatement.Block block, Dictionary<int, int> mentions)
    {
        var statements = block.Statements.Select(statement => Nested(statement, mentions)).ToList();
        for (var index = 1; index < statements.Count; index++)
        {
            if (statements[index] is not StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local target,
                        Value: SemanticExpression.Local temporary
                    }
                }
                || target.Id == temporary.Id
                || !TypeConstraintShape.Same(target.Type, temporary.Type)
                || statements[index - 1] is not StructuredStatement.If joined
                || !DefinitelyWrites(joined, temporary.Id))
            {
                continue;
            }

            var inside = new Dictionary<int, int>();
            Count(joined, inside);
            var declaration = statements.Take(index - 1).ToList().FindLastIndex(statement => IsDeclarationOf(statement, temporary.Id));
            if (inside.ContainsKey(target.Id)
                || mentions.GetValueOrDefault(temporary.Id) != inside.GetValueOrDefault(temporary.Id) + 1 + (declaration >= 0 ? 1 : 0)
                || StructuredExpressionWalk.All(joined).Any(node => node is SemanticExpression.Lambda))
            {
                continue;
            }

            statements[index - 1] = StructuredExpressionMap.Map(joined, expression =>
                expression is SemanticExpression.Local { Id: var id } && id == temporary.Id ? target : expression);
            statements.RemoveAt(index);
            if (declaration >= 0)
            {
                statements.RemoveAt(declaration);
                index--;
            }

            index--;
        }

        return statements.SequenceEqual(block.Statements) ? block : block with { Statements = [.. statements] };
    }

    private static bool IsDeclarationOf(StructuredStatement statement, int id) =>
        statement is StructuredStatement.Semantic
        {
            Statement: SemanticStatement.Assign
            {
                Target: SemanticExpression.Local { Id: var target },
                Value: SemanticExpression.RuntimeIntrinsic { Name: "Uninitialized" }
            }
        } && target == id;

    /// <summary>这句走完还落得出去的话，一定写过这个局部（转移走的路不算）。</summary>
    private static bool DefinitelyWrites(StructuredStatement statement, int id) =>
        statement switch
        {
            StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var written } } } => written == id,
            StructuredStatement.If { Else: { } otherwise } conditional => DefinitelyWrites(conditional.Then, id) && DefinitelyWrites(otherwise, id),
            StructuredStatement.Block block => block.Statements.Any(item => DefinitelyWrites(item, id) || StructuredContinuation.AlwaysTransfers(item)),
            _ => StructuredContinuation.AlwaysTransfers(statement)
        };

    private static StructuredStatement Nested(StructuredStatement statement, Dictionary<int, int> mentions) =>
        statement switch
        {
            StructuredStatement.Block nested => Block(nested, mentions),
            StructuredStatement.If conditional => conditional with
            {
                Then = Block(conditional.Then, mentions),
                Else = conditional.Else is { } otherwise ? Block(otherwise, mentions) : null
            },
            StructuredStatement.While loop => loop with { Body = Block(loop.Body, mentions) },
            StructuredStatement.DoWhile loop => loop with { Body = Block(loop.Body, mentions) },
            StructuredStatement.For loop => loop with { Body = Block(loop.Body, mentions) },
            StructuredStatement.ForEach loop => loop with { Body = Block(loop.Body, mentions) },
            StructuredStatement.Using scope => scope with { Body = Block(scope.Body, mentions) },
            StructuredStatement.Switch selection => selection with
            {
                Cases = [.. selection.Cases.Select(item => item with { Body = Block(item.Body, mentions) })],
                Default = Block(selection.Default, mentions)
            },
            StructuredStatement.Try guarded => guarded with
            {
                Body = Block(guarded.Body, mentions),
                Handler = Block(guarded.Handler, mentions)
            },
            _ => statement
        };
}
