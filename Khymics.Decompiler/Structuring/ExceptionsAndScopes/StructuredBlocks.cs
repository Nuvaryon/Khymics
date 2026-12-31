using System.Collections.Immutable;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 归约器按区域包一层裸 <c>Block</c>。switch 和它后面的汇合标签常被隔开，
/// 相邻判断只看同一层。摊平这些包装不改变控制流，也不依赖 Unity /
/// metadata 版本。
/// </summary>
internal static class StructuredBlocks
{
    /// <summary>一句直接含的子块（裸块本身、if 两臂、循环 / using 体、switch 各臂与 default、try 体与处理块），按出现顺序。</summary>
    public static IEnumerable<StructuredStatement.Block> Children(StructuredStatement statement) =>
        statement switch
        {
            StructuredStatement.Block block => [block],
            StructuredStatement.If { Else: { } otherwise } conditional => [conditional.Then, otherwise],
            StructuredStatement.If conditional => [conditional.Then],
            StructuredStatement.While loop => [loop.Body],
            StructuredStatement.DoWhile loop => [loop.Body],
            StructuredStatement.For loop => [loop.Body],
            StructuredStatement.ForEach loop => [loop.Body],
            StructuredStatement.Using resource => [resource.Body],
            StructuredStatement.Switch selection => [.. selection.Cases.Select(item => item.Body), selection.Default],
            StructuredStatement.Try guarded => TryBlocks(guarded),
            _ => []
        };

    private static IEnumerable<StructuredStatement.Block> TryBlocks(StructuredStatement.Try guarded)
    {
        yield return guarded.Body;
        if (!guarded.Catches.IsDefaultOrEmpty)
        {
            foreach (var clause in guarded.Catches)
            {
                yield return clause.Body;
            }

            if (guarded.EffectiveFinally is { } finallyBlock)
            {
                yield return finallyBlock;
            }

            yield break;
        }

        yield return guarded.Handler;
        if (guarded.Finally is { } combinedFinally && !ReferenceEquals(combinedFinally, guarded.Handler))
        {
            yield return combinedFinally;
        }
    }

    public static StructuredStatement.Block Flatten(StructuredStatement.Block block)
    {
        var output = new List<StructuredStatement>(block.Statements.Length);
        foreach (var statement in block.Statements)
        {
            // 只重写一次：每层嵌套都重写两遍会让深 if 链的开销按 2^深度 增长，
            // switch 臂内联出几十层 if 之后就再也跑不完。
            var rewritten = Rewrite(statement);
            if (rewritten is StructuredStatement.Block nested)
            {
                output.AddRange(nested.Statements);
                continue;
            }

            output.Add(rewritten);
        }

        return StructuredStatementFactory.Block(output);
    }

    private static StructuredStatement Rewrite(StructuredStatement statement) => statement switch
    {
        StructuredStatement.Block block => Flatten(block),
        StructuredStatement.If conditional => conditional with
        {
            Then = Flatten(conditional.Then),
            Else = conditional.Else is null ? null : Flatten(conditional.Else)
        },
        StructuredStatement.While loop => loop with { Body = Flatten(loop.Body) },
        StructuredStatement.DoWhile loop => loop with { Body = Flatten(loop.Body) },
        StructuredStatement.For loop => loop with { Body = Flatten(loop.Body) },
        StructuredStatement.ForEach loop => loop with { Body = Flatten(loop.Body) },
        StructuredStatement.Using resource => resource with { Body = Flatten(resource.Body) },
        StructuredStatement.Switch selection => selection with
        {
            Cases = [.. selection.Cases.Select(item => item with { Body = Flatten(item.Body) })],
            Default = Flatten(selection.Default)
        },
        StructuredStatement.Try guarded => guarded with
        {
            Body = Flatten(guarded.Body),
            Handler = Flatten(guarded.Handler),
            Catches = guarded.Catches.IsDefaultOrEmpty
                ? guarded.Catches
                : [.. guarded.Catches.Select(clause => clause with { Body = Flatten(clause.Body) })],
            Finally = guarded.Finally is { } finallyBlock ? Flatten(finallyBlock) : null
        },
        _ => statement
    };
}
