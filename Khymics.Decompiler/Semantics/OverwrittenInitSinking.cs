using System.Collections.Immutable;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

public sealed record OverwrittenInitSinkingResult(SemanticMethod Method, int Folded);

/// <summary>
/// 把「先写一个常量初值，成功路径再覆盖」沉到失败路径。
///
/// il2cpp 对 <c>out</c> 参数常是先 <c>pos = zero</c> 再在命中时覆盖。源码是失败才写
/// <c>Vector3.zero</c>。只在初值无副作用、失败出口唯一、成功路径先写后读时才动。
/// </summary>
public static class OverwrittenInitSinking
{
    public static OverwrittenInitSinkingResult Apply(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var definitions = SemanticDefinitions.Collect(method);
        var rewritten = new Dictionary<int, SemanticBlock>();
        var folded = 0;
        foreach (var block in method.Blocks)
        {
            var current = rewritten.GetValueOrDefault(block.Id, block);
            if (!TrySink(current, blocks, definitions, out var next, out var fail))
            {
                continue;
            }

            rewritten[current.Id] = next;
            rewritten[fail.Id] = fail;
            folded++;
        }

        return folded == 0
            ? new OverwrittenInitSinkingResult(method, 0)
            : new OverwrittenInitSinkingResult(
                SemanticReachability.KeepReachable(method, rewritten),
                folded);
    }

    private static bool TrySink(
        SemanticBlock block,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticBlock next,
        out SemanticBlock fail)
    {
        next = block;
        fail = block;
        for (var index = 0; index < block.Statements.Length; index++)
        {
            if (block.Statements[index] is not SemanticStatement.Assign
                {
                    Target: { } target,
                    Value: var value,
                    Evidence: var evidence
                }
                || !IsInit(value, definitions)
                || ReadsTarget(block.Statements.Skip(index + 1), target)
                    || !TryBranchAfter(
                    block,
                    index,
                    target,
                    blocks,
                    out var trueBlock,
                    out var falseBlock)
                || !TryClassify(
                    trueBlock,
                    falseBlock,
                    target,
                    blocks,
                    out var failId,
                    out var successId)
                || failId == successId
                || !blocks.TryGetValue(failId, out var failBlock))
            {
                continue;
            }

            var init = PeelInit(value, definitions);
            var remaining = block.Statements.RemoveAt(index);
            next = new SemanticBlock(block.Id, remaining, block.ExceptionSuccessors);
            fail = new SemanticBlock(
                failBlock.Id,
                failBlock.Statements.Insert(
                    0,
                    new SemanticStatement.Assign(target, init, evidence)),
                failBlock.ExceptionSuccessors);
            return true;
        }

        return false;
    }

    private static bool TryBranchAfter(
        SemanticBlock block,
        int assignIndex,
        SemanticExpression target,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        out int trueBlock,
        out int falseBlock)
    {
        trueBlock = falseBlock = 0;
        var rest = block.Statements.Skip(assignIndex + 1).ToList();
        if (rest.Count == 0)
        {
            return false;
        }

        if (rest.Last() is SemanticStatement.ConditionalBranch here
            && !ReadsTarget(rest.SkipLast(1), target))
        {
            trueBlock = here.TrueBlock;
            falseBlock = here.FalseBlock;
            return true;
        }

        if (rest.Last() is not SemanticStatement.Branch jump
            || rest.SkipLast(1).Any(statement =>
                statement is SemanticStatement.ConditionalBranch || Reads(statement, target)))
        {
            return false;
        }

        var seen = new HashSet<int> { block.Id };
        var current = jump.TargetBlock;
        while (seen.Add(current) && blocks.TryGetValue(current, out var next))
        {
            if (next.Statements.LastOrDefault() is SemanticStatement.ConditionalBranch branch
                && !ReadsTarget(next.Statements.SkipLast(1), target))
            {
                trueBlock = branch.TrueBlock;
                falseBlock = branch.FalseBlock;
                return true;
            }

            if (next.Statements.Length == 1
                && next.Statements[0] is SemanticStatement.Branch trampoline)
            {
                current = trampoline.TargetBlock;
                continue;
            }

            return false;
        }

        return false;
    }

    private static bool TryClassify(
        int trueBlock,
        int falseBlock,
        SemanticExpression target,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        out int failId,
        out int successId)
    {
        failId = successId = 0;
        var results = new Dictionary<int, bool>();
        if (!Walk(trueBlock, overwritten: false, target, blocks, results, new HashSet<(int, bool)>())
            || !Walk(falseBlock, overwritten: false, target, blocks, results, new HashSet<(int, bool)>()))
        {
            return false;
        }

        var fails = results.Where(entry => !entry.Value).Select(entry => entry.Key).Distinct().ToList();
        var successes = results.Where(entry => entry.Value).Select(entry => entry.Key).Distinct().ToList();
        if (fails.Count != 1 || successes.Count == 0 || fails.Intersect(successes).Any())
        {
            return false;
        }

        failId = fails[0];
        successId = successes[0];
        return true;
    }

    private static bool Walk(
        int blockId,
        bool overwritten,
        SemanticExpression target,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        Dictionary<int, bool> results,
        HashSet<(int Block, bool Overwritten)> seen)
    {
        if (!seen.Add((blockId, overwritten)) || !blocks.TryGetValue(blockId, out var block))
        {
            return seen.Contains((blockId, overwritten));
        }

        foreach (var statement in block.Statements)
        {
            if (!overwritten && Reads(statement, target))
            {
                return false;
            }

            if (Writes(statement, target))
            {
                overwritten = true;
            }

            switch (statement)
            {
                case SemanticStatement.Return:
                    return Record(blockId, overwritten, results);
                case SemanticStatement.ConditionalBranch branch:
                    return Walk(branch.TrueBlock, overwritten, target, blocks, results, seen)
                        && Walk(branch.FalseBlock, overwritten, target, blocks, results, seen);
                case SemanticStatement.Branch jump:
                    return Walk(jump.TargetBlock, overwritten, target, blocks, results, seen);
                case SemanticStatement.IndirectBranch:
                    return false;
            }
        }

        return true;
    }

    private static bool Record(int blockId, bool overwritten, Dictionary<int, bool> results)
    {
        if (results.TryGetValue(blockId, out var existing))
        {
            return existing == overwritten;
        }

        results[blockId] = overwritten;
        return true;
    }

    private static bool ReadsTarget(IEnumerable<SemanticStatement> statements, SemanticExpression target) =>
        statements.Any(statement => Reads(statement, target));

    private static bool Reads(SemanticStatement statement, SemanticExpression target) =>
        statement switch
        {
            SemanticStatement.Assign assign => Mentions(assign.Value, target)
                || assign.Target is not SemanticExpression.Local
                    and not SemanticExpression.Parameter
                    && Mentions(assign.Target, target),
            _ => SemanticExpressionWalk.All(statement).Any(item => SameTarget(item, target))
        };

    private static bool Writes(SemanticStatement statement, SemanticExpression target) =>
        statement is SemanticStatement.Assign assign && SameTarget(assign.Target, target);

    private static bool Mentions(SemanticExpression expression, SemanticExpression target) =>
        SemanticExpressionWalk.All(expression).Any(item => SameTarget(item, target));

    private static bool SameTarget(SemanticExpression left, SemanticExpression right) =>
        (left, right) switch
        {
            (SemanticExpression.Local first, SemanticExpression.Local second) =>
                first.Id == second.Id,
            (SemanticExpression.Parameter first, SemanticExpression.Parameter second) =>
                first.Index == second.Index,
            _ => false
        };

    private static bool IsInit(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var current = PeelInit(expression, definitions);
        return current is SemanticExpression.Constant { Value: { } value }
                && value is 0 or 0L or 0UL or 0f or 0d or 0u or false
            || current is SemanticExpression.Field { IsStatic: true, Key.Name: "zero" or "zeroVector" or "Zero" };
    }

    private static SemanticExpression PeelInit(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var current = expression;
        var seen = new HashSet<int>();
        while (current is SemanticExpression.Local local
            && seen.Add(local.Id)
            && definitions.TryGetValue(local.Id, out var definition))
        {
            current = definition;
        }

        return current;
    }
}
