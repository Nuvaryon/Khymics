using System.Collections.Immutable;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

public static partial class AccessPathFolding
{
    /// <summary>
    /// clang 尾合并：两条路各算一个地址，汇合块里只剩一次 <c>t = load(L)</c>，L 是写多次的局部。
    /// 每条前驱里 L 的定义都解得出托管左值时，把读提到各前驱末尾（<c>t = this.f</c> /
    /// <c>t = arr[i]</c>），汇合块里的读删掉。
    ///
    /// 等价前提：前驱都无条件直落汇合块、异常后继相同；汇合块在读之前只有纯局部赋值；
    /// 前驱里 L 的定义之后到块尾不改它引用的局部，也没有访存 / 调用。任何一条不满足就整处放弃。
    /// </summary>
    private static SemanticMethod SinkMergedLoads(SemanticMethod method, AccessPathResolver resolver, ref int folded)
    {
        if (method.Blocks.Any(block => block.Statements.Any(s => s is SemanticStatement.IndirectBranch)))
        {
            return method;
        }

        var facts = new AccessPathFacts(method);
        var evaluator = new AddressEvaluator(facts);
        var cursors = ArrayAddressing.CollectByteCursors(method);
        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var predecessors = Predecessors(method, out var exceptional);
        var changed = false;
        foreach (var join in method.Blocks)
        {
            if (join.Id == method.EntryBlockId
                || exceptional.Contains(join.Id)
                || !predecessors.TryGetValue(join.Id, out var preds)
                || preds.Contains(join.Id)
                || FindMergedLoad(blocks[join.Id], facts) is not { } found)
            {
                continue;
            }

            var (index, target, load, address) = found;
            if (LoadOffset(load) is not { } offset)
            {
                continue;
            }

            var inserts = new Dictionary<int, SemanticStatement>();
            foreach (var predId in preds)
            {
                if (ResolveAtPredecessorEnd(
                        blocks[predId], blocks[join.Id], address, offset, load.Type, load.AccessWidth, load.Evidence,
                        [LocalKey(target)], target.Id, evaluator, resolver, cursors) is not { } lvalue)
                {
                    inserts.Clear();
                    break;
                }

                inserts[predId] = new SemanticStatement.Assign(target, lvalue, load.Evidence);
            }

            if (inserts.Count != preds.Count)
            {
                continue;
            }

            foreach (var (predId, assign) in inserts)
            {
                var pred = blocks[predId];
                blocks[predId] = pred with { Statements = pred.Statements.Insert(pred.Statements.Length - 1, assign) };
            }

            var current = blocks[join.Id];
            blocks[join.Id] = current with { Statements = current.Statements.RemoveAt(index) };
            folded++;
            changed = true;
        }

        return changed ? WithBlocks(method, method.Blocks.Select(block => blocks[block.Id])) : method;
    }

    private static (int Index, SemanticExpression.Local Target, SemanticExpression.RuntimeIntrinsic Load, SemanticExpression.Local Address)?
        FindMergedLoad(SemanticBlock block, AccessPathFacts facts)
    {
        for (var index = 0; index < block.Statements.Length; index++)
        {
            var statement = block.Statements[index];
            if (statement is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local target,
                    Value: SemanticExpression.RuntimeIntrinsic
                    {
                        Name: "load.unknown",
                        Arguments: [SemanticExpression.Local address, ..]
                    } load
                }
                && load.Arguments.Length <= 2
                && facts.AssignCount(address.Id) >= 2
                && target.Id != address.Id
                && block.Statements.Take(index).All(prior => IsQuietLocalAssign(prior, target.Id, address.Id)))
            {
                return (index, target, load, address);
            }

            if (!IsQuietLocalAssign(statement, -1, -1))
            {
                break;
            }
        }

        return null;
    }

    /// <summary>纯局部赋值：目标是普通值/引用局部（非 ManagedByRef）、值里没有调用 / intrinsic / 访存 / 分配 / 除零运算，不写 <paramref name="a"/> / <paramref name="b"/>、也不读它们。</summary>
    private static bool IsQuietLocalAssign(SemanticStatement statement, int a, int b) =>
        statement is SemanticStatement.Assign { Target: SemanticExpression.Local { Type: not TypeConstraint.ManagedByRef } local, Value: var value }
        && local.Id != a && local.Id != b
        && IsRelocatable(value)
        && !SemanticExpressionWalk.All(value).Any(item => item is SemanticExpression.Local read && (read.Id == a || read.Id == b));

    private static bool IsRelocatable(SemanticExpression value) =>
        !SemanticExpressionWalk.All(value).Any(item => item switch
        {
            SemanticExpression.Call or SemanticExpression.NewObject or SemanticExpression.NewArray
                or SemanticExpression.Lambda or SemanticExpression.Await or SemanticExpression.Unknown
                or SemanticExpression.Dereference or SemanticExpression.StackAlloc
                or SemanticExpression.Field or SemanticExpression.ArrayElement => true,
            SemanticExpression.Binary { Operator: "/" or "%" or "/u" or "%u" } => true,
            SemanticExpression.RuntimeIntrinsic { Name: not ("ptr.add" or "arm64.add" or "ptr.subtract" or "arm64.sub") } => true,
            _ => false
        });

    private static string? LocalKey(SemanticExpression expression) => expression switch
    {
        SemanticExpression.Local local => "l" + local.Id,
        SemanticExpression.Parameter parameter => "p" + parameter.Index,
        _ => null
    };

    private static Dictionary<int, List<int>> Predecessors(SemanticMethod method, out HashSet<int> exceptional)
    {
        var result = new Dictionary<int, List<int>>();
        exceptional = [];
        foreach (var block in method.Blocks)
        {
            var targets = block.Statements.LastOrDefault() switch
            {
                SemanticStatement.Branch branch => [branch.TargetBlock],
                SemanticStatement.ConditionalBranch conditional => new[] { conditional.TrueBlock, conditional.FalseBlock },
                _ => Array.Empty<int>()
            };
            foreach (var target in targets.Distinct())
            {
                if (!result.TryGetValue(target, out var list))
                {
                    result[target] = list = [];
                }

                list.Add(block.Id);
            }

            exceptional.UnionWith(block.ExceptionSuccessors);
        }

        return result;
    }
}
