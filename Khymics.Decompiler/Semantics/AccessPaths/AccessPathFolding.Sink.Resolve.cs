using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

public static partial class AccessPathFolding
{
    /// <summary>
    /// clang 尾合并的写：两条路各算一个地址，汇合块里只剩一次 <c>store(v, L)</c>。每条前驱里 L 的定义都解得出
    /// 托管左值时，把写提到各前驱末尾。比读多两条前提：汇合块在写之前不读写内存（写不能越过读）；
    /// 写入值引用的局部在那段前缀里不被改。
    /// </summary>
    private static SemanticMethod SinkMergedStores(SemanticMethod method, AccessPathResolver resolver, ref int folded)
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
                || FindMergedStore(blocks[join.Id], facts) is not { } found)
            {
                continue;
            }

            var (index, store, value, address, offset) = found;
            var valueLeaves = SemanticExpressionWalk.All(value).Select(LocalKey).Where(key => key is not null).ToList();
            var inserts = new Dictionary<int, SemanticStatement>();
            foreach (var predId in preds)
            {
                if (ResolveAtPredecessorEnd(
                        blocks[predId], blocks[join.Id], address, offset, StoreAccessOf(value), store.AccessWidth, store.Evidence,
                        valueLeaves, -1, evaluator, resolver, cursors) is not { } lvalue)
                {
                    inserts.Clear();
                    break;
                }

                inserts[predId] = new SemanticStatement.Assign(lvalue, RetargetZero(value, lvalue.Type), store.Evidence);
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

    private static (int Index, SemanticStatement.StoreIntrinsic Store, SemanticExpression Value, SemanticExpression.Local Address, long Offset)?
        FindMergedStore(SemanticBlock block, AccessPathFacts facts)
    {
        for (var index = 0; index < block.Statements.Length; index++)
        {
            var statement = block.Statements[index];
            if (statement is SemanticStatement.StoreIntrinsic
                {
                    Name: "store.unknown",
                    Arguments: [var value, SemanticExpression.Local address, ..]
                } store
                && store.Arguments.Length is 2 or 3
                && facts.AssignCount(address.Id) >= 2
                && IsRelocatable(value)
                && !SemanticExpressionWalk.All(value).Any(item => item is SemanticExpression.Local { Id: var id } && id == address.Id))
            {
                long offset = 0;
                if (store.Arguments.Length == 3 && !AccessPathFacts.TryInteger(store.Arguments[2], out offset))
                {
                    return null;
                }

                // 写要越过前缀：前缀不能读写内存，也不能改写入值用到的局部。
                var valueLeaves = SemanticExpressionWalk.All(value).Select(LocalKey).Where(key => key is not null).ToHashSet();
                if (block.Statements.Take(index).All(prior =>
                        IsQuietLocalAssign(prior, address.Id, -1)
                        && prior is SemanticStatement.Assign { Target: var written, Value: var read }
                        && !valueLeaves.Contains(LocalKey(written))
                        && !SemanticExpressionWalk.All(read).Any(item =>
                            item is SemanticExpression.Field or SemanticExpression.ArrayElement)))
                {
                    return (index, store, value, address, offset);
                }

                return null;
            }

            if (!IsQuietLocalAssign(statement, -1, -1))
            {
                break;
            }
        }

        return null;
    }

    private static long? LoadOffset(SemanticExpression.RuntimeIntrinsic load) => load.Arguments.Length switch
    {
        1 => 0,
        2 when AccessPathFacts.TryInteger(load.Arguments[1], out var offset) => offset,
        _ => null
    };

    private static TypeConstraint StoreAccessOf(SemanticExpression value) =>
        AccessPathFacts.TryInteger(value, out var zero) && zero == 0
            ? new TypeConstraint.Unknown(value.Evidence)
            : value.Type;

    private static SemanticExpression RetargetZero(SemanticExpression value, TypeConstraint slot) =>
        AccessPathFacts.TryInteger(value, out var zero) && zero == 0
            && slot is TypeConstraint.ManagedReference or TypeConstraint.NativePointer
            ? new SemanticExpression.Constant(null, slot, value.Evidence)
            : value;

    /// <summary>
    /// 前驱 <paramref name="pred"/> 末尾地址局部 <paramref name="address"/>（再加 <paramref name="offset"/>）指向的托管左值。
    /// 前驱必须无条件直落汇合块、异常后继相同；L 的最后一次定义可搬动；定义之后到块尾只有不碰
    /// 定义 / 左值 / <paramref name="extraLeaves"/> 里局部的纯局部赋值。地址先按线性形 + 布局解，
    /// 解不出且定义是标量数组字节游标时按游标换算（<c>arr[i + k]</c>）。
    /// </summary>
    private static SemanticExpression? ResolveAtPredecessorEnd(
        SemanticBlock pred,
        SemanticBlock join,
        SemanticExpression.Local address,
        long offset,
        TypeConstraint access,
        int accessWidth,
        EvidenceSet evidence,
        IEnumerable<string?> extraLeaves,
        int forbidden,
        AddressEvaluator evaluator,
        AccessPathResolver resolver,
        IReadOnlyDictionary<int, ArrayByteCursor> cursors)
    {
        if (pred.Statements is not [.., SemanticStatement.Branch branch] || branch.TargetBlock != join.Id
            || !pred.ExceptionSuccessors.SequenceEqual(join.ExceptionSuccessors))
        {
            return null;
        }

        var defIndex = -1;
        for (var index = pred.Statements.Length - 2; index >= 0; index--)
        {
            if (pred.Statements[index] is SemanticStatement.Assign { Target: SemanticExpression.Local local }
                && local.Id == address.Id)
            {
                defIndex = index;
                break;
            }
        }

        if (defIndex < 0 || pred.Statements[defIndex] is not SemanticStatement.Assign { Value: var definition }
            || !IsRelocatable(definition))
        {
            return null;
        }

        SemanticExpression? lvalue = null;
        if (evaluator.Evaluate(definition, out _) is { } linear)
        {
            var prevBytes = resolver.AccessBytes;
            var prevExact = resolver.ExactWidth;
            resolver.AccessBytes = accessWidth;
            resolver.ExactWidth = accessWidth > 0;
            try
            {
                lvalue = resolver.Resolve(linear with { Offset = unchecked(linear.Offset + offset) }, access, evidence, out _);
            }
            finally
            {
                resolver.AccessBytes = prevBytes;
                resolver.ExactWidth = prevExact;
            }
        }

        if (lvalue is null
            && RuntimeStructureQueries.TryScalarCursorElement(definition, evidence, cursors, offset)
                is SemanticExpression.ArrayElement element
            && AccessPathTyping.Fits(element.Type, access))
        {
            lvalue = element;
        }

        if (lvalue is null || AccessPathResolver.IsReadOnlyRuntimeMember(lvalue) && forbidden == -1)
        {
            return null;
        }

        var leaves = SemanticExpressionWalk.All(definition)
            .Concat(SemanticExpressionWalk.All(lvalue))
            .Select(LocalKey)
            .Concat(extraLeaves)
            .Where(key => key is not null)
            .ToHashSet();
        for (var index = defIndex + 1; index < pred.Statements.Length - 1; index++)
        {
            if (!IsQuietLocalAssign(pred.Statements[index], forbidden, address.Id)
                || pred.Statements[index] is SemanticStatement.Assign { Target: var written }
                    && leaves.Contains(LocalKey(written)))
            {
                return null;
            }
        }

        return lvalue;
    }
}
