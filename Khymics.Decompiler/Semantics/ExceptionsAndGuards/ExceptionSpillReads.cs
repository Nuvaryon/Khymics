using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Structuring;

namespace Khymics.Decompiler.Semantics;

/// <summary>异常处理共享的栈地址。能还原序言时统一换算到入口 SP，否则保留帧根标识。</summary>
internal readonly record struct FrameSlot(int FrameId, long Offset)
{
    public static bool TryResolve(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out FrameSlot slot)
    {
        slot = default;
        if (!FrameAddresses.TryFlatten(expression, definitions, null, chaseLoads: false, out var root, out var offset))
        {
            return false;
        }

        var origin = root is SemanticExpression.Local id && definitions.TryGetValue(id.Id, out var defined)
            ? defined
            : root;
        if (FramePointerAddressFolding.StackAllocationOffset(origin, definitions) is { } allocated)
        {
            slot = new FrameSlot(-1, offset + allocated);
            return true;
        }

        if (FramePointerAddressFolding.IsStackPointerLiveIn(origin)
            || root is SemanticExpression.RuntimeIntrinsic { Name: "Default", Arguments.Length: 0 } && offset < 0)
        {
            slot = new FrameSlot(-1, offset);
            return true;
        }

        if (origin is SemanticExpression.Local { PreferredName: { } name } local
            && (name.Equals("sp", StringComparison.OrdinalIgnoreCase)
                || name.Equals("wsp", StringComparison.OrdinalIgnoreCase)
                || name.Equals("fp", StringComparison.OrdinalIgnoreCase)
                || name.Equals("x29", StringComparison.OrdinalIgnoreCase)))
        {
            slot = new FrameSlot(local.Id, offset);
            return true;
        }

        return false;
    }
}

/// <summary>
/// catch 和 finally 都只能删除没有业务读取的异常溢出。对整个方法按 FrameId 收集一次读区间，
/// 包含异常边另一侧的块。帧地址交给未知消费者、合流或动态变址时无法证明不相交。
/// </summary>
internal sealed class ExceptionSpillReads
{
    private readonly List<(int FrameId, FrameByteInterval Range)> _reads = [];
    private bool _unknown;

    public ExceptionSpillReads(SemanticMethod method, IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var pending = new Stack<SemanticExpression>();
        foreach (var block in method.Blocks)
        {
            foreach (var statement in block.Statements)
            {
                switch (statement)
                {
                    case SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value }:
                        // 单一定义的地址拷贝留到使用处计算位移，其他定义保守当作逃逸。
                        if (!definitions.ContainsKey(target.Id) || !FrameSlot.TryResolve(value, definitions, out _))
                        {
                            pending.Push(value);
                        }
                        break;
                    case SemanticStatement.StoreIntrinsic { Name: "store.unknown" or "store.compound" } store:
                        var count = FrameByteIntervals.ValueOperandCount(store);
                        for (var i = 0; i < store.Arguments.Length; i++)
                        {
                            if (i != count || !FrameSlot.TryResolve(store.Arguments[i], definitions, out _))
                            {
                                pending.Push(store.Arguments[i]);
                            }
                        }
                        break;
                    case SemanticStatement.Expression { Value: var unwind }
                        when !ReferenceEquals(statement, block.Statements[^1])
                            && TryUnwindSlot(unwind, definitions, out _):
                        break;
                    default:
                        foreach (var root in SemanticExpressionWalk.Roots(statement))
                        {
                            pending.Push(root);
                        }
                        break;
                }

                while (pending.TryPop(out var node))
                {
                    if (node is SemanticExpression.RuntimeIntrinsic
                        {
                            Name: "load.unknown" or "load.compound",
                            Arguments: [var basis, .. var tail]
                        } load && FrameSlot.TryResolve(basis, definitions, out var read))
                    {
                        long extra = 0;
                        if (tail.Length > 1 || tail.Length == 1 && !SemanticConstants.TryInt64(tail[0], out extra)
                            || !TryRange(read.Offset + extra, FrameByteIntervals.ConservativeLoadWidth(load), out var range))
                        {
                            _unknown = true;
                            return;
                        }

                        _reads.Add((read.FrameId, range));
                        continue;
                    }

                    // 调用接收者、构造参数、指针解引用、未规范化的地址运算等均可观察帧内容。
                    if (FrameSlot.TryResolve(node, definitions, out _))
                    {
                        _unknown = true;
                        return;
                    }

                    foreach (var child in SemanticExpressionWalk.Children(node))
                    {
                        pending.Push(child);
                    }
                }
            }
        }
    }

    public bool CanDrop(FrameSlot slot, SemanticStatement.StoreIntrinsic store) =>
        !_unknown
        && TryRange(slot.Offset, FrameByteIntervals.ConservativeStoreWidth(store), out var written)
        && !_reads.Any(r => r.FrameId == slot.FrameId && r.Range.Overlaps(written));

    private static bool TryRange(long start, int width, out FrameByteInterval range)
    {
        range = new FrameByteInterval(start, unchecked(start + width));
        return !range.IsEmpty;
    }

    public static bool TrySpillSlot(
        SemanticStatement.StoreIntrinsic store,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out FrameSlot slot)
    {
        slot = default;
        long extra = 0;
        if (store.Name is not ("store.unknown" or "store.compound")
            || store.Arguments.Length is < 2 or > 3
            || FrameByteIntervals.ValueOperandCount(store) != 1
            || store.Arguments.Length == 3 && !SemanticConstants.TryInt64(store.Arguments[2], out extra)
            || !FrameSlot.TryResolve(store.Arguments[1], definitions, out var basis)
            || store.Arguments.Any(EvaluationEffects.AnyObservable))
        {
            return false;
        }

        slot = basis with { Offset = basis.Offset + extra };
        return true;
    }

    public static bool TryUnwindSlot(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out FrameSlot slot)
    {
        slot = default;
        return StructuredCxxPersonality.IsBoundUnwind(expression)
            && SemanticExpressionWalk.Children(expression).ToArray() is [var argument]
            && FrameSlot.TryResolve(argument, definitions, out slot)
            && !EvaluationEffects.AnyObservable(argument);
    }
}
