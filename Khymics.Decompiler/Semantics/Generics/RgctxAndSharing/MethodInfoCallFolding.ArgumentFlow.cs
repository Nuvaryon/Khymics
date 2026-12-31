using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Semantics.JointSolver;

namespace Khymics.Decompiler.Semantics;

public sealed partial class MethodInfoCallFolding
{
    private sealed record ArgumentCell(SemanticExpression Value, long Width, ValueDependencies Dependencies);

    private static void CollectReachingArguments(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        ArgArrayStores result,
        IInstanceFieldLookup? fields)
    {
        var cfg = SemanticCfg.Build(method);
        var stability = new SemanticValueStability(method);
        var regions = new StorageRegions(assignments);
        var bindings = new Dictionary<SemanticExpression, ValueDependencies>(ReferenceEqualityComparer.Instance);
        var outgoing = new Dictionary<int, Dictionary<(int Base, long Offset), ArgumentCell>>();
        var pending = new Queue<int>();
        var queued = new HashSet<int>();
        if (!cfg.Blocks.ContainsKey(cfg.EntryBlockId))
        {
            return;
        }

        Schedule(cfg.EntryBlockId);
        while (pending.TryDequeue(out var id))
        {
            queued.Remove(id);
            var active = Merge(id);
            var block = cfg.Blocks[id];
            for (var index = 0; index < block.Statements.Length; ++index)
            {
                var statement = block.Statements[index];
                if (active.Count > 0 || outgoing.ContainsKey(id))
                {
                    // 嵌套表达式仅撤销事实。条件执行的写也会使前值在所有路径上不再成立。
                    foreach (var expr in SemanticExpressionWalk.EvaluatedPostOrder(statement))
                    {
                        if (expr is SemanticExpression.RuntimeIntrinsic
                            { Name: "memset" or "memcpy" or "memmove" or "call.memset" or "call.memcpy" or "call.memmove" })
                        {
                            active.Clear();
                            continue;
                        }

                        SemanticExpression? returned;
                        switch (expr)
                        {
                            case SemanticExpression.Call call:
                                returned = call.StructureReturn;
                                break;
                            case SemanticExpression.RuntimeIntrinsic intrinsic
                                when intrinsic.Name.StartsWith("call.", StringComparison.Ordinal)
                                    || intrinsic.Name.StartsWith(MetadataMethodPrefix, StringComparison.Ordinal)
                                    || intrinsic.Name.StartsWith("il2cpp_codegen_delegate_invoke_", StringComparison.Ordinal)
                                    || intrinsic.Name is "il2cpp_codegen_runtime_constrained_call" or "il2cpp.constrained_call"
                                    || intrinsic.Operation is RuntimeOperation.ConstrainedCall or RuntimeOperation.DelegateInvoke:
                                returned = intrinsic.StructureReturn;
                                break;
                            default:
                                continue;
                        }

                        if (active.Count > 0)
                        {
                            result.Visible[expr] = new(active);
                        }
                        else
                        {
                            result.Visible.Remove(expr);
                        }

                        if (returned is null)
                        {
                            continue;
                        }
                        if (!TryAddress(returned, assignments, out var basis, out var offset))
                        {
                            active.Clear();
                            continue;
                        }

                        var returnBytes = FrameByteIntervals.ConservativeTypeBytes(
                            expr.Type, fields, method.Method.DeclaringType, (int)result.PointerSize);
                        Invalidate(active, basis, offset, returnBytes);
                    }

                    var writes = stability.WritesAt(id, index, regions);
                    if (!writes.IsNothing)
                    {
                        foreach (var (key, cell) in active)
                        {
                            if (writes.AssignedLocals.Contains(key.Base) || writes.Changes(cell.Dependencies))
                            {
                                active.Remove(key);
                            }
                        }
                    }
                }

                if (statement is SemanticStatement.StoreIntrinsic { Name: "store.unknown" or "store.compound" } store)
                {
                    ApplyStore(store, active);
                }
            }

            if (outgoing.TryGetValue(id, out var old) && old.Count == active.Count &&
                old.All(kv => active.TryGetValue(kv.Key, out var now) && SameCell(kv.Value, now)))
            {
                continue;
            }

            outgoing[id] = active;
            foreach (var next in cfg.SuccessorsOf(id))
            {
                Schedule(next);
            }
        }

        void Schedule(int id)
        {
            if (queued.Add(id))
            {
                pending.Enqueue(id);
            }
        }

        // 尚未访问的回边没有施加约束。已经访问但没有写入的前驱则确实贡献空集。
        // 异常可能发生在块中任一语句，不能把块出口的写入传到处理器。
        Dictionary<(int Base, long Offset), ArgumentCell> Merge(int id)
        {
            if (id == cfg.EntryBlockId)
            {
                return [];
            }

            Dictionary<(int Base, long Offset), ArgumentCell>? common = null;
            foreach (var pred in cfg.PredecessorsOf(id))
            {
                if (!outgoing.TryGetValue(pred, out var prior))
                {
                    continue;
                }

                var exceptions = cfg.Blocks[pred].ExceptionSuccessors;
                if (prior.Count == 0 || (!exceptions.IsDefaultOrEmpty && exceptions.Contains(id)))
                {
                    return [];
                }

                if (common is null)
                {
                    common = new(prior);
                    continue;
                }

                foreach (var (key, cell) in common)
                {
                    if (!prior.TryGetValue(key, out var other) || !SameCell(cell, other))
                    {
                        common.Remove(key);
                    }
                }
            }

            return common ?? [];
        }

        void ApplyStore(SemanticStatement.StoreIntrinsic store, Dictionary<(int Base, long Offset), ArgumentCell> active)
        {
            var found = false;
            foreach (var (basis, offset, value) in EnumerateArgStores(store, assignments, result.PointerSize))
            {
                found = true;
                var width = FrameByteIntervals.ExactStoreWidth(store) is { } total
                    ? total / Math.Max(1, FrameByteIntervals.ValueOperandCount(store))
                    : FrameByteIntervals.ConservativeValueBytes(
                        value, fields, method.Method.DeclaringType, (int)result.PointerSize) ?? result.PointerSize;
                Invalidate(active, basis, offset, width);
                if (!IncrementalJointWorklist.IsStrictlyPureExpression(value))
                {
                    continue;
                }

                if (!bindings.TryGetValue(value, out var dependencies))
                {
                    bindings[value] = dependencies = stability.DependenciesOf(value, regions);
                }

                active[(basis, offset)] = new(value, width, dependencies);
            }

            if (!found)
            {
                active.Clear();
            }
        }
    }

    private static bool SameCell(ArgumentCell a, ArgumentCell b) =>
        a.Width == b.Width && a.Value.Equals(b.Value);

    private static void Invalidate(Dictionary<(int Base, long Offset), ArgumentCell> active, int basis, long offset, long? width)
    {
        // 未知布局的间接返回可能改写起点后的任意字节。用宽整数计算末端，防止极端位移溢出。
        var end = width is > 0 ? (Int128)offset + width.Value : Int128.MaxValue;
        foreach (var (key, cell) in active)
        {
            if (key.Base == basis && key.Offset < end && offset < (Int128)key.Offset + cell.Width)
            {
                active.Remove(key);
            }
        }
    }
}
