using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

/// <summary>在栈槽按单值分析之前，按运行时委托签名收回传给 BeginInvoke 的对象数组。</summary>
internal static class DelegateBeginInvoke
{
    public static SemanticMethod RecoverArguments(SemanticMethod method, IInstanceFieldLookup? fields)
    {
        if (method.IsStatic || method.Method.Name != "BeginInvoke" || method.Parameters.Length < 2
            || fields is not IRuntimeDelegateLookup runtime || !runtime.IsRuntimeDelegateMethod(method.Method))
        {
            return method;
        }

        var blocks = method.Blocks.ToDictionary(b => b.Id);
        var visited = new HashSet<int>();
        var steps = new List<SemanticStatement>();
        var id = method.EntryBlockId;
        while (visited.Add(id) && blocks.TryGetValue(id, out var block)
            && block.ExceptionSuccessors.IsEmpty && !block.Statements.IsEmpty)
        {
            steps.AddRange(block.Statements[..^1]);
            if (block.Statements[^1] is not SemanticStatement.Branch jump)
            {
                steps.Add(block.Statements[^1]);
                break;
            }
            id = jump.TargetBlock;
        }

        if (visited.Count != blocks.Count || steps is not [..,
            SemanticStatement.Assign
            {
                Target: SemanticExpression.Local result,
                Value: SemanticExpression.RuntimeIntrinsic
                {
                    Operation: null or RuntimeOperation.DelegateBeginInvoke,
                    Arguments: [SemanticExpression.Parameter { Index: -1 }, var buffer,
                        SemanticExpression.Parameter callback, SemanticExpression.Parameter state]
                } call
            } invocation,
            SemanticStatement.Return { Value: SemanticExpression.Local returned }]
            || call.Operation is null && call.Name != "call.unknown"
            || returned.Id != result.Id || callback.Index != method.Parameters[^2].Index
            || state.Index != method.Parameters[^1].Index)
        {
            return method;
        }

        // 直线代码只允许读取已经到达的定义，避免把后面的赋值当成前面的槽值。
        var definitions = new Dictionary<int, SemanticExpression>();
        var width = SemanticLayoutHelper.ResolvePointerSize(method, fields);
        var values = new SemanticExpression[method.Parameters.Length - 1];
        if (JointSolver.UnifiedMemoryFacts.FrameOffset(buffer, SemanticDefinitions.Collect(method), 0) is not { } start
            || start < int.MinValue || start > -(long)values.Length * width || start % width != 0)
        {
            return method;
        }

        var consumed = new HashSet<SemanticStatement>(ReferenceEqualityComparer.Instance);
        var boxSlots = new Dictionary<long, SemanticExpression.Parameter>();
        var seenZeroInit = false;
        var evidence = buffer.Evidence;
        for (var index = 0; index < steps.Count - 2; index++)
        {
            var step = steps[index];
            if (step is SemanticStatement.Assign { Target: SemanticExpression.Local local, Value: var value }
                && (JointSolver.UnifiedMemoryFacts.FrameOffset(value, definitions, 0) is not null
                    || value is SemanticExpression.RuntimeIntrinsic { Operation: RuntimeOperation.Box, Arguments: [_, SemanticExpression.Parameter] }
                    || value is SemanticExpression.RuntimeIntrinsic { Operation: RuntimeOperation.Box, Arguments: [_, var boxSlotPtr] }
                        && JointSolver.UnifiedMemoryFacts.FrameOffset(boxSlotPtr, definitions, 0) is { } boxSlotAddr
                        && boxSlots.ContainsKey(boxSlotAddr)
                    || value is SemanticExpression.Unary { Operator: "box", Operand: SemanticExpression.Parameter }
                    || value is SemanticExpression.RuntimeIntrinsic metadata && metadata.Name.StartsWith("metadata.type:", StringComparison.Ordinal))
                && local.Id != result.Id && definitions.TryAdd(local.Id, value))
            {
                continue;
            }

            if (step is not SemanticStatement.StoreIntrinsic { Name: "store.unknown" or "store.compound" } store
                || store.Arguments.Length is not (3 or 4)
                || JointSolver.UnifiedMemoryFacts.FrameOffset(store.Arguments[^2], definitions, 0) is not { } frame
                || !SemanticConstants.TryInt64(store.Arguments[^1], out var offset)
                || offset is < int.MinValue or > int.MaxValue || frame is < int.MinValue or > int.MaxValue)
            {
                return method;
            }

            var count = store.Arguments.Length - 2;
            var relative = frame + offset - start;
            if (relative >= values.Length * width && count == 1 && store.ValueCount == 1
                && store.Arguments[0] is SemanticExpression.Parameter slotParameter)
            {
                // 值类型装箱的源槽位在参数区外，保留给普通栈分析并记录供后续 Box 识别。
                boxSlots[frame + offset] = slotParameter;
                continue;
            }

            if (relative < 0 || relative % width != 0 || relative / width + count > values.Length
                || store.ValueCount != count || store.AccessWidth != count * width)
            {
                return method;
            }

            for (var lane = 0; lane < count; lane++)
            {
                var slot = (int)(relative / width) + lane;
                var payload = store.Arguments[lane];
                if (values[slot] is not (null or SemanticExpression.Constant))
                {
                    return method;
                }
                if (SemanticConstants.TryInt64(payload, out var zero) && zero == 0)
                {
                    values[slot] = payload;
                    seenZeroInit = true;
                    continue;
                }

                var source = SemanticDefinitions.Deref(payload, definitions) switch
                {
                    SemanticExpression.Parameter { Type: TypeConstraint.ManagedReference } reference => reference,
                    SemanticExpression.RuntimeIntrinsic { Operation: RuntimeOperation.Box, Arguments: [_, SemanticExpression.Parameter parameter] } => parameter,
                    SemanticExpression.RuntimeIntrinsic { Operation: RuntimeOperation.Box, Arguments: [_, var boxPtr] }
                        when JointSolver.UnifiedMemoryFacts.FrameOffset(boxPtr, definitions, 0) is { } boxAddr
                            && boxSlots.TryGetValue(boxAddr, out var slotParam) => slotParam,
                    SemanticExpression.Unary { Operator: "box", Operand: SemanticExpression.Parameter boxedParameter } => boxedParameter,
                    _ => null
                };
                if (slot == values.Length - 1 || source?.Index != method.Parameters[slot].Index)
                {
                    return method;
                }
                values[slot] = payload;
            }
            consumed.Add(store);
            evidence = evidence.Union(store.Evidence);
        }

        if ((values[^1] is not SemanticExpression.Constant && !seenZeroInit)
            || values[..^1].Any(value => value is null or SemanticExpression.Constant))
        {
            return method;
        }

        var element = new TypeKey(SemanticLayoutHelper.CoreLibAssembly(method, fields), "System", "Object");
        values[^1] = new SemanticExpression.Constant(null, new TypeConstraint.ManagedReference(element, evidence), evidence);
        var array = new SemanticExpression.NewArray(element,
            new SemanticExpression.Constant(values.Length, new TypeConstraint.Integer(32, Signedness.Signed, evidence), evidence),
            new TypeConstraint.ManagedReference(element with { Name = "Object[]" }, evidence), evidence) { Elements = [.. values] };
        var resolved = DelegateAsyncCall.Resolve(call, runtime, RuntimeOperation.DelegateBeginInvoke, method.Method);
        if (resolved.Operation == RuntimeOperation.DelegateBeginInvoke && resolved.Type is TypeConstraint.Unknown
            && method.ReturnType is TypeConstraint.ManagedReference { Type: { Namespace: "System", Name: "IAsyncResult" } key }
            && TypeKey.IsCoreLibAssembly(key.Assembly))
        {
            resolved = resolved with { Type = method.ReturnType };
        }
        var replaced = invocation with { Value = resolved with { Arguments = call.Arguments.SetItem(1, array) } };
        var rewritten = blocks.Values.ToDictionary(b => b.Id, b => b with
        {
            Statements = [.. b.Statements.Where(s => !consumed.Contains(s)).Select(s => ReferenceEquals(s, invocation) ? replaced : s)]
        });
        return SemanticReachability.KeepReachable(method, rewritten);
    }
}
