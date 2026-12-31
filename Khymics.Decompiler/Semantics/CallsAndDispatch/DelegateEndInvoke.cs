using Khymics.Decompiler.Disassembly;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

/// <summary>EndInvoke 取回装箱的返回值后逐分量装入浮点返回寄存器。保留原始取回调用。</summary>
internal static class DelegateEndInvoke
{
    public static SemanticMethod FoldUnbox(SemanticMethod method, IInstanceFieldLookup? fields)
    {
        if (method.IsStatic || method.Method.Name != "EndInvoke"
            || method.Parameters is not [var result]
            || fields is not IRuntimeDelegateLookup runtime || !runtime.IsRuntimeDelegateMethod(method.Method)
            || FlattenLinearBlocks(method) is not { } linearStatements)
        {
            return method;
        }

        if (method.ReturnType is TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Void" } }
            && linearStatements is [
                SemanticStatement.Expression
                {
                    Value: SemanticExpression.RuntimeIntrinsic
                    {
                        Operation: null or RuntimeOperation.DelegateEndInvoke,
                        Arguments: [SemanticExpression.Parameter input, var writeBack]
                    } call
                } statement, SemanticStatement.Return { Value: null } exit]
            && input.Index == result.Index && IsNullPointer(writeBack))
        {
            var resolved = Resolve(call);
            if (ReferenceEquals(resolved, call) && method.Blocks.Count == 1)
            {
                return method;
            }
            var updated = new SemanticBlock(method.EntryBlockId, [statement with { Value = resolved }, exit]);
            return SemanticReachability.WithBlocks(method, [updated]);
        }

        if (method.ReturnType is not TypeConstraint.ManagedValue returned || fields is not IAbiLayoutClassifier abi
            || abi.TryClassifyValueTypeReturn(returned) is not
                { IsHomogeneousFloatingAggregate: true, HomogeneousElementCount: >= 2 } hfa)
        {
            return method;
        }

        SemanticStatement.Assign? fetch = null;
        SemanticStatement.Assign unbox;
        SemanticStatement.Return ret;
        SemanticExpression.RuntimeIntrinsic end;
        SemanticExpression.Parameter source;
        SemanticExpression outArgs;
        SemanticExpression.Local payload;
        SemanticExpression.NewObject packed;
        SemanticExpression? boxedLocal = null;
        int laneAssignStart;

        if (linearStatements.Count >= 3
            && linearStatements[0] is SemanticStatement.Assign
            {
                Target: SemanticExpression.Local boxed,
                Value: SemanticExpression.RuntimeIntrinsic
                {
                    Operation: null or RuntimeOperation.DelegateEndInvoke,
                    Arguments: [SemanticExpression.Parameter src3, var out3]
                } end3
            } fetch3
            && linearStatements[1] is SemanticStatement.Assign
            {
                Target: SemanticExpression.Local payload3,
                Value: SemanticExpression.RuntimeIntrinsic
                {
                    Operation: RuntimeOperation.Unbox, Arguments: [SemanticExpression.Local unboxed3]
                }
            } unbox3
            && linearStatements[^1] is SemanticStatement.Return { Value: SemanticExpression.NewObject packed3 } ret3)
        {
            if ((end3.Operation is null && end3.Name != "call.unknown")
                || unboxed3.Id != boxed.Id || payload3.Id == boxed.Id)
            {
                return method;
            }

            fetch = fetch3;
            unbox = unbox3;
            ret = ret3;
            end = end3;
            source = src3;
            outArgs = out3;
            payload = payload3;
            packed = packed3;
            boxedLocal = boxed;
            laneAssignStart = 2;
        }
        else if (linearStatements.Count >= 2
            && linearStatements[0] is SemanticStatement.Assign
            {
                Target: SemanticExpression.Local payload2,
                Value: SemanticExpression.RuntimeIntrinsic
                {
                    Operation: RuntimeOperation.Unbox,
                    Arguments: [SemanticExpression.RuntimeIntrinsic
                    {
                        Operation: null or RuntimeOperation.DelegateEndInvoke,
                        Arguments: [SemanticExpression.Parameter src2, var out2]
                    } end2]
                }
            } unbox2
            && linearStatements[^1] is SemanticStatement.Return { Value: SemanticExpression.NewObject packed2 } ret2)
        {
            if (end2.Operation is null && end2.Name != "call.unknown")
            {
                return method;
            }

            unbox = unbox2;
            ret = ret2;
            end = end2;
            source = src2;
            outArgs = out2;
            payload = payload2;
            packed = packed2;
            laneAssignStart = 1;
        }
        else
        {
            return method;
        }

        if (source.Index != result.Index || !IsNullPointer(outArgs)
            || !Model.TypeKey.SameDefinition(packed.ObjectType, returned.Type)
            || (!string.IsNullOrEmpty(packed.ObjectType.Assembly)
                && !string.IsNullOrEmpty(returned.Type.Assembly)
                && !string.Equals(packed.ObjectType.Assembly, returned.Type.Assembly, StringComparison.Ordinal))
            || packed.Arguments.Length != hfa.HomogeneousElementCount
            || !packed.Members.IsDefaultOrEmpty || !packed.CollectionItems.IsDefaultOrEmpty)
        {
            return method;
        }

        var laneLocals = new Dictionary<int, SemanticExpression>();
        for (var i = laneAssignStart; i < linearStatements.Count - 1; i++)
        {
            if (linearStatements[i] is not SemanticStatement.Assign { Target: SemanticExpression.Local laneLoc, Value: var laneVal }
                || laneLoc.Id == payload.Id
                || (boxedLocal is SemanticExpression.Local b && laneLoc.Id == b.Id)
                || !laneLocals.TryAdd(laneLoc.Id, laneVal))
            {
                return method;
            }
        }

        var bytes = hfa.HomogeneousElementKind switch
        {
            Aapcs64TypeKind.Float32 => 4,
            Aapcs64TypeKind.Float64 => 8,
            _ => 0
        };
        if (bytes == 0 || hfa.Size != bytes * packed.Arguments.Length)
        {
            return method;
        }

        var usedLaneLocals = new HashSet<int>();
        var evidence = packed.Evidence.Union(unbox.Evidence).Union(unbox.Value.Evidence);
        for (var index = 0; index < packed.Arguments.Length; index++)
        {
            var rawArg = packed.Arguments[index];
            while (true)
            {
                if (rawArg is SemanticExpression.Unary { Operator: not ("!" or "~" or "-" or "not" or "as" or "throw") } unaryArg)
                {
                    rawArg = unaryArg.Operand;
                    continue;
                }

                if (rawArg is SemanticExpression.Local argLoc && laneLocals.TryGetValue(argLoc.Id, out var resolvedLane))
                {
                    usedLaneLocals.Add(argLoc.Id);
                    rawArg = resolvedLane;
                    continue;
                }

                break;
            }

            if (rawArg is not SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.unknown", Arguments: var loadArgs
                } load
                || loadArgs.Length is < 1 or > 2
                || loadArgs[0] is not SemanticExpression.Local pointer
                || pointer.Id != payload.Id
                || (load.AccessWidth != 0 && load.AccessWidth != bytes))
            {
                return method;
            }

            long offset = 0;
            if (loadArgs.Length == 2 && !SemanticConstants.TryInt64(loadArgs[1], out offset))
            {
                return method;
            }

            if (offset != index * bytes)
            {
                return method;
            }

            evidence = evidence.Union(load.Evidence);
        }

        if (usedLaneLocals.Count != laneLocals.Count)
        {
            return method;
        }

        var helper = Resolve(end);
        System.Collections.Immutable.ImmutableArray<SemanticStatement> outStatements;
        if (fetch is { } f && boxedLocal is { } bLoc)
        {
            var cast = new SemanticExpression.Unary("cast", bLoc, returned, evidence);
            if (!ReferenceEquals(helper, end))
            {
                f = f with { Value = helper };
            }

            outStatements = [f, ret with { Value = cast }];
        }
        else
        {
            var cast = new SemanticExpression.Unary("cast", helper, returned, evidence);
            outStatements = [ret with { Value = cast }];
        }

        var replacement = new SemanticBlock(method.EntryBlockId, outStatements);
        return SemanticReachability.WithBlocks(method, [replacement]);

        static List<SemanticStatement>? FlattenLinearBlocks(SemanticMethod m)
        {
            if (m.Blocks.Count == 0 || m.Blocks.Any(b => !b.ExceptionSuccessors.IsDefaultOrEmpty))
            {
                return null;
            }

            var byId = m.Blocks.ToDictionary(b => b.Id);
            var visited = new HashSet<int>();
            var flattened = new List<SemanticStatement>();
            var curId = m.EntryBlockId;
            while (visited.Add(curId) && byId.TryGetValue(curId, out var blk))
            {
                if (blk.Statements.IsDefaultOrEmpty)
                {
                    return null;
                }

                if (blk.Statements[^1] is SemanticStatement.Branch { TargetBlock: var nextId })
                {
                    for (var i = 0; i < blk.Statements.Length - 1; i++)
                    {
                        flattened.Add(blk.Statements[i]);
                    }

                    curId = nextId;
                    continue;
                }

                flattened.AddRange(blk.Statements);
                return visited.Count == m.Blocks.Count ? flattened : null;
            }

            return null;
        }

        static bool IsNullPointer(SemanticExpression value) =>
            value is SemanticExpression.Constant { Type: TypeConstraint.NativePointer, Value: null }
            || value is SemanticExpression.Constant { Value: sbyte or byte or short or ushort or int or uint or long or ulong }
                && SemanticConstants.TryInt64(value, out var bits) && bits == 0;

        SemanticExpression.RuntimeIntrinsic Resolve(SemanticExpression.RuntimeIntrinsic original)
        {
            var resolved = DelegateAsyncCall.Resolve(original, runtime, RuntimeOperation.DelegateEndInvoke, method.Method);
            if (resolved.Operation != RuntimeOperation.DelegateEndInvoke
                || resolved.Arguments[1] is not SemanticExpression.Constant { Value: not null } zero)
            {
                return resolved;
            }

            // il2cpp_codegen_delegate_end_invoke 的第二项是 void** out_args。没有 ref/out 时不写回。
            var slot = new TypeConstraint.NativePointer(null, MemoryRegion.UnknownHeap, zero.Evidence);
            var pointer = new TypeConstraint.NativePointer(slot, MemoryRegion.UnknownHeap, zero.Evidence);
            return resolved with { Arguments = resolved.Arguments.SetItem(1, zero with { Value = null, Type = pointer }) };
        }
    }
}
