using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics.JointSolver;

internal static partial class JointDispatchProtocolSolver
{
    // The tagged handle path calls GetTarget, the direct path copies the handle field
    // into an object slot. Treating that copy as a numeric conversion would box it.
    internal static (SemanticMethod Method, int Folded) RecoverHandleTargets(SemanticMethod method)
    {
        Dictionary<int, SemanticBlock>? blocks = null;
        Dictionary<int, int>? uses = null;
        Dictionary<int, SemanticBlock?>? predecessors = null;
        Dictionary<int, SemanticBlock>? rewritten = null;
        foreach (var block in method.Blocks)
        {
            if (block.Statements is not [SemanticStatement.ConditionalBranch
                {
                    Condition: SemanticExpression.Binary
                    {
                        Operator: "==" or "!=",
                        Left: SemanticExpression.Binary
                        {
                            Operator: "&", Left: SemanticExpression.Local { Type: TypeConstraint.ManagedValue { Type: var owner } } handle,
                            Right: var mask
                        },
                        Right: var zero
                    } test
                } branch]
                || owner is not { Namespace: "System.Runtime.InteropServices", Name: "GCHandle", IsConstructed: false }
                || !TypeKey.IsCoreLibAssembly(owner.Assembly)
                || !IsIntegerLiteral(mask, 1) || !IsIntegerLiteral(zero, 0)
                || !block.ExceptionSuccessors.IsEmpty)
            {
                continue;
            }

            if (blocks is null)
            {
                blocks = method.Blocks.ToDictionary(b => b.Id);
                uses = method.Blocks.SelectMany(b => b.Statements).SelectMany(SemanticExpressionWalk.All)
                    .OfType<SemanticExpression.Local>().CountBy(l => l.Id).ToDictionary();
                predecessors = [];
                foreach (var parent in method.Blocks)
                {
                    // Unresolved indirect edges could enter either of the supposedly private arms.
                    if (parent.Statements.LastOrDefault() is SemanticStatement.IndirectBranch)
                    {
                        return (method, 0);
                    }

                    foreach (var successor in SemanticReachability.Successors(parent))
                    {
                        if (!predecessors.TryAdd(successor, parent))
                        {
                            predecessors[successor] = null;
                        }
                    }
                }
            }

            var (tagged, direct) = test.Operator == "!="
                ? (branch.TrueBlock, branch.FalseBlock) : (branch.FalseBlock, branch.TrueBlock);
            if (block.Id == method.EntryBlockId || predecessors!.GetValueOrDefault(block.Id) is not { } guard
                || guard.Statements.LastOrDefault() is not SemanticStatement.ConditionalBranch
                {
                    Condition: SemanticExpression.Binary
                    {
                        Operator: "==" or "!=", Left: SemanticExpression.Local checkedHandle, Right: var nullValue
                    } comparison
                } check
                || checkedHandle.Id != handle.Id || !TypeConstraintShape.Same(checkedHandle.Type, handle.Type)
                || !IsIntegerLiteral(nullValue, 0)
                || (comparison.Operator == "==" ? check.FalseBlock : check.TrueBlock) != block.Id
                || check.TrueBlock == check.FalseBlock || !guard.ExceptionSuccessors.IsEmpty
                || ReadHandleArm(tagged, true, handle, owner, blocks, uses!, predecessors!, method.EntryBlockId) is not { } slow
                || ReadHandleArm(direct, false, handle, owner, blocks, uses!, predecessors!, method.EntryBlockId) is not { } fast
                || slow.Join != fast.Join || slow.Join == block.Id
                || slow.Target.Id != fast.Target.Id || !TypeConstraintShape.Same(slow.Target.Type, fast.Target.Type))
            {
                continue;
            }

            var allocated = new SemanticExpression.Call(new MethodKey(owner, "get_IsAllocated"), "get_IsAllocated",
                checkedHandle, [], CallDispatch.Direct, new TypeConstraint.Integer(1, Signedness.Unsigned, comparison.Evidence), comparison.Evidence);
            rewritten ??= [];
            rewritten[guard.Id] = guard with
            {
                Statements = [.. guard.Statements[..^1], check with
                {
                    Condition = allocated,
                    TrueBlock = block.Id,
                    FalseBlock = comparison.Operator == "==" ? check.TrueBlock : check.FalseBlock
                }]
            };
            var getter = new SemanticExpression.Call(new MethodKey(owner, "get_Target"), "get_Target", handle, [],
                CallDispatch.Direct, slow.Target.Type, branch.Evidence);
            rewritten[block.Id] = block with
            {
                Statements = [.. block.Statements[..^1], new SemanticStatement.Assign(slow.Target, getter, branch.Evidence),
                    new SemanticStatement.Branch(slow.Join, branch.Evidence)]
            };
        }

        return rewritten is null ? (method, 0) : (SemanticReachability.KeepReachable(method, rewritten), rewritten.Count / 2);

        static bool IsIntegerLiteral(SemanticExpression expression, long value) =>
            expression is SemanticExpression.Constant { Value: not (double or float), Type: not TypeConstraint.Float }
            && SemanticConstants.TryInt64(expression, out var literal) && literal == value;
    }

    private static (SemanticExpression.Local Target, int Join)? ReadHandleArm(
        int next, bool tagged, SemanticExpression.Local handle, TypeKey owner,
        Dictionary<int, SemanticBlock> blocks, Dictionary<int, int> uses, Dictionary<int, SemanticBlock?> predecessors, int entry)
    {
        var visited = new HashSet<int>();
        SemanticExpression.Local? previous = null;
        while (blocks.TryGetValue(next, out var arm) && next != entry && visited.Add(next)
            && predecessors.GetValueOrDefault(next) is not null && arm.ExceptionSuccessors.IsEmpty
            && arm.Statements.LastOrDefault() is SemanticStatement.Branch jump)
        {
            foreach (var statement in arm.Statements[..^1])
            {
                if (statement is not SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var source }
                    || target.Id == handle.Id)
                {
                    return null;
                }

                if (previous is not null)
                {
                    if (source is not SemanticExpression.Local read || read.Id != previous.Id
                        || !TypeConstraintShape.Same(read.Type, previous.Type) || uses.GetValueOrDefault(read.Id) != 2
                        || !(IsObject(target.Type) || previous.Type is TypeConstraint.Integer { Width: 64 }
                            && target.Type is TypeConstraint.Integer { Width: 64 }))
                    {
                        return null;
                    }
                }
                else if (tagged)
                {
                    if (source is not SemanticExpression.Call
                        {
                            Method: { Name: "GetTarget", DeclaringType: var type, GenericArity: 0, IsConstructed: false },
                            Receiver: null, Arguments: [SemanticExpression.Local arg], Dispatch: CallDispatch.Direct,
                            StructureReturn: null
                        } call || type != owner || arg.Id != handle.Id || !TypeConstraintShape.Same(arg.Type, handle.Type)
                        || !IsObject(call.Type) || !IsObject(target.Type)
                        || !call.ParameterTypes.IsDefault && (call.ParameterTypes is not [var parameter] || !IsHandleBits(parameter)))
                    {
                        return null;
                    }
                }
                else if (source is not SemanticExpression.Field
                    {
                        IsStatic: false, Key: { DeclaringType: var fieldOwner, Name: "handle" },
                        Receiver: SemanticExpression.Local receiver, Type: TypeConstraint.Integer { Width: 64 }
                    } || fieldOwner != owner || receiver.Id != handle.Id || !TypeConstraintShape.Same(receiver.Type, handle.Type)
                    || target.Type is not TypeConstraint.Integer { Width: 64 })
                {
                    return null;
                }

                previous = target;
            }

            next = jump.TargetBlock;
            if (predecessors.TryGetValue(next, out var predecessor) && predecessor is null && blocks.ContainsKey(next)
                && previous is not null && IsObject(previous.Type))
            {
                return (previous, next);
            }
        }

        return null;

        static bool IsObject(TypeConstraint type) => type is TypeConstraint.ManagedReference
            { Type: { Namespace: "System", Name: "Object", Assembly: var assembly } } && TypeKey.IsCoreLibAssembly(assembly);

        static bool IsHandleBits(TypeConstraint type) => type is TypeConstraint.Integer { Width: 64 }
            || type is TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "IntPtr", Assembly: var assembly } }
                && TypeKey.IsCoreLibAssembly(assembly);
    }
}
