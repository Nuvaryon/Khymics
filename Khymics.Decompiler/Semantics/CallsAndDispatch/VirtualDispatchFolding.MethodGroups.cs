using System.Collections.Immutable;
using System.Runtime.CompilerServices;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Metadata;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Structuring;

namespace Khymics.Decompiler.Semantics;

public sealed partial class VirtualDispatchFolding
{
    /// <summary>
    /// 方法组转换没有 <c>blr</c>：codegen 走完接口 vtable 只为取出
    /// <c>MethodInfo*</c> / methodPtr，再 <c>new Action(target, ptr, 0)</c>。
    /// 槽号就在 <c>klass + (pair.offset + slot) + vtable</c> 里，接口类型是旁边的
    /// <c>metadata.type</c>。
    /// </summary>
    private VirtualDispatchFoldingResult FoldDelegateMethodGroups(
        SemanticMethod method,
        IVirtualDispatchResolver resolver)
    {
        if (resolver.DispatchLayout is not { } layout)
        {
            return new VirtualDispatchFoldingResult(method, 0);
        }

        var singleAssignments = SingleAssignments(method);
        var assignments = AllAssignments(method);
        var interfaceName = FindFastPathInterface(method.Blocks, singleAssignments, assignments)?.Name;

        var rewritten = new Dictionary<int, SemanticBlock>();
        var folded = 0;
        foreach (var block in method.Blocks)
        {
            var statements = block.Statements.ToBuilder();
            var changed = false;
            var reaching = new Dictionary<int, SemanticExpression>();
            for (var index = 0; index < statements.Count; index++)
            {
                var next = RewriteDelegateGroup(
                    statements[index],
                    interfaceName,
                    layout,
                    resolver,
                    method.Method.DeclaringType,
                    singleAssignments,
                    assignments,
                    reaching,
                    ref folded);
                if (!ReferenceEquals(next, statements[index]))
                {
                    statements[index] = next;
                    changed = true;
                }

                if (statements[index] is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local local
                    } assign)
                {
                    reaching[local.Id] = assign.Value;
                }
            }

            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(
                    block.Id,
                    statements.ToImmutable(),
                    block.ExceptionSuccessors);
            }
        }

        return folded == 0
            ? new VirtualDispatchFoldingResult(method, 0)
            : new VirtualDispatchFoldingResult(
                SemanticReachability.KeepReachable(method, rewritten),
                folded);
    }

    /// <summary>
    /// 接口方法的 <c>ldvirtftn</c>（<c>new UnityAction(ui, ui.Close)</c>）：和接口调用一样查槽（快路径找 interfaceOffsets、慢路径 helper），可查到的
    /// VirtualInvokeData 只读 +8 上的 MethodInfo*，交给委托构造，没有 <c>blr</c>。这次读就是那个接口方法。
    /// 不趁现在收，慢路径 helper 后面会被当成 void 调用，这颗地址就没了定义，读成别的东西。
    /// </summary>
    private SemanticMethod FoldInterfaceMethodPointers(SemanticMethod method, IVirtualDispatchResolver resolver)
    {
        var assignments = AllAssignments(method);
        var reads = new HashSet<int>();
        var others = new HashSet<int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            foreach (var root in SemanticExpressionWalk.Roots(statement))
            {
                if (statement is not SemanticStatement.Assign { Target: SemanticExpression.Local target } || !ReferenceEquals(root, target))
                {
                    Visit(root);
                }
            }
        }

        reads.ExceptWith(others);
        var singleAssignments = SingleAssignments(method);
        var resolved = new Dictionary<int, DispatchMethodInfo>();
        foreach (var id in reads)
        {
            if (assignments.TryGetValue(id, out var values)
                && values.Length > 1
                && values.OfType<SemanticExpression.RuntimeIntrinsic>().FirstOrDefault(IsInterfaceResolveCall) is { Arguments: [var receiver, ..] }
                && ReceiverKey(receiver) is { } key
                && TryCommonResolve(values, key, singleAssignments, assignments, [id], resolver.DispatchLayout) is { } target
                && resolver.ResolveInterfaceMethod(target.Name, target.Slot, method.Method.DeclaringType) is { } info)
            {
                resolved[id] = Inflate(info, target.Closed);
            }
        }

        if (resolved.Count == 0)
        {
            return method;
        }

        // 查到的地址没人读了；慢路径 helper 留着会被认成接口调用（结果没人当 invoke data 用的就是 invoker）。
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var kept = block.Statements.RemoveAll(statement =>
                statement is SemanticStatement.Assign { Target: SemanticExpression.Local target } && resolved.ContainsKey(target.Id));
            if (kept.Length != block.Statements.Length)
            {
                rewritten[block.Id] = block with { Statements = kept };
            }
        }

        return SemanticExpressionMap.Map(SemanticReachability.KeepReachable(method, rewritten), expression =>
            IsMethodPointerRead(expression, out var id, t_pointerSize) && resolved.TryGetValue(id, out var info)
                ? new SemanticExpression.RuntimeIntrinsic(MethodUsage(info), [], expression.Type, expression.Evidence)
                : expression);

        void Visit(SemanticExpression expression)
        {
            if (IsMethodPointerRead(expression, out var id, t_pointerSize))
            {
                reads.Add(id);
                return;
            }

            if (expression is SemanticExpression.Local local)
            {
                others.Add(local.Id);
            }

            foreach (var child in SemanticExpressionWalk.Children(expression))
            {
                Visit(child);
            }
        }

        static bool IsMethodPointerRead(SemanticExpression expression, out int id, int pointerSize)
        {
            id = 0;
            if (expression is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown", Arguments: [SemanticExpression.Local pointer, var offset] }
                && SemanticConstants.TryInt64(offset, out var at)
                && at == pointerSize)
            {
                id = pointer.Id;
                return true;
            }

            return false;
        }
    }

    /// <summary>
    /// 方法组已经收成 <c>new Action(target, metadata.method)</c> 之后，后面那一段
    /// klass / interfaceOffsets / 慢路径 helper 只是在算已经用不到的 methodPtr。
    /// 从 NewObject 直落到真正使用委托的那一块，这段子图就不可达。
    /// </summary>
    private VirtualDispatchFoldingResult SkipDeadMethodGroupDispatch(SemanticMethod method)
    {
        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var predecessors = BuildPredecessors(method);
        var singleAssignments = SingleAssignments(method);
        var rewritten = new Dictionary<int, SemanticBlock>();
        var folded = 0;

        foreach (var block in method.Blocks)
        {
            if (!TryFindFoldedDelegate(
                    block,
                    out var actionId,
                    out var receiverKey,
                    out var assignIndex))
            {
                continue;
            }

            if (FindKlassLoadIndex(block, receiverKey) is { } sameIndex
                && sameIndex > assignIndex)
            {
                if (TrySkipFromKlass(
                        block.Id,
                        block.Id,
                        block.Id,
                        actionId,
                        receiverKey,
                        blocks,
                        predecessors,
                        out var sameRegion) is not { } sameExit
                    // 跳过的只能是派发协议：这一段里别的代码、后面还要读的值照样留在跳转之前（见 ArgumentDefinitionsAfterKlassLoad）。
                    || ArgumentDefinitionsAfterKlassLoad(
                        method, block, sameIndex, sameRegion!, sameExit, -1, receiverKey, blocks, singleAssignments, null, []) is not { } sameKept)
                {
                    continue;
                }

                var prefix = block.Statements.Take(sameIndex).Concat(sameKept).ToImmutableArray();
                rewritten[block.Id] = new SemanticBlock(
                    block.Id,
                    prefix.Add(new SemanticStatement.Branch(
                        sameExit,
                        block.Statements[sameIndex].Evidence)),
                    block.ExceptionSuccessors);
                folded++;
                continue;
            }

            var successors = SemanticReachability.Successors(block).Distinct().ToArray();
            if (successors.Length != 1)
            {
                continue;
            }

            var successor = successors[0];
            if (FollowTrivialToKlassLoad(successor, receiverKey, blocks) is not { } klassId
                || klassId == block.Id
                || TrySkipFromKlass(
                    klassId,
                    block.Id,
                    successor,
                    actionId,
                    receiverKey,
                    blocks,
                    predecessors,
                    out var region) is not { } exit
                // 整块（连同它前面只做拷贝的几块）都绕过去：里面有一句留得住的代码 / 后面还要读的值，就不绕。
                || !blocks.TryGetValue(klassId, out var klassBlock)
                || ArgumentDefinitionsAfterKlassLoad(
                    method, klassBlock, 0, region!, exit, -1, receiverKey, blocks, singleAssignments, null, []) is not { Length: 0 }
                || RetargetTerminalBranch(block, successor, exit) is not { } next)
            {
                continue;
            }

            rewritten[block.Id] = next;
            folded++;
        }

        return folded == 0
            ? new VirtualDispatchFoldingResult(method, 0)
            : new VirtualDispatchFoldingResult(
                SemanticReachability.KeepReachable(method, rewritten),
                folded);
    }

    private static int? TrySkipFromKlass(
        int klassId,
        int expectedEntry,
        int pathSuccessor,
        int actionId,
        int receiverKey,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, IReadOnlyList<int>> predecessors,
        out HashSet<int>? skipped)
    {
        skipped = CollectOpenSlotRegion(klassId, receiverKey, blocks);
        if (skipped is not { } region
            || FindUniqueExit(region, blocks) is not { } exit
            || !blocks.TryGetValue(exit, out var exitBlock)
            || !BlockUsesLocal(exitBlock, actionId)
            || HasSideEntry(klassId, region, predecessors))
        {
            return null;
        }

        if (klassId != expectedEntry
            && (FindExternalEntry(klassId, region, predecessors) is not { } entry
                || entry != expectedEntry
                    && !IsOnTrivialPath(pathSuccessor, klassId, entry, blocks)))
        {
            return null;
        }

        return exit;
    }

    /// <summary>
    /// SSA 消解会在 NewObject 和 klass load 之间插只有 goto 的块。方法组残留的
    /// interfaceOffsets 循环入口因此不总是 NewObject 的直接后继。
    /// </summary>
    private static int? FollowTrivialToKlassLoad(
        int startId,
        int receiverKey,
        IReadOnlyDictionary<int, SemanticBlock> blocks)
    {
        var current = startId;
        var seen = new HashSet<int>();
        while (seen.Add(current) && blocks.TryGetValue(current, out var block))
        {
            if (FindKlassLoadIndex(block, receiverKey) is not null)
            {
                return current;
            }

            if (!IsTrivialGotoBlock(block))
            {
                return null;
            }

            var successors = SemanticReachability.Successors(block).Distinct().ToArray();
            if (successors.Length != 1)
            {
                return null;
            }

            current = successors[0];
        }

        return null;
    }

    private static bool IsOnTrivialPath(
        int startId,
        int klassId,
        int nodeId,
        IReadOnlyDictionary<int, SemanticBlock> blocks)
    {
        var current = startId;
        var seen = new HashSet<int>();
        while (seen.Add(current) && blocks.TryGetValue(current, out var block))
        {
            if (current == nodeId)
            {
                return true;
            }

            if (current == klassId || !IsTrivialGotoBlock(block))
            {
                return false;
            }

            var successors = SemanticReachability.Successors(block).Distinct().ToArray();
            if (successors.Length != 1)
            {
                return false;
            }

            current = successors[0];
        }

        return false;
    }

    private static bool IsTrivialGotoBlock(SemanticBlock block) =>
        block.ExceptionSuccessors.IsDefaultOrEmpty
        && block.Statements.Length > 0
        && block.Statements.Last() is SemanticStatement.Branch
        && block.Statements[..^1].All(IsCopyAssign);

    private static bool IsCopyAssign(SemanticStatement statement) =>
        statement is SemanticStatement.Assign
        {
            Target: SemanticExpression.Local,
            Value: SemanticExpression.Local or SemanticExpression.Parameter
        };

    private static HashSet<int>? CollectOpenSlotRegion(
        int entryBlockId,
        int receiverId,
        IReadOnlyDictionary<int, SemanticBlock> blocks)
    {
        var region = new HashSet<int>();
        var pending = new Stack<int>();
        pending.Push(entryBlockId);
        while (pending.TryPop(out var current))
        {
            if (!region.Add(current))
            {
                continue;
            }

            if (region.Count > 48
                || !blocks.TryGetValue(current, out var block)
                || !IsLeftoverRegionBlock(block, current == entryBlockId, receiverId))
            {
                return null;
            }

            foreach (var successor in SemanticReachability.StatementSuccessors(block))
            {
                if (!blocks.TryGetValue(successor, out var next))
                {
                    continue;
                }

                if (!IsLeftoverSlotComputation(next)
                    && FindKlassLoadIndex(next, receiverId) is null)
                {
                    continue;
                }

                pending.Push(successor);
            }
        }

        return region.Count == 0 ? null : region;
    }

    private static int? FindUniqueExit(
        IReadOnlySet<int> region,
        IReadOnlyDictionary<int, SemanticBlock> blocks)
    {
        var exits = new HashSet<int>();
        foreach (var id in region)
        {
            if (!blocks.TryGetValue(id, out var block))
            {
                continue;
            }

            foreach (var successor in SemanticReachability.StatementSuccessors(block))
            {
                if (!region.Contains(successor))
                {
                    exits.Add(successor);
                }
            }
        }

        return exits.Count == 1 ? exits.First() : null;
    }

    private static bool IsLeftoverRegionBlock(SemanticBlock block, bool isEntry, int receiverId)
    {
        if (!isEntry)
        {
            return IsLeftoverSlotComputation(block);
        }

        return FindKlassLoadIndex(block, receiverId) is { } index
            && IsLeftoverSlotComputation(block, index);
    }

    private static bool IsLeftoverSlotComputation(SemanticBlock block, int start = 0)
    {
        for (var index = start; index < block.Statements.Length; index++)
        {
            switch (block.Statements[index])
            {
                case SemanticStatement.Assign { Target: SemanticExpression.Local, Value: var value }
                    when !IsNonSlotEffect(value):
                case SemanticStatement.Branch:
                case SemanticStatement.ConditionalBranch:
                    break;
                case SemanticStatement.Expression { Value: var value }
                    when IsInterfaceResolveCall(value):
                    break;
                default:
                    return false;
            }
        }

        return true;
    }

    private static bool IsNonSlotEffect(SemanticExpression value) =>
        value is SemanticExpression.Call
            or SemanticExpression.NewObject
            or SemanticExpression.RuntimeIntrinsic { Name: "call.indirect" };

    private static bool IsInterfaceResolveCall(SemanticExpression value) =>
        value is SemanticExpression.RuntimeIntrinsic
        {
            Name: "call.unknown",
            Arguments.Length: >= 3
        };

    private bool TryFindFoldedDelegate(
        SemanticBlock block,
        out int actionId,
        out int receiverKey,
        out int assignIndex)
    {
        actionId = 0;
        receiverKey = 0;
        assignIndex = -1;
        for (var index = 0; index < block.Statements.Length; index++)
        {
            if (block.Statements[index] is not SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local local,
                    Value: SemanticExpression.NewObject created
                }
                || !IsDelegateType(created.ObjectType)
                || created.Arguments.Length < 2
                || !IsMetadataUsage(created.Arguments[1])
                || ReceiverKey(created.Arguments[0]) is not { } key)
            {
                continue;
            }

            actionId = local.Id;
            receiverKey = key;
            assignIndex = index;
        }

        return assignIndex >= 0;
    }

    private static SemanticBlock? RetargetTerminalBranch(
        SemanticBlock block,
        int from,
        int to)
    {
        if (block.Statements.Length == 0
            || block.Statements[^1] is not SemanticStatement.Branch branch
            || branch.TargetBlock != from)
        {
            return null;
        }

        var statements = block.Statements.ToBuilder();
        statements[^1] = branch with { TargetBlock = to };
        return new SemanticBlock(block.Id, statements.ToImmutable(), block.ExceptionSuccessors);
    }

    private static bool BlockUsesLocal(SemanticBlock block, int localId) =>
        block.Statements.Any(statement => StatementUsesLocal(statement, localId));

    private static bool StatementUsesLocal(SemanticStatement statement, int localId) =>
        statement switch
        {
            SemanticStatement.Assign assign =>
                ExpressionUsesLocal(assign.Value, localId)
                || assign.Target is not SemanticExpression.Local
                    && ExpressionUsesLocal(assign.Target, localId),
            SemanticStatement.Expression expression =>
                ExpressionUsesLocal(expression.Value, localId),
            SemanticStatement.Return { Value: { } value } =>
                ExpressionUsesLocal(value, localId),
            SemanticStatement.ConditionalBranch branch =>
                ExpressionUsesLocal(branch.Condition, localId),
            SemanticStatement.StoreIntrinsic store =>
                store.Arguments.Any(argument => ExpressionUsesLocal(argument, localId)),
            _ => false
        };

    private static bool ExpressionUsesLocal(SemanticExpression? expression, int localId)
    {
        if (expression is null)
        {
            return false;
        }

        if (expression is SemanticExpression.Local local && local.Id == localId)
        {
            return true;
        }

        return expression switch
        {
            SemanticExpression.Call call =>
                ExpressionUsesLocal(call.Receiver, localId)
                || call.Arguments.Any(argument => ExpressionUsesLocal(argument, localId)),
            SemanticExpression.Field field => ExpressionUsesLocal(field.Receiver, localId),
            SemanticExpression.Binary binary =>
                ExpressionUsesLocal(binary.Left, localId)
                || ExpressionUsesLocal(binary.Right, localId),
            SemanticExpression.Unary unary => ExpressionUsesLocal(unary.Operand, localId),
            SemanticExpression.RuntimeIntrinsic intrinsic =>
                intrinsic.Arguments.Any(argument => ExpressionUsesLocal(argument, localId)),
            SemanticExpression.NewObject created =>
                created.Arguments.Any(argument => ExpressionUsesLocal(argument, localId)),
            SemanticExpression.ArrayElement element =>
                ExpressionUsesLocal(element.Array, localId)
                || ExpressionUsesLocal(element.Index, localId)
                || element.Second is { } trailing && ExpressionUsesLocal(trailing, localId),
            _ => false
        };
    }

    private SemanticStatement RewriteDelegateGroup(
        SemanticStatement statement,
        string? interfaceName,
        InterfaceDispatchFacts layout,
        IVirtualDispatchResolver resolver,
        TypeKey declaringType,
        IReadOnlyDictionary<int, SemanticExpression> singleAssignments,
        IReadOnlyDictionary<int, ImmutableArray<SemanticExpression>> assignments,
        IReadOnlyDictionary<int, SemanticExpression> reaching,
        ref int folded) =>
        statement switch
        {
            SemanticStatement.Assign assign => assign with
            {
                Value = RewriteDelegateGroup(
                    assign.Value,
                    interfaceName,
                    layout,
                    resolver,
                    declaringType,
                    singleAssignments,
                    assignments,
                    reaching,
                    ref folded)
            },
            SemanticStatement.Expression expression => expression with
            {
                Value = RewriteDelegateGroup(
                    expression.Value,
                    interfaceName,
                    layout,
                    resolver,
                    declaringType,
                    singleAssignments,
                    assignments,
                    reaching,
                    ref folded)
            },
            SemanticStatement.Return { Value: { } value } returned => returned with
            {
                Value = RewriteDelegateGroup(
                    value,
                    interfaceName,
                    layout,
                    resolver,
                    declaringType,
                    singleAssignments,
                    assignments,
                    reaching,
                    ref folded)
            },
            _ => statement
        };

    private SemanticExpression RewriteDelegateGroup(
        SemanticExpression expression,
        string? interfaceName,
        InterfaceDispatchFacts layout,
        IVirtualDispatchResolver resolver,
        TypeKey declaringType,
        IReadOnlyDictionary<int, SemanticExpression> singleAssignments,
        IReadOnlyDictionary<int, ImmutableArray<SemanticExpression>> assignments,
        IReadOnlyDictionary<int, SemanticExpression> reaching,
        ref int folded)
    {
        if (TryFoldDelegateGroup(
                expression,
                interfaceName,
                layout,
                resolver,
                declaringType,
                singleAssignments,
                assignments,
                reaching) is { } foldedGroup)
        {
            folded++;
            return foldedGroup;
        }

        return expression switch
        {
            SemanticExpression.Call call => call with
            {
                Receiver = call.Receiver is { } receiver
                    ? RewriteDelegateGroup(
                        receiver,
                        interfaceName,
                        layout,
                        resolver,
                        declaringType,
                        singleAssignments,
                        assignments,
                        reaching,
                        ref folded)
                    : null,
                Arguments = RewriteDelegateGroup(
                    call.Arguments,
                    interfaceName,
                    layout,
                    resolver,
                    declaringType,
                    singleAssignments,
                    assignments,
                    reaching,
                    ref folded)
            },
            SemanticExpression.NewObject created => created with
            {
                Arguments = RewriteDelegateGroup(
                    created.Arguments,
                    interfaceName,
                    layout,
                    resolver,
                    declaringType,
                    singleAssignments,
                    assignments,
                    reaching,
                    ref folded)
            },
            SemanticExpression.RuntimeIntrinsic intrinsic => intrinsic with
            {
                Arguments = RewriteDelegateGroup(
                    intrinsic.Arguments,
                    interfaceName,
                    layout,
                    resolver,
                    declaringType,
                    singleAssignments,
                    assignments,
                    reaching,
                    ref folded)
            },
            _ => expression
        };
    }

    private ImmutableArray<SemanticExpression> RewriteDelegateGroup(
        ImmutableArray<SemanticExpression> expressions,
        string? interfaceName,
        InterfaceDispatchFacts layout,
        IVirtualDispatchResolver resolver,
        TypeKey declaringType,
        IReadOnlyDictionary<int, SemanticExpression> singleAssignments,
        IReadOnlyDictionary<int, ImmutableArray<SemanticExpression>> assignments,
        IReadOnlyDictionary<int, SemanticExpression> reaching,
        ref int folded)
    {
        if (expressions.IsDefaultOrEmpty)
        {
            return expressions;
        }

        var builder = expressions.ToBuilder();
        for (var index = 0; index < builder.Count; index++)
        {
            builder[index] = RewriteDelegateGroup(
                builder[index],
                interfaceName,
                layout,
                resolver,
                declaringType,
                singleAssignments,
                assignments,
                reaching,
                ref folded);
        }

        return builder.ToImmutable();
    }

    private SemanticExpression? TryFoldDelegateGroup(
        SemanticExpression expression,
        string? interfaceName,
        InterfaceDispatchFacts layout,
        IVirtualDispatchResolver resolver,
        TypeKey declaringType,
        IReadOnlyDictionary<int, SemanticExpression> singleAssignments,
        IReadOnlyDictionary<int, ImmutableArray<SemanticExpression>> assignments,
        IReadOnlyDictionary<int, SemanticExpression> reaching)
    {
        if (expression is not SemanticExpression.NewObject created
            || !IsDelegateType(created.ObjectType)
            || created.Arguments.Length is not (2 or 3)
            || created.Arguments.Length == 3 && !IsZero(created.Arguments[2]))
        {
            return null;
        }

        var methodArg = created.Arguments[1];
        if (IsMetadataUsage(methodArg))
        {
            return created.Arguments.Length == 2
                ? null
                : created with { Arguments = created.Arguments[..2] };
        }

        // 虚方法的方法组（AdsDebugScreen `Label("Enabled", config.enabled.ToString)`）：codegen 从目标的 klass->vtable[slot]
        // 取出 VirtualInvokeData 里的 MethodInfo*，不经 interfaceOffsets。槽按目标的静态类型定（装箱的值按装箱的类型）。
        var target = created.Arguments[0];
        if (TryDirectVirtualSlot(methodArg, target, layout, singleAssignments, out var virtualSlot)
            && ResolveVirtualOnReceiver(
                target,
                BoxedType(target, singleAssignments)
                    ?? ReceiverDeclaredType(target, declaringType, singleAssignments, resolver.InstanceFields, resolver as INamedMethodResolver),
                virtualSlot,
                resolver) is { } virtualInfo)
        {
            return created with
            {
                Arguments =
                [
                    target,
                    new SemanticExpression.RuntimeIntrinsic(MethodUsage(virtualInfo), [], methodArg.Type, methodArg.Evidence)
                ]
            };
        }

        if (FindInterfaceRelativeSlot(
                methodArg, layout, singleAssignments, assignments, reaching) is not { } slot)
        {
            return null;
        }

        var resolvedName = FindInterfaceFromMethodArg(
                methodArg, singleAssignments, assignments, reaching)
            ?? interfaceName;
        if (resolvedName is null
            || resolver.ResolveInterfaceMethod(resolvedName, slot, declaringType) is not { } info)
        {
            return null;
        }

        var usage = MethodUsage(info);
        return created with
        {
            Arguments =
            [
                created.Arguments[0],
                new SemanticExpression.RuntimeIntrinsic(
                    usage,
                    [],
                    methodArg.Type,
                    methodArg.Evidence)
            ]
        };
    }

    /// <summary>目标是一次装箱（<c>box(klass(T), v)</c>）时的 T：vtable 是装出来那个对象的类的。</summary>
    private static TypeKey? BoxedType(
        SemanticExpression target,
        IReadOnlyDictionary<int, SemanticExpression> assignments) =>
        Unwrap(target, assignments) is SemanticExpression.RuntimeIntrinsic { Operation: RuntimeOperation.Box, Arguments: [var klass, ..] }
        && TypeKeyOf(klass) is { Name.Length: > 0 } boxed
            ? boxed
            : null;

    private static string? FindInterfaceFromMethodArg(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> singleAssignments,
        IReadOnlyDictionary<int, ImmutableArray<SemanticExpression>> assignments,
        IReadOnlyDictionary<int, SemanticExpression> reaching)
    {
        foreach (var candidate in ReachableDefinitions(
                     expression, singleAssignments, assignments, reaching, 0))
        {
            if (candidate is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "call.unknown",
                    Arguments.Length: >= 2
                } call
                && InterfaceNameOf(call.Arguments[1], singleAssignments, assignments) is { } name
                && !IsDelegateFullName(name))
            {
                return name;
            }
        }

        return null;
    }

    private static int? FindInterfaceRelativeSlot(
        SemanticExpression expression,
        InterfaceDispatchFacts layout,
        IReadOnlyDictionary<int, SemanticExpression> singleAssignments,
        IReadOnlyDictionary<int, ImmutableArray<SemanticExpression>> assignments,
        IReadOnlyDictionary<int, SemanticExpression> reaching)
    {
        var slow = new HashSet<int>();
        var any = new HashSet<int>();
        CollectInterfaceSlots(
            expression,
            layout,
            singleAssignments,
            assignments,
            reaching,
            slow,
            any,
            0);
        if (slow.Count == 1)
        {
            return slow.First();
        }

        return any.Count == 1 ? any.First() : null;
    }

    private static void CollectInterfaceSlots(
        SemanticExpression expression,
        InterfaceDispatchFacts layout,
        IReadOnlyDictionary<int, SemanticExpression> singleAssignments,
        IReadOnlyDictionary<int, ImmutableArray<SemanticExpression>> assignments,
        IReadOnlyDictionary<int, SemanticExpression> reaching,
        HashSet<int> slowSlots,
        HashSet<int> slots,
        int depth)
    {
        if (depth > 12)
        {
            return;
        }

        switch (expression)
        {
            case SemanticExpression.Local local
                when reaching.TryGetValue(local.Id, out var reached):
                CollectInterfaceSlots(
                    reached,
                    layout,
                    singleAssignments,
                    assignments,
                    reaching,
                    slowSlots,
                    slots,
                    depth + 1);
                break;
            case SemanticExpression.Local local
                when singleAssignments.TryGetValue(local.Id, out var definition):
                CollectInterfaceSlots(
                    definition,
                    layout,
                    singleAssignments,
                    assignments,
                    reaching,
                    slowSlots,
                    slots,
                    depth + 1);
                break;
            case SemanticExpression.Local local
                when assignments.TryGetValue(local.Id, out var values):
                foreach (var value in values)
                {
                    CollectInterfaceSlots(
                        value,
                        layout,
                        singleAssignments,
                        assignments,
                        reaching,
                        slowSlots,
                        slots,
                        depth + 1);
                }

                break;
            case SemanticExpression.RuntimeIntrinsic
            {
                Name: "call.unknown",
                Arguments.Length: >= 3
            } call
                when SmallConstant(call.Arguments[2]) is { } resolved
                    && InterfaceNameOf(call.Arguments[1], singleAssignments, assignments)
                        is { } name
                    && !IsDelegateFullName(name):
                slowSlots.Add(resolved);
                slots.Add(resolved);
                break;
            case SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown" or "load.compound" or "load.compound_part",
                Arguments.Length: >= 1
            } load:
                if (FindRelativeSlotInSum(load.Arguments[0], layout, singleAssignments)
                    is { } fromAddress)
                {
                    slots.Add(fromAddress);
                }

                CollectInterfaceSlots(
                    load.Arguments[0],
                    layout,
                    singleAssignments,
                    assignments,
                    reaching,
                    slowSlots,
                    slots,
                    depth + 1);
                break;
            default:
                if (FindRelativeSlotInSum(expression, layout, singleAssignments) is { } fromSum)
                {
                    slots.Add(fromSum);
                }

                break;
        }
    }

    private static IEnumerable<SemanticExpression> ReachableDefinitions(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> singleAssignments,
        IReadOnlyDictionary<int, ImmutableArray<SemanticExpression>> assignments,
        IReadOnlyDictionary<int, SemanticExpression> reaching,
        int depth)
    {
        if (depth > 10)
        {
            yield break;
        }

        yield return expression;
        switch (expression)
        {
            case SemanticExpression.Local local
                when reaching.TryGetValue(local.Id, out var reached):
                foreach (var inner in ReachableDefinitions(
                             reached, singleAssignments, assignments, reaching, depth + 1))
                {
                    yield return inner;
                }

                break;
            case SemanticExpression.Local local
                when singleAssignments.TryGetValue(local.Id, out var definition):
                foreach (var inner in ReachableDefinitions(
                             definition, singleAssignments, assignments, reaching, depth + 1))
                {
                    yield return inner;
                }

                break;
            case SemanticExpression.Local local
                when assignments.TryGetValue(local.Id, out var values):
                foreach (var value in values)
                {
                    foreach (var inner in ReachableDefinitions(
                                 value, singleAssignments, assignments, reaching, depth + 1))
                    {
                        yield return inner;
                    }
                }

                break;
            case SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown" or "load.compound" or "load.compound_part",
                Arguments.Length: >= 1
            } load:
                foreach (var inner in ReachableDefinitions(
                             load.Arguments[0],
                             singleAssignments,
                             assignments,
                             reaching,
                             depth + 1))
                {
                    yield return inner;
                }

                break;
        }
    }

    private static int? FindRelativeSlotInSum(
        SemanticExpression expression,
        InterfaceDispatchFacts layout,
        IReadOnlyDictionary<int, SemanticExpression> singleAssignments)
    {
        var constants = new List<long>();
        CollectAdditiveConstants(expression, singleAssignments, constants, 0);
        var hasVtable = constants.Any(value => value == layout.Vtable);
        var slots = constants
            .Where(value => value is >= 0 and <= 63 && value != layout.Vtable)
            .Select(value => (int)value)
            .Distinct()
            .ToArray();
        return hasVtable && slots.Length == 1 ? slots[0] : null;
    }

    private static void CollectAdditiveConstants(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> singleAssignments,
        List<long> constants,
        int depth)
    {
        if (depth > 12)
        {
            return;
        }

        switch (expression)
        {
            case SemanticExpression.Local local
                when singleAssignments.TryGetValue(local.Id, out var definition):
                CollectAdditiveConstants(definition, singleAssignments, constants, depth + 1);
                break;
            case SemanticExpression.Constant { Value: { } raw }
                when TryConvertToInt(raw) is { } number:
                constants.Add(number);
                break;
            case SemanticExpression.Binary { Operator: "+" or "add" } binary:
                CollectAdditiveConstants(binary.Left, singleAssignments, constants, depth + 1);
                CollectAdditiveConstants(binary.Right, singleAssignments, constants, depth + 1);
                break;
            case SemanticExpression.RuntimeIntrinsic
            {
                Name: "arm64.add" or "ptr.add",
                Arguments.Length: 2
            } add:
                CollectAdditiveConstants(add.Arguments[0], singleAssignments, constants, depth + 1);
                CollectAdditiveConstants(add.Arguments[1], singleAssignments, constants, depth + 1);
                break;
            case SemanticExpression.RuntimeIntrinsic intrinsic:
                foreach (var argument in intrinsic.Arguments)
                {
                    CollectAdditiveConstants(argument, singleAssignments, constants, depth + 1);
                }

                break;
        }
    }

    private bool IsDelegateType(TypeKey type) =>
        type.Namespace == "System" && IsDelegateSimpleName(type.Name)
        || t_instanceFields?.IsAssignableTo(type, new TypeKey(CoreLibAssemblyName(), "System", "MulticastDelegate")) == true;

    private static bool IsDelegateFullName(string name)
    {
        var simple = name.Contains('.', StringComparison.Ordinal)
            ? name[(name.LastIndexOf('.') + 1)..]
            : name;
        return IsDelegateSimpleName(simple);
    }

    private static bool IsDelegateSimpleName(string name) =>
        name.StartsWith("Action", StringComparison.Ordinal)
        || name.StartsWith("Func", StringComparison.Ordinal);

    private static bool IsZero(SemanticExpression expression) =>
        expression is SemanticExpression.Constant { Value: null or 0 or 0L or 0UL or 0U };

    private static string MethodUsage(DispatchMethodInfo info)
    {
        var type = info.Method.DeclaringType;
        return string.IsNullOrEmpty(type.Assembly)
            ? $"metadata.method::{type.FullName}::{info.Name}"
            : $"metadata.method:{type.Assembly}:{type.FullName}::{info.Name}";
    }
}
