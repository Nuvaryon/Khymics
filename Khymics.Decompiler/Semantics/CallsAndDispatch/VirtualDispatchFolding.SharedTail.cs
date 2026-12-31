using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public sealed partial class VirtualDispatchFolding
{
    /// <summary>
    /// 同一接收者上两个接口方法被 clang 尾部合并成一次 <c>ldp; blr</c> 时，
    /// 共享块里的 <c>call.indirect</c> 同时被两条「pair.offset + slot」路径到达。
    /// 槽是编译期常量，出现在 <c>(pair.offset + slot) &lt;&lt; 4</c> /
    /// <c>arm64.add(klass, slot + pair.offset)</c> 或慢路径
    /// <c>il2cpp_codegen_get_interface_invoke_data(slot, …)</c> 里——这是
    /// 2020–6000 同一套 <c>Il2CppClass.interfaceOffsets</c> 布局，不是某个游戏的形状。
    ///
    /// 按到达槽把这次 blr 拆回各臂上的命名接口调用，再把 interfaceOffsets 搜索
    /// 改成直落到那一臂；搜索循环本身没有源码对应。
    /// </summary>
    /// <summary>IL2CPP_TRACE_SHAREDTAIL=1：共享接口尾巴的各臂（块、接口、槽）与放弃原因。</summary>
    private static readonly bool s_traceSharedTail = Environment.GetEnvironmentVariable("IL2CPP_TRACE_SHAREDTAIL") == "1";

    private VirtualDispatchFoldingResult SpecializeSharedInterfaceTails(
        SemanticMethod method,
        IVirtualDispatchResolver resolver,
        IAbiLayoutClassifier? abi)
    {
        var effectiveLayout = resolver.DispatchLayout is { Vtable: > 0, InterfaceOffsetPairSize: > 0 } explicitLayout
            ? explicitLayout
            : EffectiveVtableLayout(resolver) ?? resolver.DispatchLayout;
        if (effectiveLayout is not { } layout)
        {
            return new VirtualDispatchFoldingResult(method, 0);
        }

        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var predecessors = BuildPredecessors(method);
        var singleAssignments = SingleAssignments(method);
        AddAgreedMultiAssignments(method, singleAssignments, layout);
        var assignments = AllAssignments(method);
        var rewritten = new Dictionary<int, SemanticBlock>();
        var folded = 0;
        var nextLocal = NextLocalId(method);
        int Fresh() => nextLocal++;

        foreach (var callBlock in method.Blocks)
        {
            if (rewritten.ContainsKey(callBlock.Id)
                || FindIndirectCall(callBlock) is not { } indirect
                || indirect.Call.Arguments.Length < 2
                || CallContinuation(callBlock, indirect.Index) is not { } continuation)
            {
                continue;
            }

            var callReceiverKey = ReceiverKey(indirect.Call.Arguments[0]);
            var callPrefix = indirect.Index > 0
                ? callBlock.Statements[..indirect.Index]
                : ImmutableArray<SemanticStatement>.Empty;
            if (CollectSlotOrigins(
                    callBlock.Id,
                    callReceiverKey,
                    indirect.Call,
                    callPrefix,
                    blocks,
                    predecessors,
                    layout,
                    singleAssignments,
                    assignments) is not { Count: >= 2 } origins)
            {
                continue;
            }

            var distinct = origins
                .Select(origin => (origin.IsVirtual, origin.InterfaceName, origin.Slot, origin.Closed))
                .Distinct()
                .ToArray();
            if (s_traceSharedTail)
            {
                Console.Error.WriteLine(
                    $"[sharedtail] B{callBlock.Id} origins="
                    + string.Join(",", origins.Select(origin =>
                        origin.IsVirtual
                            ? $"B{origin.BlockId}:virtual#{origin.Slot}"
                            : $"B{origin.BlockId}:{origin.InterfaceName}#{origin.Slot}")));
            }

            if (distinct.Length < 2)
            {
                continue;
            }

            var extras = CollectFramePassedAggregates(
                method, callBlock, indirect.Index, singleAssignments, abi);
            var readAfter = ReadAfterCall(continuation, blocks);
            var specialized = new Dictionary<int, SemanticBlock>();
            var ok = true;
            foreach (var origin in origins)
            {
                var armSingles = OverlayArmAssignments(origin.BlockId, origin.PathToCall, blocks, singleAssignments, callPrefix);
                SemanticExpression.Call call;
                if (origin.IsVirtual)
                {
                    var armDeclared = ReceiverDeclaredType(
                        origin.Receiver,
                        method.Method.DeclaringType,
                        armSingles,
                        resolver.InstanceFields,
                        resolver as INamedMethodResolver);
                    if (ResolveVirtualOnReceiver(origin.Receiver, armDeclared, origin.Slot, resolver) is not { } vInfo
                        || IsLeftoverArrayThis(origin.Receiver, vInfo.Method.DeclaringType)
                        || TryExtractUserArguments(indirect.Call, vInfo, armSingles, abi, extras) is not { } vArgs)
                    {
                        if (s_traceSharedTail)
                        {
                            Console.Error.WriteLine($"[sharedtail] B{callBlock.Id} 臂 B{origin.BlockId} 虚槽 {origin.Slot}：定名 / 取实参失败");
                        }

                        ok = false;
                        break;
                    }

                    call = new SemanticExpression.Call(
                        vInfo.Method,
                        vInfo.Name,
                        origin.Receiver,
                        vArgs,
                        CallDispatch.Virtual,
                        vInfo.ReturnType ?? indirect.Call.Type,
                        indirect.Call.Evidence,
                        vInfo.ParameterTypes,
                        StructureReturn: IndirectResultAbi.Admit(vInfo.ReturnType, indirect.Call.StructureReturn, abi));
                }
                else
                {
                    if (resolver.ResolveInterfaceMethod(
                            origin.InterfaceName,
                            origin.Slot,
                            method.Method.DeclaringType) is not { } resolved
                        || Inflate(resolved, origin.Closed) is not { } info
                        || TryExtractUserArguments(
                            indirect.Call, info, armSingles, abi, extras) is not { } userArguments)
                    {
                        if (s_traceSharedTail)
                        {
                            Console.Error.WriteLine($"[sharedtail] B{callBlock.Id} 臂 B{origin.BlockId} 槽 {origin.Slot}：定名 / 取实参失败");
                        }

                        ok = false;
                        break;
                    }

                    call = new SemanticExpression.Call(
                        info.Method,
                        info.Name,
                        origin.Receiver,
                        userArguments,
                        CallDispatch.Interface,
                        info.ReturnType ?? indirect.Call.Type,
                        indirect.Call.Evidence,
                        info.ParameterTypes,
                        InferStructureReturn(
                            continuation.BlockId is { } continuationBlock
                                ? blocks.GetValueOrDefault(continuationBlock)
                                : null,
                            info,
                            armSingles));
                }

                // 臂上只留副作用和之后要读的局部（这次调用自己读的、臂上算好的实参在 RewriteOriginWithCall 里一并留下并按臂换号）。
                if (RewriteOriginWithCall(
                        origin,
                        call,
                        callBlock.Statements[indirect.Index],
                        continuation,
                        blocks,
                        specialized,
                        readAfter,
                        Fresh,
                        callPrefix) is not { } next)
                {
                    if (s_traceSharedTail)
                    {
                        Console.Error.WriteLine($"[sharedtail] B{callBlock.Id} 臂 B{origin.BlockId}：改写失败");
                    }

                    ok = false;
                    break;
                }

                specialized[origin.BlockId] = next;
            }

            if (!ok || specialized.Keys.Any(rewritten.ContainsKey))
            {
                if (ok && s_traceSharedTail)
                {
                    Console.Error.WriteLine($"[sharedtail] B{callBlock.Id}：臂块已被别处改写");
                }

                continue;
            }

            foreach (var (id, block) in specialized)
            {
                rewritten[id] = block;
            }

            var interfaceOrigins = origins.Where(o => !o.IsVirtual).ToList();
            if (interfaceOrigins.Count > 0
                && SkipOffsetSearches(
                    interfaceOrigins,
                    layout,
                    singleAssignments,
                    blocks,
                    rewritten) is { } skipped)
            {
                foreach (var (id, block) in skipped)
                {
                    rewritten[id] = block;
                }
            }

            folded += specialized.Count;
        }

        return rewritten.Count == 0
            ? new VirtualDispatchFoldingResult(method, 0)
            : new VirtualDispatchFoldingResult(
                SemanticReachability.KeepReachable(method, rewritten),
                folded);
    }

    /// <summary>
    /// 几次普通虚调用被 clang 尾部合并成一次 <c>blr</c>：各臂把实参放好、从同一个接收者的 vtable 取各自的槽
    /// （Newtonsoft JsonWriter.WriteValue 的 decimal? / Guid? / DateTimeOffset? 三臂：<c>ldr x10, [klass, #2168]</c> / <c>#2216</c> / <c>#2200</c>），
    /// 跳进同一个 <c>blr x10</c>。方法指针局部于是有几处定义，单定义表里没有它，槽号认不出，整次调用留成 call.indirect。
    /// 按到达调用块的每条路径上那一处定义定槽（接收者 klass 上的 vtable 项，不同臂的槽不同），每臂写回它自己的具名虚调用。
    /// 各臂槽号都一样的情形 <see cref="AddAgreedMultiAssignments"/> 已经认，这里只收槽号不止一种的。
    /// </summary>
    private VirtualDispatchFoldingResult SpecializeSharedVirtualTails(
        SemanticMethod method,
        IVirtualDispatchResolver resolver,
        IAbiLayoutClassifier? abi)
    {
        var effectiveLayout = resolver.DispatchLayout is { Vtable: > 0, InterfaceOffsetPairSize: > 0 } explicitLayout
            ? explicitLayout
            : EffectiveVtableLayout(resolver) ?? resolver.DispatchLayout;
        if (effectiveLayout is not { } layout)
        {
            return new VirtualDispatchFoldingResult(method, 0);
        }

        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var predecessors = BuildPredecessors(method);
        var singleAssignments = SingleAssignments(method);
        AddAgreedMultiAssignments(method, singleAssignments, layout);
        var rewritten = new Dictionary<int, SemanticBlock>();
        var folded = 0;
        var nextLocal = NextLocalId(method);
        int Fresh() => nextLocal++;
        foreach (var callBlock in method.Blocks)
        {
            if (rewritten.ContainsKey(callBlock.Id)
                || FindIndirectCall(callBlock) is not { } indirect
                || indirect.Call.Arguments is not [var receiver, .., SemanticExpression.Local target]
                || singleAssignments.ContainsKey(target.Id)
                || CallContinuation(callBlock, indirect.Index) is not { } continuation
                || VirtualSlotOrigins(callBlock.Id, target.Id, receiver, blocks, predecessors, layout, singleAssignments) is not { Count: >= 2 } origins
                || origins.Select(origin => origin.Slot).Distinct().Count() < 2)
            {
                continue;
            }

            var declared = ReceiverDeclaredType(receiver, method.Method.DeclaringType, singleAssignments, resolver.InstanceFields, resolver as INamedMethodResolver);
            var extras = CollectFramePassedAggregates(method, callBlock, indirect.Index, singleAssignments, abi);
            var readAfter = ReadAfterCall(continuation, blocks);
            var specialized = new Dictionary<int, SemanticBlock>();
            var ok = true;
            foreach (var origin in origins)
            {
                if (ResolveVirtualOnReceiver(receiver, declared, origin.Slot, resolver) is not { } info
                    || IsLeftoverArrayThis(receiver, info.Method.DeclaringType)
                    || TryExtractUserArguments(indirect.Call, info, singleAssignments, abi, extras) is not { } userArguments)
                {
                    ok = false;
                    break;
                }

                var call = new SemanticExpression.Call(
                    info.Method,
                    info.Name,
                    receiver,
                    userArguments,
                    CallDispatch.Virtual,
                    info.ReturnType ?? indirect.Call.Type,
                    indirect.Call.Evidence,
                    info.ParameterTypes,
                    StructureReturn: IndirectResultAbi.Admit(info.ReturnType, indirect.Call.StructureReturn, abi));
                // 臂上只留副作用和之后要读的局部；这次调用自己读的局部（臂上算好的实参）在 RewriteOriginWithCall 里一并留下。
                if (RewriteOriginWithCall(
                        origin,
                        call,
                        callBlock.Statements[indirect.Index],
                        continuation,
                        blocks,
                        specialized,
                        readAfter,
                        Fresh,
                        indirect.Index > 0 ? callBlock.Statements[..indirect.Index] : ImmutableArray<SemanticStatement>.Empty) is not { } next)
                {
                    ok = false;
                    break;
                }

                specialized[origin.BlockId] = next;
            }

            if (!ok || specialized.Keys.Any(rewritten.ContainsKey) || specialized.Count != origins.Count)
            {
                continue;
            }

            foreach (var (id, block) in specialized)
            {
                rewritten[id] = block;
            }

            folded += specialized.Count;
        }

        return rewritten.Count == 0
            ? new VirtualDispatchFoldingResult(method, 0)
            : new VirtualDispatchFoldingResult(
                SemanticReachability.KeepReachable(method, rewritten),
                folded);
    }

    /// <summary>
    /// 到达调用块的每条路径上给方法指针局部 <paramref name="target"/> 赋值的那一块（中间只隔着只有一句跳转的中转块），
    /// 以及那一处定义取的 vtable 槽。有一条路径对不上（定义不在臂上、取的不是接收者 klass 上的 vtable 项）就整体放弃。
    /// </summary>
    private static List<SlotOrigin>? VirtualSlotOrigins(
        int callBlockId,
        int target,
        SemanticExpression receiver,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, IReadOnlyList<int>> predecessors,
        InterfaceDispatchFacts layout,
        IReadOnlyDictionary<int, SemanticExpression> singleAssignments)
    {
        var origins = new List<SlotOrigin>();
        var seen = new HashSet<int> { callBlockId };
        var pending = new Stack<(int Id, ImmutableArray<int> Path)>();
        if (!predecessors.TryGetValue(callBlockId, out var start))
        {
            return null;
        }

        foreach (var predecessor in start)
        {
            pending.Push((predecessor, [predecessor]));
        }

        while (pending.TryPop(out var item))
        {
            if (!seen.Add(item.Id) || !blocks.TryGetValue(item.Id, out var block))
            {
                return null;
            }

            var definition = block.Statements
                .OfType<SemanticStatement.Assign>()
                .LastOrDefault(assign => assign.Target is SemanticExpression.Local local && local.Id == target);
            if (definition is not null)
            {
                if (!TryMemoryOffset(Unwrap(definition.Value, singleAssignments), singleAssignments, out var basis, out var offset)
                    || !IsKlassOf(basis, receiver, singleAssignments)
                    || VtableSlot(offset, layout) is not { } slot)
                {
                    return null;
                }

                origins.Add(new SlotOrigin(item.Id, string.Empty, slot, item.Path, receiver));
                continue;
            }

            // 只有一句跳转的中转块，或只含纯局部 φ 拷贝 + 末尾无条件跳转的临界边跳板（如 JsonWriter.WriteValue
            // 多臂合流前各臂把实参/caller-saved 拷贝进汇合 φ 局部）：继续往上追至定义 target 的臂块，
            // RewriteOriginWithCall 会把路径上需要的实参赋值一并保留并按臂独立重命名。
            if (!IsPureRelayBlock(block, target)
                || !predecessors.TryGetValue(item.Id, out var upstream)
                || upstream.Count == 0)
            {
                return null;
            }

            foreach (var predecessor in upstream)
            {
                pending.Push((predecessor, item.Path.Insert(0, predecessor)));
            }
        }

        return origins;

        static bool IsPureRelayBlock(SemanticBlock block, int targetLocal)
        {
            if (block.Statements.IsDefaultOrEmpty
                || block.Statements[^1] is not SemanticStatement.Branch)
            {
                return false;
            }

            for (var i = 0; i < block.Statements.Length - 1; i++)
            {
                if (block.Statements[i] is not SemanticStatement.Assign { Target: SemanticExpression.Local loc, Value: var value }
                    || loc.Id == targetLocal
                    || !IsPureRelayValue(value))
                {
                    return false;
                }
            }

            return true;
        }
    }

    private static bool IsPureRelayValue(SemanticExpression value) => value switch
    {
        SemanticExpression.Local
            or SemanticExpression.Parameter
            or SemanticExpression.Constant
            or SemanticExpression.Unknown => true,
        SemanticExpression.Unary { Operator: "cast" or "zero_extend" or "sign_extend" or "truncate" or "as", Operand: var inner } =>
            IsPureRelayValue(inner),
        _ => false
    };

    private sealed record SlotOrigin(
        int BlockId,
        string InterfaceName,
        int Slot,
        ImmutableArray<int> PathToCall,
        SemanticExpression Receiver,
        TypeKey? Closed = null,
        bool IsVirtual = false);

    /// <summary>
    /// <c>blr</c> 后面是跳到汇合块，或者方法就在这里 <c>ret</c>。
    /// void 接口调用经常是 <c>blr; ret</c>，没有单独的续块。
    /// </summary>
    private readonly record struct TailAfterCall(int? BlockId, SemanticStatement.Return? Return, bool CallIsReturn = false);

    private static TailAfterCall? CallContinuation(SemanticBlock callBlock, int callIndex)
    {
        if (callBlock.Statements[callIndex] is SemanticStatement.Return returned
            && FindNestedIndirectCall(returned) is not null)
        {
            return new TailAfterCall(null, returned, CallIsReturn: true);
        }

        for (var index = callIndex + 1; index < callBlock.Statements.Length; index++)
        {
            switch (callBlock.Statements[index])
            {
                case SemanticStatement.Branch branch:
                    return new TailAfterCall(branch.TargetBlock, null);
                case SemanticStatement.Return tail:
                    return new TailAfterCall(null, tail);
                case SemanticStatement.Assign assign
                    when IsSlotComputationAssign(assign):
                    continue;
                default:
                    return null;
            }
        }

        return null;
    }

    private static IReadOnlyDictionary<int, SemanticExpression> OverlayArmAssignments(
        int originBlockId,
        ImmutableArray<int> path,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, SemanticExpression> singleAssignments,
        ImmutableArray<SemanticStatement> callPrefix = default)
    {
        Dictionary<int, SemanticExpression>? overlaid = null;
        var orderedIds = originBlockId >= 0 ? path.Insert(0, originBlockId).Distinct() : path.Distinct();
        foreach (var id in orderedIds)
        {
            if (!blocks.TryGetValue(id, out var block))
            {
                continue;
            }

            foreach (var stmt in block.Statements)
            {
                if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local loc, Value: var val }
                    && !(val is SemanticExpression.Local { Id: var selfId } && selfId == loc.Id))
                {
                    overlaid ??= new Dictionary<int, SemanticExpression>(singleAssignments);
                    overlaid[loc.Id] = val;
                }
            }
        }

        if (!callPrefix.IsDefaultOrEmpty)
        {
            foreach (var stmt in callPrefix)
            {
                if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local loc, Value: var val }
                    && !(val is SemanticExpression.Local { Id: var selfId } && selfId == loc.Id))
                {
                    overlaid ??= new Dictionary<int, SemanticExpression>(singleAssignments);
                    overlaid[loc.Id] = val;
                }
            }
        }

        return overlaid ?? singleAssignments;
    }

    private static List<SlotOrigin>? CollectSlotOrigins(
        int callBlockId,
        int? receiverKey,
        SemanticExpression.RuntimeIntrinsic indirectCall,
        ImmutableArray<SemanticStatement> callPrefix,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, IReadOnlyList<int>> predecessors,
        InterfaceDispatchFacts layout,
        IReadOnlyDictionary<int, SemanticExpression> singleAssignments,
        IReadOnlyDictionary<int, ImmutableArray<SemanticExpression>> assignments)
    {
        var callReceiver = indirectCall.Arguments[0];
        var origins = new List<SlotOrigin>();
        var seen = new HashSet<int> { callBlockId };
        var pending = new Stack<(int Id, ImmutableArray<int> Path)>();
        if (!predecessors.TryGetValue(callBlockId, out var start))
        {
            return null;
        }

        foreach (var pred in start)
        {
            pending.Push((pred, [pred]));
        }

        while (pending.TryPop(out var item))
        {
            if (!seen.Add(item.Id) || !blocks.TryGetValue(item.Id, out var block))
            {
                continue;
            }

            if (TryOriginSlot(
                    block,
                    item.Path,
                    receiverKey,
                    callReceiver,
                    indirectCall,
                    callPrefix,
                    blocks,
                    predecessors,
                    layout,
                    singleAssignments,
                    assignments) is { } origin)
            {
                origins.Add(origin);
                continue;
            }

            if (!IsArmBlock(block)
                || !predecessors.TryGetValue(item.Id, out var preds))
            {
                // 一条前驱对不上（慢路径 / 用户块）不否决其它臂已经认清的槽。
                continue;
            }

            foreach (var pred in preds)
            {
                pending.Push((pred, item.Path.Insert(0, pred)));
            }
        }

        return origins.Count == 0 ? null : origins;
    }

    private static SlotOrigin? TryOriginSlot(
        SemanticBlock block,
        ImmutableArray<int> path,
        int? receiverKey,
        SemanticExpression callReceiver,
        SemanticExpression.RuntimeIntrinsic indirectCall,
        ImmutableArray<SemanticStatement> callPrefix,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, IReadOnlyList<int>> predecessors,
        InterfaceDispatchFacts layout,
        IReadOnlyDictionary<int, SemanticExpression> singleAssignments,
        IReadOnlyDictionary<int, ImmutableArray<SemanticExpression>> assignments)
    {
        var armReceiver = ReceiverAlong(block.Id, path, callReceiver, blocks);
        var armReceiverKey = ReceiverKey(armReceiver) ?? receiverKey;
        var along = InterfaceAlong(path, blocks, singleAssignments, assignments);
        var interfaceName = along?.Name;
        var closed = along?.Closed;
        int? slot = null;
        int? phiSlotLocalId = null;

        // Check if `callPrefix` (inside `callBlock` before `call.indirect`) or a relay block along `path`
        // performs `call.unknown(recv, typeof(IFace), slotLocal)` with a Phi-merged slot local.
        foreach (var tailStmt in path.Where(id => id != block.Id && blocks.ContainsKey(id))
            .SelectMany(id => blocks[id].Statements)
            .Concat(callPrefix))
        {
            var tailVal = tailStmt switch
            {
                SemanticStatement.Assign a => a.Value,
                SemanticStatement.Expression e => e.Value,
                _ => null
            };
            if (tailVal is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "call.unknown" or "il2cpp.interface",
                    Arguments.Length: >= 3,
                    CallsResolvedMethod: false
                } tailResolve)
            {
                if ((ReceiverKey(tailResolve.Arguments[0]) == armReceiverKey || ReceiverKey(tailResolve.Arguments[0]) == receiverKey)
                    && InterfaceOf(tailResolve.Arguments[1], singleAssignments, assignments) is { } tailNamed01
                    && tailResolve.Arguments[2] is SemanticExpression.Local { Id: var sId2 })
                {
                    interfaceName ??= tailNamed01.Name;
                    closed ??= tailNamed01.Closed;
                    phiSlotLocalId = sId2;
                }
                else if (tailResolve.Arguments[0] is SemanticExpression.Local { Id: var sId0 }
                    && (ReceiverKey(tailResolve.Arguments[1]) == armReceiverKey || ReceiverKey(tailResolve.Arguments[1]) == receiverKey)
                    && InterfaceOf(tailResolve.Arguments[2], singleAssignments, assignments) is { } tailNamed12)
                {
                    interfaceName ??= tailNamed12.Name;
                    closed ??= tailNamed12.Closed;
                    phiSlotLocalId = sId0;
                }
            }
        }

        foreach (var statement in block.Statements)
        {
            var value = statement switch
            {
                SemanticStatement.Assign assign => assign.Value,
                SemanticStatement.Expression expression => expression.Value,
                _ => null
            };
            if (value is null)
            {
                continue;
            }

            if (TryFoundPathSlot(value, layout, singleAssignments) is { } found)
            {
                slot = found;
            }

            if (value is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "call.unknown" or "il2cpp.interface",
                    Arguments.Length: >= 3
                } resolve)
            {
                var matched = (armReceiverKey is { } ak ? MatchInterfaceResolve(resolve, ak, singleAssignments, assignments) : null)
                    ?? (receiverKey is { } rk && rk != armReceiverKey ? MatchInterfaceResolve(resolve, rk, singleAssignments, assignments) : null);
                if (matched is { } m)
                {
                    if (interfaceName is null)
                    {
                        interfaceName = m.Name;
                        closed = m.Closed;
                    }

                    slot = m.Slot;
                }
            }

            if (statement is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local assignedTarget,
                    Value: var constRhs
                }
                && SmallConstant(Unwrap(constRhs, singleAssignments)) is { } assigned
                && interfaceName is not null
                && (phiSlotLocalId is null || assignedTarget.Id == phiSlotLocalId.Value))
            {
                if (phiSlotLocalId == assignedTarget.Id)
                {
                    slot = assigned;
                }
                else
                {
                    slot ??= assigned;
                }
            }

            if (interfaceName is null && InterfaceOf(value, singleAssignments, assignments) is { } named)
            {
                interfaceName = named.Name;
                closed = named.Closed;
            }
        }

        // 不能扫整方法的 metadata.type：同一方法里还有 as MonoBehaviour、
        // 显示类、委托类型，FindFastPathInterface 会因撞名放弃。
        // 接口名在到达这块的 interfaceOffsets 搜索里，那才是这次派发的接口。
        if (interfaceName is null
            && slot is not null
            && (InterfaceReaching(block.Id, layout, blocks, predecessors, singleAssignments, assignments)
                ?? FindFastPathInterface(blocks.Values, singleAssignments, assignments)) is { } reached)
        {
            interfaceName = reached.Name;
            closed = reached.Closed;
        }

        if (interfaceName is { } name && slot is { } s)
        {
            return new SlotOrigin(
                block.Id,
                name,
                s,
                path,
                armReceiver,
                closed,
                IsVirtual: false);
        }

        // Heterogeneous or Phi-Slot Virtual Arm: check if `block` supplies the arm-specific definition
        // (either `targetPtrLocalId` directly or a Phi-merged virtual slot index local consumed in `callPrefix` / `path`)
        // that resolves `indirectCall.Arguments[^1]` to a virtual/lazy-vtable slot on `armReceiver`.
        if (indirectCall.Arguments.Length >= 2)
        {
            var pathWithoutOrigin = path.Remove(block.Id);
            var withoutBlockSingles = OverlayArmAssignments(-1, pathWithoutOrigin, blocks, singleAssignments, callPrefix);
            if (!TryDirectVirtualSlot(indirectCall.Arguments[^1], armReceiver, layout, withoutBlockSingles, out _))
            {
                var armSingles = OverlayArmAssignments(block.Id, path, blocks, singleAssignments, callPrefix);
                if (TryDirectVirtualSlot(indirectCall.Arguments[^1], armReceiver, layout, armSingles, out var virtualSlot))
                {
                    return new SlotOrigin(
                        block.Id,
                        string.Empty,
                        virtualSlot,
                        path,
                        armReceiver,
                        Closed: null,
                        IsVirtual: true);
                }
            }
        }

        return null;
    }

    /// <summary>
    /// 共享 <c>blr</c> 的接收者是各臂拷进同一个 φ 的局部。
    /// 槽所在的那一臂才知道真正的对象；用 φ 会在删掉拷贝之后变成 default。
    /// </summary>
    private static SemanticExpression ReceiverAlong(
        int originBlockId,
        ImmutableArray<int> path,
        SemanticExpression receiver,
        IReadOnlyDictionary<int, SemanticBlock> blocks)
    {
        if (receiver is not SemanticExpression.Local local)
        {
            return receiver;
        }

        SemanticExpression? found = null;
        foreach (var id in path.Insert(0, originBlockId).Distinct())
        {
            if (!blocks.TryGetValue(id, out var block))
            {
                continue;
            }

            foreach (var statement in block.Statements)
            {
                if (statement is not SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local target,
                        Value: var value
                    }
                    || target.Id != local.Id)
                {
                    continue;
                }

                if (value is SemanticExpression.Local { Id: var source } && source == local.Id)
                {
                    continue;
                }

                found = value;
            }
        }

        return found ?? receiver;
    }

    private static (string Name, TypeKey? Closed)? InterfaceReaching(
        int originId,
        InterfaceDispatchFacts layout,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, IReadOnlyList<int>> predecessors,
        IReadOnlyDictionary<int, SemanticExpression> singleAssignments,
        IReadOnlyDictionary<int, ImmutableArray<SemanticExpression>> assignments)
    {
        (string Name, TypeKey? Closed)? found = null;
        var seen = new HashSet<int>();
        var pending = new Queue<int>();
        pending.Enqueue(originId);
        for (var steps = 0; steps < 24 && pending.TryDequeue(out var id); steps++)
        {
            if (!seen.Add(id) || !blocks.TryGetValue(id, out var block))
            {
                continue;
            }

            if (id == originId
                || MentionsInterfaceDispatchLayout(block, layout)
                || HasPairInterfaceCompare(block, singleAssignments, assignments))
            {
                foreach (var named in InterfacesIn(block, singleAssignments, assignments))
                {
                    if (found is { } seenName && seenName != named)
                    {
                        return null;
                    }

                    found = named;
                }
            }

            if (!predecessors.TryGetValue(id, out var preds))
            {
                continue;
            }

            foreach (var pred in preds)
            {
                pending.Enqueue(pred);
            }
        }

        return found;
    }

    private static IEnumerable<(string Name, TypeKey? Closed)> InterfacesIn(
        SemanticBlock block,
        IReadOnlyDictionary<int, SemanticExpression> singleAssignments,
        IReadOnlyDictionary<int, ImmutableArray<SemanticExpression>> assignments)
    {
        foreach (var statement in block.Statements)
        {
            var value = statement switch
            {
                SemanticStatement.Assign assign => assign.Value,
                SemanticStatement.Expression expression => expression.Value,
                SemanticStatement.ConditionalBranch branch => branch.Condition,
                _ => null
            };
            if (value is not null
                && InterfaceOf(value, singleAssignments, assignments) is { } named
                && !IsDelegateFullName(named.Name))
            {
                yield return named;
            }
        }
    }

    private static bool MentionsInterfaceDispatchLayout(
        SemanticBlock block,
        InterfaceDispatchFacts layout)
    {
        foreach (var expression in block.Statements.SelectMany(SemanticExpressionWalk.All))
        {
            if (expression is not SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.unknown",
                    Arguments.Length: >= 2
                } load
                || !SemanticConstants.TryInt64(load.Arguments[^1], out var offset))
            {
                continue;
            }

            if (offset == layout.InterfaceOffsetsCount || offset == layout.InterfaceOffsets)
            {
                return true;
            }
        }

        return false;
    }

    /// <summary>
    /// <c>pair.interfaceType</c> 比较：游标先指到 pair.offset，再 <c>ldr [p, #-8]</c>。
    /// 2020–6000 的 <c>Il2CppRuntimeInterfaceOffsetPair</c> 都是这个布局。
    /// </summary>
    private static bool HasPairInterfaceCompare(
        SemanticBlock block,
        IReadOnlyDictionary<int, SemanticExpression> singleAssignments,
        IReadOnlyDictionary<int, ImmutableArray<SemanticExpression>> assignments)
    {
        foreach (var statement in block.Statements)
        {
            if (statement is not SemanticStatement.ConditionalBranch branch
                || branch.Condition is not SemanticExpression.Binary binary)
            {
                continue;
            }

            if (IsPairInterfaceLoad(binary.Left)
                && InterfaceNameOf(binary.Right, singleAssignments, assignments) is not null)
            {
                return true;
            }

            if (IsPairInterfaceLoad(binary.Right)
                && InterfaceNameOf(binary.Left, singleAssignments, assignments) is not null)
            {
                return true;
            }
        }

        return false;
    }

    private static bool IsPairInterfaceLoad(SemanticExpression expression) =>
        expression is SemanticExpression.RuntimeIntrinsic
        {
            Name: "load.unknown",
            Arguments.Length: >= 2
        } load
        && SignedDisplacement(load.Arguments[^1]) is 0 or -8;

    /// <summary>
    /// 快路径「找到接口」块：槽在 <c>(pair.offset + slot) &lt;&lt; 4</c> 或
    /// 比例寻址 <c>arm64.add(klass, slot + pair.offset)</c> 里。vtable 基址常在
    /// 下一块才加上，所以这里不要求同一表达式里出现画像里的 vtable 位移。
    /// </summary>
    private static int? TryFoundPathSlot(
        SemanticExpression expression,
        InterfaceDispatchFacts layout,
        IReadOnlyDictionary<int, SemanticExpression> singleAssignments)
    {
        var current = expression;
        for (var depth = 0; depth < 8 && current is not null; depth++)
        {
            switch (current)
            {
                case SemanticExpression.Local local
                    when singleAssignments.TryGetValue(local.Id, out var definition):
                    current = definition;
                    continue;
                case SemanticExpression.RuntimeIntrinsic
                {
                    Name: "arm64.add" or "ptr.add",
                    Arguments.Length: 2
                } add:
                    return TrySlotFromPairIndex(add.Arguments[1], singleAssignments, 0)
                        ?? TrySlotFromShiftedPairOffset(add, layout, singleAssignments, 0);
                case SemanticExpression.Binary { Operator: "+" or "add" } binary:
                    // 代换成一整式的 vtable 地址 `312 + (klass + ((slot + pair.offset) << 4))`：按 pair 宽移位的那一侧才是
                    // `slot + pair.offset`，另一侧是 klass 读——接收者还没定型时 klass 读也是一参 load，按 pair.offset 认就成了 slot 0，
                    // 同一次派发的快慢两路槽号对不上（0 / 2），被当成两个方法的共享尾巴拆开，调用结果也跟着丢了。有移位先看移位。
                    // 没有移位的 `slot + pair.offset` 的 offset 是一参 load。先看右操作数会把它
                    // 当成 slot 0，常量槽号就丢了。整式先取加数。
                    return (ContainsPairShift(binary, layout, singleAssignments, 0)
                            ? TrySlotFromShiftedPairOffset(binary, layout, singleAssignments, 0)
                            : null)
                        ?? TrySlotFromPairIndex(binary, singleAssignments, 0)
                        ?? TrySlotFromShiftedPairOffset(binary, layout, singleAssignments, 0);
                default:
                    return TrySlotFromShiftedPairOffset(
                        current, layout, singleAssignments, 0);
            }
        }

        return null;
    }

    /// <summary>式子里（顺着单赋值局部）有没有按 interfaceOffsets pair 宽度的左移。</summary>
    private static bool ContainsPairShift(
        SemanticExpression expression,
        InterfaceDispatchFacts layout,
        IReadOnlyDictionary<int, SemanticExpression> singleAssignments,
        int depth) =>
        depth <= 12
        && expression switch
        {
            SemanticExpression.Binary { Operator: "<<" } shift =>
                SmallConstant(shift.Right) is { } bits && (1L << bits) == layout.InterfaceOffsetPairSize,
            SemanticExpression.Binary { Operator: "+" or "add" } binary =>
                ContainsPairShift(binary.Left, layout, singleAssignments, depth + 1)
                || ContainsPairShift(binary.Right, layout, singleAssignments, depth + 1),
            SemanticExpression.Local local when singleAssignments.TryGetValue(local.Id, out var definition) =>
                ContainsPairShift(definition, layout, singleAssignments, depth + 1),
            _ => false
        };

    private static (string Name, TypeKey? Closed)? InterfaceAlong(
        ImmutableArray<int> path,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, SemanticExpression> singleAssignments,
        IReadOnlyDictionary<int, ImmutableArray<SemanticExpression>> assignments)
    {
        (string Name, TypeKey? Closed)? found = null;
        foreach (var id in path)
        {
            if (!blocks.TryGetValue(id, out var block))
            {
                continue;
            }

            foreach (var statement in block.Statements)
            {
                var value = statement switch
                {
                    SemanticStatement.Assign assign => assign.Value,
                    SemanticStatement.Expression expression => expression.Value,
                    _ => null
                };
                if (value is null
                    || InterfaceOf(value, singleAssignments, assignments) is not { } named)
                {
                    continue;
                }

                if (found is { } seenName && seenName != named)
                {
                    return null;
                }

                found = named;
            }
        }

        return found;
    }

    /// <summary>
    /// 共享尾巴：只做 <c>klass + (offset&lt;&lt;4) + vtable</c>、把 pair <c>ldp</c> 出来、
    /// 或空转直落。槽不在这里决定，要继续往前驱走。
    /// </summary>
    private static bool IsInvokeAddressTail(SemanticBlock block)
    {
        foreach (var statement in block.Statements)
        {
            switch (statement)
            {
                case SemanticStatement.Branch:
                    continue;
                case SemanticStatement.Assign assign
                    when IsSlotComputationAssign(assign):
                    continue;
                default:
                    return false;
            }
        }

        return true;
    }

    private static bool IsMetadataTypeIntrinsicName(string name) =>
        name.StartsWith(MetadataTypePrefix, StringComparison.Ordinal)
        || name.StartsWith("typeof:", StringComparison.Ordinal);

    private static bool IsSlotComputationAssign(SemanticStatement.Assign assign) =>
        assign.Value switch
        {
            SemanticExpression.Constant => true,
            SemanticExpression.Local => true,
            SemanticExpression.Unary => true,
            SemanticExpression.Binary => true,
            SemanticExpression.RuntimeIntrinsic intrinsic =>
                intrinsic.Name is "load.unknown" or "load.compound" or "load.compound_part"
                    or "arm64.add" or "ptr.add" or "ptr.subtract"
                    or "Default" or "cselect" or "ssa.select"
                    or "il2cpp.virtual" or "il2cpp.interface"
                || intrinsic.Operation is RuntimeOperation.Virtual or RuntimeOperation.Interface
                || IsMetadataTypeIntrinsicName(intrinsic.Name)
                || IsInterfaceResolveCall(intrinsic),
            _ => false
        };

    /// <summary>
    /// 臂上可以穿过去继续往前驱找槽的块：只做派发簿记（<see cref="IsInvokeAddressTail"/>）、只有用户的副作用（<see cref="IsUserOnlyBlock"/>），
    /// 或两样交错——clang 常把 <c>ldp x8, x9, [x0]</c>（读 VirtualInvokeData）和往出参区写栈实参（<c>stp easingCurve, x9, [sp]</c>）排进同一块
    /// （StartAnimation 的 FontDefinition 臂：两样只认其一时这一臂整个断掉，三臂只认出同槽的两臂，共享调用拆不开）。
    /// </summary>
    private static bool IsArmBlock(SemanticBlock block) =>
        IsInvokeAddressTail(block)
        || IsUserOnlyBlock(block)
        || block.Statements.All(statement =>
            statement is SemanticStatement.Branch
            || statement is SemanticStatement.Assign assign
                && (IsSlotComputationAssign(assign)
                    || assign.Target is SemanticExpression.Local && IsPureRelayValue(assign.Value))
            || IsUserSideEffect(statement));

    private static bool IsUserOnlyBlock(SemanticBlock block)
    {
        var sawUser = false;
        foreach (var statement in block.Statements)
        {
            switch (statement)
            {
                case SemanticStatement.Branch:
                    continue;
                case { } when IsUserSideEffect(statement):
                    sawUser = true;
                    continue;
                default:
                    return false;
            }
        }

        return sawUser;
    }

    private static bool IsUserSideEffect(SemanticStatement statement) =>
        statement switch
        {
            SemanticStatement.Assign { Target: not SemanticExpression.Local } => true,
            SemanticStatement.Assign { Value: SemanticExpression.Call } => true,
            SemanticStatement.Assign { Value: SemanticExpression.Field } => true,
            SemanticStatement.Assign { Value: SemanticExpression.ArrayElement } => true,
            SemanticStatement.Assign { Value: SemanticExpression.NewObject } => true,
            SemanticStatement.Assign { Value: SemanticExpression.NewArray } => true,
            SemanticStatement.Expression { Value: SemanticExpression.Call } => true,
            SemanticStatement.StoreIntrinsic => true,
            SemanticStatement.MemoryFence => true,
            _ => false
        };

    /// <summary>
    /// 调用之后还会读到的局部：从续块往后可达的块里读到的。臂上（起点块到调用的路径）对它们的赋值
    /// ——clang 放在派发路径上的 φ 拷贝、给汇合后用的 callee-saved 寄存器赋值——与派发无关，臂改写后必须留着。
    /// </summary>
    private static HashSet<int> ReadAfterCall(TailAfterCall continuation, IReadOnlyDictionary<int, SemanticBlock> blocks)
    {
        var read = new HashSet<int>();
        if (continuation.Return is { } returned)
        {
            var outer = continuation.CallIsReturn
                ? ReplaceIndirectCall(returned, new SemanticExpression.Constant(0, new TypeConstraint.Unknown(EvidenceSet.Empty), EvidenceSet.Empty))
                : returned;
            read.UnionWith(SemanticExpressionWalk.All(outer).OfType<SemanticExpression.Local>().Select(local => local.Id));
        }

        var seen = new HashSet<int>();
        var pending = new Stack<int>();
        if (continuation.BlockId is { } start)
        {
            pending.Push(start);
        }

        while (pending.TryPop(out var id))
        {
            if (!seen.Add(id) || !blocks.TryGetValue(id, out var block))
            {
                continue;
            }

            read.UnionWith(block.Statements.SelectMany(SemanticExpressionWalk.All).OfType<SemanticExpression.Local>().Select(local => local.Id));
            foreach (var successor in SemanticReachability.StatementSuccessors(block).Concat(block.ExceptionSuccessors))
            {
                pending.Push(successor);
            }
        }

        return read;
    }

    private static int NextLocalId(SemanticMethod method) =>
        method.Blocks
            .SelectMany(block => block.Statements)
            .SelectMany(SemanticExpressionWalk.All)
            .OfType<SemanticExpression.Local>()
            .Select(local => local.Id)
            .DefaultIfEmpty(0)
            .Max() + 1;

    private static SemanticBlock? RewriteOriginWithCall(
        SlotOrigin origin,
        SemanticExpression.Call call,
        SemanticStatement callStatement,
        TailAfterCall continuation,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, SemanticBlock> already,
        IReadOnlySet<int> readAfter,
        Func<int>? fresh = null,
        ImmutableArray<SemanticStatement> callPrefix = default)
    {
        if (!blocks.TryGetValue(origin.BlockId, out var originBlock))
        {
            return null;
        }

        // 这次调用自己读的局部（臂上算好的实参，如 `x1 = 458754` 这种属性号）也得留。
        var callLocals = SemanticExpressionWalk.All(call).OfType<SemanticExpression.Local>().Select(local => local.Id).ToHashSet();

        // 臂上的语句按执行顺序：起点块，再沿路径到调用块之前。留下用户的副作用与之后还会读到的局部赋值，
        // 倒序把被留下语句读到的、同在臂上的定义也一并留下（同 RewriteSearchToBranch）。
        var arm = new List<SemanticStatement>(originBlock.Statements);
        foreach (var id in origin.PathToCall)
        {
            if (id != origin.BlockId && blocks.TryGetValue(id, out var along))
            {
                arm.AddRange(along.Statements);
            }
        }

        if (!callPrefix.IsDefaultOrEmpty)
        {
            arm.AddRange(callPrefix);
        }

        var keep = new bool[arm.Count];
        var needed = new HashSet<int>(readAfter);
        needed.UnionWith(callLocals);
        for (var index = arm.Count - 1; index >= 0; index--)
        {
            var statement = arm[index];
            keep[index] = IsUserSideEffect(statement)
                || statement is SemanticStatement.Assign { Target: SemanticExpression.Local local } && needed.Contains(local.Id);
            if (keep[index])
            {
                needed.UnionWith(SemanticExpressionWalk.All(statement).OfType<SemanticExpression.Local>().Select(local => local.Id));
            }
        }

        // 汇合前的 φ 局部当实参（`x2` 在 Length 那几臂装值、在 BackgroundSize 那臂装帧上副本的地址）：同一个局部只有一个类型，
        // 拆回各臂之后地址那臂也按别臂的值定型（StartAnimation：副本地址被当成 `val Length` 取 lane 0，帧上那一格整段认不出）。
        // 只在这一臂里赋值、调用之后没人读、赋值之前臂上没人读的实参局部，这一臂换个新号：每臂一个定义、按自己的值定型
        // （与 InterfaceSlotPhiSplitting「段里定义、只在段里读的局部各份换新号」同一条）。
        var renamed = new Dictionary<int, SemanticExpression.Local>();
        if (fresh is not null)
        {
            foreach (var id in callLocals)
            {
                if (readAfter.Contains(id))
                {
                    continue;
                }

                SemanticExpression? lastValue = null;
                var readFirst = false;
                SemanticExpression.Local? template = null;
                for (var index = 0; index < arm.Count && !readFirst; index++)
                {
                    if (!keep[index])
                    {
                        continue;
                    }

                    var target = (arm[index] as SemanticStatement.Assign)?.Target as SemanticExpression.Local;
                    var reads = SemanticExpressionWalk.All(arm[index])
                        .OfType<SemanticExpression.Local>()
                        .Any(local => local.Id == id && !ReferenceEquals(local, target));
                    if (reads && lastValue is null)
                    {
                        readFirst = true;
                        break;
                    }

                    if (target?.Id == id)
                    {
                        template = target;
                        lastValue = ((SemanticStatement.Assign)arm[index]).Value;
                    }
                }

                if (readFirst || template is null || lastValue is null)
                {
                    continue;
                }

                renamed[id] = new SemanticExpression.Local(
                    fresh(),
                    template.PreferredName,
                    lastValue.Type is TypeConstraint.Unknown ? template.Type : lastValue.Type,
                    template.Evidence);
            }
        }

        SemanticExpression Rename(SemanticExpression node) =>
            node is SemanticExpression.Local { Id: var id } && renamed.TryGetValue(id, out var replacement) ? replacement : node;

        var statements = ImmutableArray.CreateBuilder<SemanticStatement>();
        for (var index = 0; index < arm.Count; index++)
        {
            if (keep[index])
            {
                statements.Add(renamed.Count == 0 ? arm[index] : SemanticExpressionRewrite.Statement(arm[index], Rename));
            }
        }

        if (renamed.Count > 0)
        {
            call = (SemanticExpression.Call)SemanticExpressionRewrite.Expression(call, Rename);
        }

        if (continuation.CallIsReturn)
        {
            statements.Add(ReplaceIndirectCall(callStatement, call));
        }
        else if (continuation.Return is { } returned && returned.Value is not null && callStatement is not SemanticStatement.Assign)
        {
            statements.Add(returned with { Value = call });
        }
        else
        {
            // 调用结果在汇合块里还要用（`w24 = w0` 存下返回的枚举、`fcmp s0` 测返回的 float）：沿用原句的赋值目标，
            // 只写成表达式语句就把结果丢了。
            statements.Add(callStatement is SemanticStatement.Assign
                ? ReplaceIndirectCall(callStatement, call)
                : new SemanticStatement.Expression(call, call.Evidence));
            if (continuation.Return is { } tail)
            {
                statements.Add(tail);
            }
            else if (continuation.BlockId is { } target)
            {
                statements.Add(new SemanticStatement.Branch(target, call.Evidence));
            }
        }

        _ = already;
        return new SemanticBlock(origin.BlockId, statements.ToImmutable(), originBlock.ExceptionSuccessors);
    }

    private static Dictionary<int, SemanticBlock>? SkipOffsetSearches(
        IReadOnlyList<SlotOrigin> origins,
        InterfaceDispatchFacts layout,
        IReadOnlyDictionary<int, SemanticExpression> singles,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, SemanticBlock> rewritten)
    {
        var skipped = new Dictionary<int, SemanticBlock>();
        var targets = origins.ToLookup(origin => origin.BlockId);
        SemanticBlock? Effective(int id) => rewritten.GetValueOrDefault(id) ?? blocks.GetValueOrDefault(id);
        foreach (var klass in blocks.Values)
        {
            var klassId = klass.Id;
            if (rewritten.ContainsKey(klassId)
                || !LooksLikeInterfaceOffsetSearch(klass, layout)
                || !TrySearchRegion(klass, Effective, b => !targets.Contains(b.Id) && IsOffsetSearchPure(b),
                    out var target, out var skippedBlocks)
                || !targets.Contains(target)
                || !targets[target].All(origin => HasKlassLoadOf(klass, origin.Receiver, singles, assignments: null))
                || targets[target].Select(o => (o.InterfaceName, o.Slot, o.Closed)).Distinct().Count() != 1
                || !TryAgreedEscapingDefs(klassId, skippedBlocks, target, Effective, out var preservedCopies))
            {
                continue;
            }

            var targetBlock = Effective(target);
            skipped[klassId] = RewriteSearchToBranch(
                klass,
                target,
                targetBlock,
                ReadAfterSearch(klassId, target, skippedBlocks, Effective),
                preservedCopies);
        }

        return skipped.Count == 0 ? null : skipped;
    }

    /// <summary>
    /// 命名接口调用已经在之后，把还连着它们的 interfaceOffsets 搜索收掉。
    /// 只在「能到达的命名调用是同一方法、且到不了还活着的 call.indirect」时才直落，
    /// 避免把源码里先后两次接口调用收成一次。
    /// </summary>
    private static VirtualDispatchFoldingResult SkipRemainingOffsetSearches(
        SemanticMethod method,
        IVirtualDispatchResolver resolver)
    {
        if (resolver.DispatchLayout is not { } layout)
        {
            return new VirtualDispatchFoldingResult(method, 0);
        }

        // 快/慢路径汇合后接收者常是 φ。跳搜索会删掉各臂上的拷贝，
        // φ 变成 default(T)。各臂根相同就先写成字段/参数，再收搜索。
        method = CanonicalizeCallReceivers(method);

        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var singles = SingleAssignments(method);
        var assignments = AllAssignments(method);
        var rewritten = new Dictionary<int, SemanticBlock>();
        SemanticBlock? Effective(int id) => rewritten.GetValueOrDefault(id) ?? blocks.GetValueOrDefault(id);
        foreach (var block in method.Blocks)
        {
            var hoisted = HoistedCountKlassOwner(block, layout, singles);
            if (hoisted is null && !LooksLikeInterfaceOffsetSearch(block, layout))
            {
                continue;
            }

            if (!TrySearchRegion(block, Effective, IsOffsetSearchPure, out var target, out var skipped)
                || Effective(target) is not { } targetBlock
                || !targetBlock.Statements.Any(statement =>
                    NamedInterfaceCall(statement)?.Receiver is { } receiver
                    && (hoisted is not null
                        ? SameDispatchReceiver(hoisted, receiver, singles, assignments)
                        : HasKlassLoadOf(block, receiver, singles, assignments)))
                || !TryAgreedEscapingDefs(block.Id, skipped, target, Effective, out var preservedCopies))
            {
                continue;
            }

            rewritten[block.Id] = RewriteSearchToBranch(
                block, target, targetBlock, ReadAfterSearch(block.Id, target, skipped, Effective), preservedCopies);
        }

        return rewritten.Count == 0
            ? new VirtualDispatchFoldingResult(method, 0)
            : new VirtualDispatchFoldingResult(
                SemanticReachability.KeepReachable(method, rewritten),
                rewritten.Count);
    }

    /// <summary>
    /// 只改 φ 汇合出来的接收者局部（多处定义、各臂同根）：单一定义的局部本来就有定义，换成定义式只会把可能已经变了的
    /// 字段再读一遍；被 lambda 捕获的局部是变量本身，也不能换。换上去的根里引用的单赋值局部还要在调用处有值。
    /// </summary>
    private static SemanticMethod CanonicalizeCallReceivers(SemanticMethod method)
    {
        var singles = SingleAssignments(method);
        var assignments = AllAssignments(method);
        var captured = method.Blocks
            .SelectMany(block => block.Statements)
            .SelectMany(SemanticExpressionWalk.All)
            .OfType<SemanticExpression.Lambda>()
            .SelectMany(lambda => lambda.BodyStatements.SelectMany(SemanticExpressionWalk.All))
            .OfType<SemanticExpression.Local>()
            .Select(local => local.Id)
            .ToHashSet();
        var definedIn = new Dictionary<int, int>();
        foreach (var block in method.Blocks)
        {
            foreach (var statement in block.Statements)
            {
                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local local })
                {
                    definedIn[local.Id] = block.Id;
                }
            }
        }

        SemanticDominators? dominators = null;
        var rebuilt = new SemanticMethod(method.Method, method.IsStatic, method.ReturnType, method.Parameters)
        {
            EntryBlockId = method.EntryBlockId
        };
        foreach (var block in method.Blocks)
        {
            rebuilt.AddBlock(new SemanticBlock(
                block.Id,
                [.. block.Statements.Select(statement => SemanticExpressionMap.Map(statement, Canonical))],
                block.ExceptionSuccessors));

            SemanticExpression Canonical(SemanticExpression expression)
            {
                if (expression is not SemanticExpression.Call { Receiver: SemanticExpression.Local receiver } call
                    || captured.Contains(receiver.Id)
                    || !assignments.TryGetValue(receiver.Id, out var definitions)
                    || definitions.Length <= 1
                    || UniqueReceiverRoot(receiver, singles, assignments) is not { } root
                    || root is not (SemanticExpression.Field or SemanticExpression.Parameter))
                {
                    return expression;
                }

                // 根里引用的单赋值局部要在调用处有值：定义块支配调用块。
                // φ 各臂取的是各自那份（`x19#630.text_info` 只在一条臂上有定义），拿来当汇合处的接收者别的臂就没有值了。
                // 多次赋值的局部是一个变量，调用处读到的就是它当时的值，照旧。
                dominators ??= SemanticDominators.Compute(method);
                return SemanticExpressionWalk.All(root).OfType<SemanticExpression.Local>().All(local =>
                        !singles.ContainsKey(local.Id)
                        || definedIn.TryGetValue(local.Id, out var at) && dominators.Dominates(at, block.Id))
                    ? call with { Receiver = root }
                    : expression;
            }
        }

        foreach (var diagnostic in method.Diagnostics.Items)
        {
            rebuilt.Diagnostics.Add(diagnostic);
        }

        return rebuilt;
    }

    private static SemanticExpression.Call? NamedInterfaceCall(SemanticStatement statement) =>
        statement switch
        {
            SemanticStatement.Assign { Value: var value } => UnwrapInterfaceCall(value),
            SemanticStatement.Expression { Value: var value } => UnwrapInterfaceCall(value),
            SemanticStatement.Return { Value: { } value } => UnwrapInterfaceCall(value),
            SemanticStatement.ConditionalBranch { Condition: var condition } => UnwrapInterfaceCall(condition),
            _ => null
        };

    private static SemanticExpression.Call? UnwrapInterfaceCall(SemanticExpression? expression)
    {
        switch (expression)
        {
            case SemanticExpression.Call { Dispatch: CallDispatch.Interface } call:
                return call;
            case SemanticExpression.Unary unary:
                return UnwrapInterfaceCall(unary.Operand);
            case SemanticExpression.RuntimeIntrinsic { Name: "abi.return_cast" or "from_pointer" or "to_pointer", Arguments: [var inner] }:
                return UnwrapInterfaceCall(inner);
            case SemanticExpression.Binary binary:
                return UnwrapInterfaceCall(binary.Left) ?? UnwrapInterfaceCall(binary.Right);
            case SemanticExpression.Call outerCall:
                if (UnwrapInterfaceCall(outerCall.Receiver) is { } fromRecv)
                {
                    return fromRecv;
                }

                foreach (var arg in outerCall.Arguments)
                {
                    if (UnwrapInterfaceCall(arg) is { } fromArg)
                    {
                        return fromArg;
                    }
                }

                return null;
            case SemanticExpression.NewObject created:
                foreach (var arg in created.Arguments)
                {
                    if (UnwrapInterfaceCall(arg) is { } fromArg)
                    {
                        return fromArg;
                    }
                }

                return null;
            default:
                return null;
        }
    }

    // 每个中间块都必须只计算派发数据，且能沿普通边走到同一出口。
    // 逆向传播区分有出口的查表循环和另一条边上的封闭循环。
    private static bool TrySearchRegion(
        SemanticBlock head,
        Func<int, SemanticBlock?> blockAt,
        Func<SemanticBlock, bool> canSkip,
        out int exit,
        out HashSet<int> skipped)
    {
        skipped = [];
        exit = default;
        int? boundary = null;
        var reverse = new Dictionary<int, List<int>>();
        var pending = new Stack<SemanticBlock>();
        pending.Push(head);
        while (pending.TryPop(out var block))
        {
            foreach (var successor in SemanticReachability.StatementSuccessors(block))
            {
                if (successor == head.Id || blockAt(successor) is not { } next)
                {
                    return false;
                }

                if (reverse.TryGetValue(successor, out var parents))
                {
                    parents.Add(block.Id);
                    continue;
                }

                reverse.Add(successor, [block.Id]);
                if (canSkip(next))
                {
                    skipped.Add(successor);
                    pending.Push(next);
                }
                else if (boundary is null)
                {
                    boundary = successor;
                }
                else if (boundary != successor)
                {
                    return false;
                }
            }
        }

        if (boundary is not { } target)
        {
            return false;
        }

        exit = target;
        var reachesExit = new Stack<int>();
        reachesExit.Push(target);
        while (reachesExit.TryPop(out var id))
        {
            if (reverse.Remove(id, out var parents))
            {
                foreach (var parent in parents)
                {
                    reachesExit.Push(parent);
                }
            }
        }

        return reverse.Count == 0;
    }

    /// <summary>
    /// 搜索块直落到 <paramref name="target"/> 之后还会读到的局部：从目标往后可达、又不在搜索区
    /// （从 klass 块出发、到目标之前经过的那些块，直落之后都走不到了）里的块中读到的。
    /// </summary>
    private static HashSet<int> ReadAfterSearch(int klass, int target, IReadOnlySet<int> skipped, Func<int, SemanticBlock?> blockAt)
    {
        var read = new HashSet<int>();
        var seen = new HashSet<int>(skipped) { klass };
        var pending = new Stack<int>();
        pending.Push(target);
        while (pending.TryPop(out var id))
        {
            if (!seen.Add(id) || blockAt(id) is not { } block)
            {
                continue;
            }

            foreach (var local in block.Statements.SelectMany(SemanticExpressionWalk.All).OfType<SemanticExpression.Local>())
            {
                read.Add(local.Id);
            }

            foreach (var successor in SemanticReachability.StatementSuccessors(block))
            {
                pending.Push(successor);
            }
        }

        return read;
    }

    /// <summary>
    /// 搜索块直落到命名调用：留下用户的副作用，以及之后还会读到的局部赋值（实参常在搜索块里算好、放进 callee-saved 寄存器，
    /// 删了它调用就读到一个没定义的局部）。按块内倒序把被留下语句（及跳过子图内一致逃逸拷贝）读到的定义也一并留下。
    /// </summary>
    private static SemanticBlock RewriteSearchToBranch(
        SemanticBlock klass,
        int target,
        SemanticBlock? targetBlock,
        IReadOnlySet<int> readAfter,
        ImmutableArray<SemanticStatement.Assign> preservedCopies)
    {
        var keep = new bool[klass.Statements.Length];
        var needed = new HashSet<int>(readAfter);
        foreach (var copy in preservedCopies)
        {
            foreach (var local in SemanticExpressionWalk.All(copy.Value).OfType<SemanticExpression.Local>())
            {
                needed.Add(local.Id);
            }
        }

        for (var index = klass.Statements.Length - 1; index >= 0; index--)
        {
            var statement = klass.Statements[index];
            keep[index] = IsUserSideEffect(statement) && !TargetAlreadyHasCall(targetBlock, statement)
                || statement is SemanticStatement.Assign { Target: SemanticExpression.Local local } && needed.Contains(local.Id);
            if (keep[index])
            {
                needed.UnionWith(SemanticExpressionWalk.All(statement).OfType<SemanticExpression.Local>().Select(local => local.Id));
            }
        }

        var statements = ImmutableArray.CreateBuilder<SemanticStatement>();
        for (var index = 0; index < klass.Statements.Length; index++)
        {
            if (keep[index])
            {
                statements.Add(klass.Statements[index]);
            }
        }

        foreach (var copy in preservedCopies)
        {
            statements.Add(copy);
        }

        statements.Add(
            new SemanticStatement.Branch(
                target,
                FirstEvidence(klass) ?? FirstEvidence(targetBlock)));
        return new SemanticBlock(klass.Id, statements.ToImmutable(), klass.ExceptionSuccessors);
    }

    private static bool TargetAlreadyHasCall(SemanticBlock? target, SemanticStatement statement)
    {
        if (target is null
            || DisplayNameOfUserCall(statement) is not { } name)
        {
            return false;
        }

        return target.Statements.Any(item => DisplayNameOfUserCall(item) == name);
    }

    private static string? DisplayNameOfUserCall(SemanticStatement statement) =>
        statement switch
        {
            SemanticStatement.Assign { Value: var value } => UnwrapUserCallDisplayName(value),
            SemanticStatement.Expression { Value: var value } => UnwrapUserCallDisplayName(value),
            SemanticStatement.Return { Value: { } value } => UnwrapUserCallDisplayName(value),
            _ => null
        };

    private static string? UnwrapUserCallDisplayName(SemanticExpression? expression) =>
        expression switch
        {
            SemanticExpression.Call call => call.DisplayName,
            SemanticExpression.Unary unary => UnwrapUserCallDisplayName(unary.Operand),
            SemanticExpression.RuntimeIntrinsic { Name: "abi.return_cast", Arguments: [var inner] } => UnwrapUserCallDisplayName(inner),
            _ => null
        };

    private static EvidenceSet FirstEvidence(SemanticBlock? block) =>
        block is { Statements.Length: > 0 }
            ? block.Statements[0].Evidence
            : EvidenceSet.Empty;

    /// <summary>
    /// klass 块末尾是 <c>if (interface_offsets_count == 0)</c> 或类型比较时，
    /// 整段都是搜索，可以直落到已经折好的那一臂。末尾若是用户 <c>if</c>，不动。
    /// </summary>
    private static bool EndsWithOffsetSearch(SemanticBlock block)
    {
        for (var index = block.Statements.Length - 1; index >= 0; index--)
        {
            if (block.Statements[index] is not SemanticStatement.ConditionalBranch branch)
            {
                continue;
            }

            return IsOffsetSearchCondition(branch.Condition);
        }

        return false;
    }

    private static bool IsOffsetSearchCondition(SemanticExpression condition)
    {
        var current = condition;
        for (var depth = 0; depth < 6 && current is not null; depth++)
        {
            switch (current)
            {
                case SemanticExpression.Unary unary:
                    current = unary.Operand;
                    continue;
                case SemanticExpression.Binary binary:
                    return IsOffsetSearchOperand(binary.Left)
                        || IsOffsetSearchOperand(binary.Right);
                case SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.unknown",
                    Arguments.Length: >= 2
                } load
                    when SignedDisplacement(load.Arguments[^1]) is 0 or -8:
                    return true;
                default:
                    return false;
            }
        }

        return false;
    }

    private static bool IsOffsetSearchOperand(SemanticExpression expression) =>
        expression is SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown",
                Arguments.Length: >= 1
            }
        || expression is SemanticExpression.Local
        || SmallConstant(expression) is 0 or 1;

    /// <summary>
    /// 接口槽已经不参与调用：搜索循环的两条边穿过只做 klass / interfaceOffsets
    /// 算术的块之后落到同一块，而且这些块写出来的局部在汇合点之后没人读。
    /// 2020–6000 的 <c>Il2CppRuntimeInterfaceOffsetPair</c> 都是 16 字节，count 与
    /// 表指针的位移只从画像读。直接 <c>bl</c> 到方法时，这段搜索是编译器留下的死代码。
    /// </summary>
    private static VirtualDispatchFoldingResult CollapseReconvergedInterfaceSearches(
        SemanticMethod method,
        IVirtualDispatchResolver resolver)
    {
        if (resolver.DispatchLayout is not { InterfaceOffsetsCount: > 0, InterfaceOffsets: > 0 } layout)
        {
            return new VirtualDispatchFoldingResult(method, 0);
        }

        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var pure = new HashSet<int>();
        foreach (var block in method.Blocks)
        {
            if (IsOffsetSearchPure(block))
            {
                pure.Add(block.Id);
            }
        }

        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            if (rewritten.ContainsKey(block.Id)
                || block.Statements.Length == 0
                || block.Statements[^1] is not SemanticStatement.ConditionalBranch branch
                || HasNonTrailingTerminator(block.Statements)
                || !IsSearchComputation(branch.Condition))
            {
                continue;
            }

            if (!TrySearchRegion(block, blocks.GetValueOrDefault, b => pure.Contains(b.Id), out var trueExit, out var skipped))
            {
                continue;
            }

            if (!MentionsInterfaceLayout(block, layout)
                && !skipped.Any(id => blocks.TryGetValue(id, out var skippedBlock)
                    && MentionsInterfaceLayout(skippedBlock, layout)))
            {
                continue;
            }

            if (!TryAgreedEscapingDefs(block.Id, skipped, trueExit, blocks, out var preservedCopies))
            {
                continue;
            }

            rewritten[block.Id] = RewriteSearchJoin(block, trueExit, blocks, skipped, preservedCopies);
        }

        return rewritten.Count == 0
            ? new VirtualDispatchFoldingResult(method, 0)
            : new VirtualDispatchFoldingResult(
                SemanticReachability.KeepReachable(method, rewritten),
                rewritten.Count);
    }

    private static bool IsOffsetSearchPure(SemanticBlock block)
    {
        foreach (var statement in block.Statements)
        {
            switch (statement)
            {
                case SemanticStatement.Branch:
                case SemanticStatement.ConditionalBranch branch when IsSearchComputation(branch.Condition):
                case SemanticStatement.Expression { Value: var lookup } when IsSlotLookupCall(lookup) && IsSearchComputation(lookup):
                case SemanticStatement.Assign { Target: SemanticExpression.Local, Value: var value }
                    when IsSearchComputation(value):
                    continue;
                default:
                    return false;
            }
        }

        return block.Statements.Length > 0;
    }

    private static bool IsSearchComputation(SemanticExpression expression)
    {
        foreach (var node in SemanticExpressionWalk.All(expression))
        {
            if (node is SemanticExpression.RuntimeIntrinsic intrinsic)
            {
                if (!IsSearchIntrinsic(intrinsic) && !IsSlotLookupCall(intrinsic))
                {
                    return false;
                }
            }
            else if (node is SemanticExpression.Call or SemanticExpression.ArrayElement
                || EvaluationEffects.IsObservable(node))
            {
                return false;
            }
        }

        return true;
    }

    private static bool HasNonTrailingTerminator(ImmutableArray<SemanticStatement> statements)
    {
        for (var i = 0; i < statements.Length - 1; i++)
        {
            if (statements[i] is SemanticStatement.Return
                or SemanticStatement.Throw
                or SemanticStatement.Branch
                or SemanticStatement.ConditionalBranch
                or SemanticStatement.IndirectBranch)
            {
                return true;
            }
        }

        return false;
    }

    private static bool IsSearchIntrinsic(SemanticExpression.RuntimeIntrinsic intrinsic) =>
        intrinsic.Name is "load.unknown" or "load.compound" or "load.compound_part"
            or "arm64.add" or "arm64.sub" or "ptr.add" or "ptr.subtract"
            or "arm64.nzcv.subtract" or "arm64.nzcv.add" or "arm64.nzcv.and"
        || intrinsic.Name.StartsWith("arm64.condition.", StringComparison.Ordinal)
        || IsMetadataTypeIntrinsicName(intrinsic.Name);

    private static bool MentionsInterfaceLayout(SemanticBlock block, InterfaceDispatchFacts layout)
    {
        foreach (var expression in block.Statements.SelectMany(SemanticExpressionWalk.All))
        {
            if (expression is not SemanticExpression.RuntimeIntrinsic
                {
                    Arguments.Length: >= 2
                } load)
            {
                continue;
            }

            var layoutLoad = load.Name is "load.unknown" or "load.compound" or "load.compound_part";
            if (layoutLoad
                && SemanticConstants.TryInt64(load.Arguments[^1], out var offset)
                && (offset == layout.InterfaceOffsetsCount || offset == layout.InterfaceOffsets))
            {
                return true;
            }
        }

        return false;
    }

    /// <summary>
    /// 检查被跳过的搜索子图内定义的局部在汇合点 <paramref name="exit"/> 之后是否逃逸：
    /// 若没有局部逃逸返回 true 且 <paramref name="preservedCopies"/> 为空；
    /// 若有逃逸局部（例如多路搜索汇合到共享接口调用前，在每条出边上各自将同一外部局部拷入 φ 局部
    /// <c>x20#phi = x20#dict</c>），只要进入 <paramref name="exit"/> 的每条路径都把每个逃逸局部赋为
    /// 同一个不依赖子图内部局部的纯表达式，就在跳过搜索时把这些一致赋值保留到跳转之前，仍安全收合。
    /// </summary>
    private static bool TryAgreedEscapingDefs(
        int entryId,
        IReadOnlySet<int> skipped,
        int exit,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        out ImmutableArray<SemanticStatement.Assign> preservedCopies) =>
        TryAgreedEscapingDefs(entryId, skipped, exit, blocks.GetValueOrDefault, out preservedCopies);

    private static bool TryAgreedEscapingDefs(
        int entryId,
        IReadOnlySet<int> skipped,
        int exit,
        Func<int, SemanticBlock?> blockAt,
        out ImmutableArray<SemanticStatement.Assign> preservedCopies)
    {
        preservedCopies = ImmutableArray<SemanticStatement.Assign>.Empty;
        var defined = new HashSet<int>();
        var targetLocals = new Dictionary<int, SemanticExpression.Local>();
        foreach (var id in skipped)
        {
            if (blockAt(id) is not { } skippedBlock)
            {
                continue;
            }

            foreach (var statement in skippedBlock.Statements)
            {
                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local local })
                {
                    defined.Add(local.Id);
                    targetLocals.TryAdd(local.Id, local);
                }
            }
        }

        if (defined.Count == 0)
        {
            return true;
        }

        var escaping = new HashSet<int>();
        var seen = new HashSet<int>(skipped);
        var pending = new Stack<int>();
        pending.Push(exit);
        while (pending.TryPop(out var id))
        {
            if (!seen.Add(id) || blockAt(id) is not { } reached)
            {
                continue;
            }

            foreach (var statement in reached.Statements)
            {
                foreach (var root in SemanticExpressionWalk.Roots(statement))
                {
                    if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local assignTarget }
                        && ReferenceEquals(root, assignTarget))
                    {
                        continue;
                    }

                    foreach (var local in SemanticExpressionWalk.All(root).OfType<SemanticExpression.Local>())
                    {
                        if (defined.Contains(local.Id))
                        {
                            escaping.Add(local.Id);
                        }
                    }
                }
            }

            foreach (var successor in SemanticReachability.StatementSuccessors(reached))
            {
                pending.Push(successor);
            }
        }

        if (escaping.Count == 0)
        {
            return true;
        }

        // 在 {entryId} ∪ skipped 上跑前向到达值分析，仅保留不依赖 skipped 内部局部的纯赋值，检验到达 exit 的所有路径是否一致。
        var states = new Dictionary<int, Dictionary<int, SemanticExpression?>>();
        var work = new Queue<int>();
        if (blockAt(entryId) is not { } entryBlock)
        {
            return false;
        }

        // 入口块中对常量 / SSA live-in 占位（如 HFA 次通道 v1/v2）的零开销赋值，用于对齐快/慢路径上
        // 一侧直接引用 live-in、另一侧拷贝入口块局部的情形（如 Buoyancy.WeldPoints / Piranha.EatTarget）。
        var entryAliases = new Dictionary<int, SemanticExpression>();
        foreach (var stmt in entryBlock.Statements)
        {
            if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local entryTarget, Value: var entryRaw })
            {
                var entryResolved = entryRaw is SemanticExpression.Local entrySrc && entryAliases.TryGetValue(entrySrc.Id, out var prevAlias)
                    ? prevAlias
                    : entryRaw;
                var isCheapAlias = entryResolved is SemanticExpression.Constant
                    or SemanticExpression.Local
                    || entryResolved is SemanticExpression.Unknown { Reason: var reason }
                        && reason.StartsWith("未绑定的 SSA live-in ", StringComparison.Ordinal);
                if (isCheapAlias
                    && !SemanticExpressionWalk.All(entryResolved).OfType<SemanticExpression.Local>().Any(l => defined.Contains(l.Id)))
                {
                    entryAliases[entryTarget.Id] = entryResolved;
                }
                else
                {
                    entryAliases.Remove(entryTarget.Id);
                }
            }
        }

        Dictionary<int, SemanticExpression?>? exitState = null;
        var edgeToExit = 0;

        static bool SameValue(SemanticExpression? a, SemanticExpression? b) =>
            a is not null && b is not null
            && (SemanticDefinitions.StructurallyEqual(a, b)
                || a is SemanticExpression.Unknown ua
                    && b is SemanticExpression.Unknown ub
                    && ua.Reason == ub.Reason
                    && ua.Reason.StartsWith("未绑定的 SSA live-in ", StringComparison.Ordinal));

        static bool MergeInto(Dictionary<int, SemanticExpression?> target, Dictionary<int, SemanticExpression?> incoming)
        {
            var changed = false;
            foreach (var key in target.Keys.Union(incoming.Keys).ToArray())
            {
                var hasT = target.TryGetValue(key, out var tv);
                var hasI = incoming.TryGetValue(key, out var iv);
                SemanticExpression? merged = hasT && hasI && SameValue(tv, iv) ? tv : null;
                if (!hasT || (tv is not null) != (merged is not null) || (tv is not null && !SameValue(tv, merged)))
                {
                    target[key] = merged;
                    changed = true;
                }
            }

            return changed;
        }

        foreach (var succ in SemanticReachability.StatementSuccessors(entryBlock).Distinct())
        {
            if (succ == exit)
            {
                edgeToExit++;
                var empty = new Dictionary<int, SemanticExpression?>();
                if (exitState is null)
                {
                    exitState = empty;
                }
                else
                {
                    MergeInto(exitState, empty);
                }

                continue;
            }

            if (skipped.Contains(succ))
            {
                states[succ] = [];
                work.Enqueue(succ);
            }
        }

        var iterations = 0;
        var maxIterations = Math.Max(64, skipped.Count * 16);
        while (work.Count > 0 && ++iterations <= maxIterations)
        {
            var id = work.Dequeue();
            if (blockAt(id) is not { } cur || !states.TryGetValue(id, out var inState))
            {
                continue;
            }

            var outState = new Dictionary<int, SemanticExpression?>(inState);
            foreach (var stmt in cur.Statements)
            {
                if (stmt is not SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var raw })
                {
                    continue;
                }

                var resolved = raw is SemanticExpression.Local src
                    ? (outState.TryGetValue(src.Id, out var known)
                        ? known
                        : entryAliases.TryGetValue(src.Id, out var aliased) ? aliased : raw)
                    : raw;
                if (resolved is not null
                    && !SemanticExpressionWalk.All(resolved).OfType<SemanticExpression.Local>().Any(l => defined.Contains(l.Id))
                    && AsyncStateMachineGraph.IsSideEffectFree(resolved))
                {
                    outState[target.Id] = resolved;
                }
                else
                {
                    outState[target.Id] = null;
                }
            }

            foreach (var succ in SemanticReachability.StatementSuccessors(cur).Distinct())
            {
                if (succ == exit)
                {
                    edgeToExit++;
                    if (exitState is null)
                    {
                        exitState = new Dictionary<int, SemanticExpression?>(outState);
                    }
                    else
                    {
                        MergeInto(exitState, outState);
                    }

                    continue;
                }

                if (!skipped.Contains(succ))
                {
                    continue;
                }

                if (!states.TryGetValue(succ, out var existing))
                {
                    states[succ] = new Dictionary<int, SemanticExpression?>(outState);
                    work.Enqueue(succ);
                }
                else if (MergeInto(existing, outState))
                {
                    work.Enqueue(succ);
                }
            }
        }

        if (iterations > maxIterations || edgeToExit == 0 || exitState is null)
        {
            return false;
        }

        var builder = ImmutableArray.CreateBuilder<SemanticStatement.Assign>(escaping.Count);
        foreach (var id in escaping.OrderBy(item => item))
        {
            if (!exitState.TryGetValue(id, out var agreed)
                || agreed is null
                || !targetLocals.TryGetValue(id, out var targetLocal))
            {
                return false;
            }

            builder.Add(new SemanticStatement.Assign(targetLocal, agreed, targetLocal.Evidence));
        }

        preservedCopies = builder.ToImmutable();
        return true;
    }

    /// <summary>
    /// 接口 / 虚方法槽查询的 helper 调用（不问是哪个接收者的）：全程序 helper 识别绑成 Interface / Virtual 的；没绑的看实参里有没有接口 klass 的
    /// metadata 和一个槽号常量（(对象, 接口, 槽) 或 (槽, 对象, 接口)）。
    /// </summary>
    private static bool IsSlotLookupCall(SemanticExpression value)
    {
        if (value is SemanticExpression.RuntimeIntrinsic { Operation: RuntimeOperation.GenericVirtualMethodLookup })
        {
            return true;
        }

        if (value is not SemanticExpression.RuntimeIntrinsic { Name: "call.unknown", Arguments.Length: >= 3 } call)
        {
            return false;
        }

        if (call.Operation is { } bound)
        {
            return bound is RuntimeOperation.Interface or RuntimeOperation.Virtual;
        }

        return IsMetadataType(call.Arguments[1]) && SmallConstant(call.Arguments[2]) is not null
            || SmallConstant(call.Arguments[0]) is not null && IsMetadataType(call.Arguments[2]);

        static bool IsMetadataType(SemanticExpression argument) =>
            argument is SemanticExpression.RuntimeIntrinsic { Name: var name } && IsMetadataTypeIntrinsicName(name);
    }

    private static SemanticBlock RewriteSearchJoin(
        SemanticBlock block,
        int exit,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlySet<int> skipped,
        ImmutableArray<SemanticStatement.Assign> preservedCopies)
    {
        var usedAfter = new HashSet<int>();
        foreach (var copy in preservedCopies)
        {
            foreach (var local in SemanticExpressionWalk.All(copy.Value).OfType<SemanticExpression.Local>())
            {
                usedAfter.Add(local.Id);
            }
        }

        var seen = new HashSet<int>(skipped) { block.Id };
        var pending = new Stack<int>();
        pending.Push(exit);
        while (pending.TryPop(out var id))
        {
            if (!seen.Add(id) || !blocks.TryGetValue(id, out var next))
            {
                continue;
            }

            foreach (var local in next.Statements.SelectMany(SemanticExpressionWalk.All).OfType<SemanticExpression.Local>())
            {
                usedAfter.Add(local.Id);
            }

            foreach (var successor in SemanticReachability.StatementSuccessors(next))
            {
                pending.Push(successor);
            }
        }

        var body = block.Statements
            .Where(statement => statement is not SemanticStatement.ConditionalBranch)
            .ToArray();
        // 结果没人读的赋值随搜索一起丢，前提是那次求值本身没有副作用（klass、interfaceOffsets 的读与算术），或者就是协议自己的槽查询。
        // 以前只看目标局部有没有人读：编译器排进这一块的用户调用（`x = Prepare()`，结果不用）连同搜索一起没了。
        var keep = new bool[body.Length];
        for (var index = 0; index < body.Length; index++)
        {
            if (body[index] is not SemanticStatement.Assign { Target: SemanticExpression.Local local, Value: var value }
                || usedAfter.Contains(local.Id)
                || !(AsyncStateMachineGraph.IsSideEffectFree(value) || IsSlotLookupCall(value)))
            {
                keep[index] = true;
            }
        }

        var changed = true;
        while (changed)
        {
            changed = false;
            var usedHere = new HashSet<int>();
            for (var index = 0; index < body.Length; index++)
            {
                if (!keep[index])
                {
                    continue;
                }

                foreach (var local in SemanticExpressionWalk.All(body[index]).OfType<SemanticExpression.Local>())
                {
                    usedHere.Add(local.Id);
                }
            }

            for (var index = 0; index < body.Length; index++)
            {
                if (keep[index]
                    || body[index] is not SemanticStatement.Assign { Target: SemanticExpression.Local local }
                    || !usedHere.Contains(local.Id))
                {
                    continue;
                }

                keep[index] = true;
                changed = true;
            }
        }

        var statements = ImmutableArray.CreateBuilder<SemanticStatement>();
        for (var index = 0; index < body.Length; index++)
        {
            if (keep[index])
            {
                statements.Add(body[index]);
            }
        }

        foreach (var copy in preservedCopies)
        {
            statements.Add(copy);
        }

        statements.Add(new SemanticStatement.Branch(
            exit,
            block.Statements[^1].Evidence));
        return new SemanticBlock(block.Id, statements.ToImmutable(), block.ExceptionSuccessors);
    }

    /// <summary>块尾是 <c>if (count == 0)</c>，count 是别处读好的 <c>obj-&gt;klass-&gt;interface_offsets_count</c>：给出 obj。</summary>
    private static SemanticExpression? HoistedCountKlassOwner(
        SemanticBlock block,
        InterfaceDispatchFacts layout,
        IReadOnlyDictionary<int, SemanticExpression> singles)
    {
        if (!EndsWithOffsetSearch(block)
            || block.Statements[^1] is not SemanticStatement.ConditionalBranch { Condition: SemanticExpression.Binary { Operator: "==" or "!=", Left: SemanticExpression.Local count } }
            || !singles.TryGetValue(count.Id, out var read)
            || read is not SemanticExpression.RuntimeIntrinsic { Arguments: [SemanticExpression.Local klass, var offset] } countRead
            || !IsMemoryLoad(countRead.Name)
            || !SemanticConstants.TryInt64(offset, out var at)
            || at != layout.InterfaceOffsetsCount
            || !singles.TryGetValue(klass.Id, out var klassRead)
            || klassRead is not SemanticExpression.RuntimeIntrinsic { Arguments: { Length: > 0 } arguments } load
            || !IsMemoryLoad(load.Name)
            || !(arguments.Length == 1 || SmallConstant(arguments[^1]) is 0))
        {
            return null;
        }

        return arguments[0];
    }

    /// <summary>
    /// klass 块要同时有 <c>obj-&gt;klass</c> 和画像里的 interfaceOffsets 痕迹
    /// （count / 表指针 / metadata.type）。只靠 <c>if (x == 0)</c> 会误收用户判断。
    /// </summary>
    private static bool LooksLikeInterfaceOffsetSearch(
        SemanticBlock block,
        InterfaceDispatchFacts layout)
    {
        if (!EndsWithOffsetSearch(block))
        {
            return false;
        }

        var sawKlass = false;
        var sawLayout = false;
        foreach (var statement in block.Statements)
        {
            var value = statement switch
            {
                SemanticStatement.Assign assign => assign.Value,
                SemanticStatement.Expression expression => expression.Value,
                _ => null
            };
            if (value is not SemanticExpression.RuntimeIntrinsic intrinsic
                || !IsMemoryLoad(intrinsic.Name)
                || intrinsic.Arguments.Length == 0)
            {
                continue;
            }

            if (intrinsic.Arguments.Length == 1 || SmallConstant(intrinsic.Arguments[^1]) is 0)
            {
                sawKlass = true;
            }

            // klass->interfaceOffsetsCount / interfaceOffsets 的位移来自画像。
            // 基址若被误标成实例类型，同一位移会先收成 load.field_candidate，
            // 搜索形状不变，2020–6000 都是这套 Il2CppClass 布局。
            if (intrinsic.Arguments.Length >= 2
                && SemanticConstants.TryInt64(intrinsic.Arguments[^1], out var offset)
                && (offset == layout.InterfaceOffsetsCount || offset == layout.InterfaceOffsets))
            {
                sawLayout = true;
            }
        }

        return sawKlass && sawLayout;
    }

    private static bool HasKlassLoadOf(
        SemanticBlock block,
        SemanticExpression receiver,
        IReadOnlyDictionary<int, SemanticExpression> singles,
        IReadOnlyDictionary<int, ImmutableArray<SemanticExpression>>? assignments)
    {
        foreach (var statement in block.Statements)
        {
            if (statement is not SemanticStatement.Assign
                {
                    Value: SemanticExpression.RuntimeIntrinsic
                    {
                        Name: "load.unknown",
                        Arguments: { Length: > 0 } arguments
                    }
                }
                || !SameDispatchReceiver(arguments[0], receiver, singles, assignments))
            {
                continue;
            }

            if (arguments.Length == 1 || SmallConstant(arguments[^1]) is 0)
            {
                return true;
            }
        }

        return false;
    }

    /// <summary>
    /// 同一接收者在 IR 里常是「字段」和「拷贝它的局部」两副面孔。
    /// clang 把 <c>obj-&gt;klass</c> 写成 <c>load.unknown(this.field)</c>，
    /// <c>blr</c> 却用先前拷进寄存器的那份局部——2020–6000 都这样，不是某个游戏的形状。
    /// </summary>
    private static bool SameDispatchReceiver(
        SemanticExpression left,
        SemanticExpression right,
        IReadOnlyDictionary<int, SemanticExpression> singles,
        IReadOnlyDictionary<int, ImmutableArray<SemanticExpression>>? assignments = null)
    {
        if (ReceiverKey(left) is { } leftKey
            && ReceiverKey(right) is { } rightKey
            && leftKey == rightKey)
        {
            return true;
        }

        var peeledLeft = PeelReceiver(left, singles);
        var peeledRight = PeelReceiver(right, singles);
        if (ReceiverKey(peeledLeft) is { } peeledLeftKey
            && ReceiverKey(peeledRight) is { } peeledRightKey
            && peeledLeftKey == peeledRightKey)
        {
            return true;
        }

        if (peeledLeft is SemanticExpression.Field leftField
            && peeledRight is SemanticExpression.Field rightField
            && FieldKey.TokenCompatibleEquals(leftField.Key, rightField.Key)
            && leftField.IsStatic == rightField.IsStatic
            && (leftField.IsStatic
                || leftField.Receiver is { } leftReceiver
                    && rightField.Receiver is { } rightReceiver
                    && SameDispatchReceiver(leftReceiver, rightReceiver, singles)
                || leftField.Receiver is null && rightField.Receiver is null))
        {
            return true;
        }

        // 快/慢路径汇合后接收者常是 φ：各臂都是同一字段的拷贝。
        // 单赋值 Peel 停在 φ 上，klass load 却直接读字段——仍是同一次派发。
        if (assignments is not null
            && UniqueReceiverRoot(peeledLeft, singles, assignments) is { } leftRoot
            && UniqueReceiverRoot(peeledRight, singles, assignments) is { } rightRoot)
        {
            return SameDispatchReceiver(leftRoot, rightRoot, singles);
        }

        return false;
    }

    private static SemanticExpression? UniqueReceiverRoot(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> singles,
        IReadOnlyDictionary<int, ImmutableArray<SemanticExpression>> assignments,
        HashSet<int>? visiting = null)
    {
        var peeled = PeelReceiver(expression, singles);
        if (peeled is SemanticExpression.Field or SemanticExpression.Parameter)
        {
            return peeled;
        }

        if (peeled is not SemanticExpression.Local local
            || !assignments.TryGetValue(local.Id, out var values)
            || values.Length == 0)
        {
            return null;
        }

        visiting ??= [];
        if (!visiting.Add(local.Id))
        {
            return null;
        }

        SemanticExpression? root = null;
        foreach (var value in values)
        {
            var inner = UniqueReceiverRoot(value, singles, assignments, visiting);
            if (inner is null)
            {
                return null;
            }

            if (root is null)
            {
                root = inner;
                continue;
            }

            if (!SameDispatchReceiver(root, inner, singles))
            {
                return null;
            }
        }

        return root;
    }

    private static SemanticExpression PeelReceiver(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> singles)
    {
        var current = expression;
        var seen = new HashSet<int>();
        for (var depth = 0; depth < 32; depth++)
        {
            if (current is SemanticExpression.Unary { Operator: "as" or "cast", Operand: var castOperand })
            {
                current = castOperand;
                continue;
            }

            if (current is not SemanticExpression.Local local
                || !seen.Add(local.Id)
                || !singles.TryGetValue(local.Id, out var definition))
            {
                return current;
            }

            if (definition is SemanticExpression.Unary { Operator: "as" or "cast", Operand: var defOperand })
            {
                definition = defOperand;
            }

            if (definition is not (
                SemanticExpression.Local
                or SemanticExpression.Field
                or SemanticExpression.Parameter))
            {
                return current;
            }

            current = definition;
        }

        return current;
    }

    private static SemanticExpression? InferStructureReturn(
        SemanticBlock? continuation,
        DispatchMethodInfo info,
        IReadOnlyDictionary<int, SemanticExpression> singleAssignments)
    {
        if (continuation is null
            || info.ReturnsVoid
            || info.ReturnType is not TypeConstraint.ManagedValue)
        {
            return null;
        }

        SemanticExpression? root = null;
        long? minOffset = null;
        EvidenceSet? evidence = null;
        foreach (var statement in continuation.Statements)
        {
            if (statement is not SemanticStatement.Assign
                {
                    Value: SemanticExpression.RuntimeIntrinsic
                    {
                        Name: "load.unknown" or "load.compound",
                        Arguments.Length: >= 1
                    } load
                })
            {
                continue;
            }

            if (!FrameAddresses.TryFlatten(
                    load.Arguments[0],
                    singleAssignments,
                    null,
                    chaseLoads: false,
                    out var candidate,
                    out var offset)
                || !IsFrameRoot(candidate, singleAssignments))
            {
                continue;
            }

            if (load.Arguments.Length >= 2
                && SemanticConstants.TryInt64(load.Arguments[1], out var displacement))
            {
                offset += displacement;
            }

            if (root is null)
            {
                root = candidate;
                minOffset = offset;
                evidence = load.Evidence;
            }
            else if (!FrameAddresses.SameRoot(root, candidate))
            {
                return null;
            }
            else if (offset < minOffset)
            {
                minOffset = offset;
            }
        }

        return root is { } frame && minOffset is { } start
            ? ReconstructFrameAddress(frame, start, evidence ?? frame.Evidence)
            : null;
    }

    private static SemanticExpression ReconstructFrameAddress(
        SemanticExpression root,
        long offset,
        EvidenceSet evidence)
    {
        if (offset == 0)
        {
            return root;
        }

        return new SemanticExpression.Binary(
            "+",
            root,
            new SemanticExpression.Constant(
                offset,
                new TypeConstraint.Integer(64, Signedness.Signed, evidence),
                evidence),
            root.Type,
            evidence);
    }

    private static bool IsFrameRoot(
        SemanticExpression root,
        IReadOnlyDictionary<int, SemanticExpression> singleAssignments) =>
        FramePointerAddressFolding.IsFrameAddress(root)
        || root is SemanticExpression.Local local
            && singleAssignments.TryGetValue(local.Id, out var definition)
            && (FramePointerAddressFolding.IsLostStackAllocation(definition)
                || FramePointerAddressFolding.IsFrameAddress(definition));
}
