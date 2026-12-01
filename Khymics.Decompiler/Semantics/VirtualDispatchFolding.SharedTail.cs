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
        if (resolver.DispatchLayout is not { } layout)
        {
            return new VirtualDispatchFoldingResult(method, 0);
        }

        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var predecessors = BuildPredecessors(method);
        var singleAssignments = SingleAssignments(method);
        var assignments = AllAssignments(method);
        var rewritten = new Dictionary<int, SemanticBlock>();
        var folded = 0;
        var nextLocal = NextLocalId(method);
        int Fresh() => nextLocal++;

        foreach (var callBlock in method.Blocks)
        {
            if (rewritten.ContainsKey(callBlock.Id)
                || FindIndirectCall(callBlock) is not { } indirect
                || ReceiverKey(indirect.Call.Arguments[0]) is not { } receiverKey
                || CallContinuation(callBlock, indirect.Index) is not { } continuation
                || CollectSlotOrigins(
                    callBlock.Id,
                    receiverKey,
                    indirect.Call.Arguments[0],
                    blocks,
                    predecessors,
                    layout,
                    singleAssignments,
                    assignments) is not { Count: >= 2 } origins)
            {
                continue;
            }

            var distinct = origins
                .Select(origin => (origin.InterfaceName, origin.Slot))
                .Distinct()
                .ToArray();
            if (s_traceSharedTail)
            {
                Console.Error.WriteLine(
                    $"[sharedtail] B{callBlock.Id} origins="
                    + string.Join(",", origins.Select(origin => $"B{origin.BlockId}:{origin.InterfaceName}#{origin.Slot}")));
            }

            if (distinct.Length < 2
                || distinct.Select(item => item.InterfaceName).Distinct().Count() != 1)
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
                if (resolver.ResolveInterfaceMethod(
                        origin.InterfaceName,
                        origin.Slot,
                        method.Method.DeclaringType) is not { } resolved
                    || Inflate(resolved, origin.Closed) is not { } info
                    || TryExtractUserArguments(
                        indirect.Call, info, singleAssignments, abi, extras) is not { } userArguments)
                {
                    if (s_traceSharedTail)
                    {
                        Console.Error.WriteLine($"[sharedtail] B{callBlock.Id} 臂 B{origin.BlockId} 槽 {origin.Slot}：定名 / 取实参失败");
                    }

                    ok = false;
                    break;
                }

                var call = new SemanticExpression.Call(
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
                        singleAssignments));
                // 臂上只留副作用和之后要读的局部（这次调用自己读的、臂上算好的实参在 RewriteOriginWithCall 里一并留下并按臂换号）。
                if (RewriteOriginWithCall(
                        origin,
                        call,
                        callBlock.Statements[indirect.Index],
                        continuation,
                        blocks,
                        specialized,
                        readAfter,
                        Fresh) is not { } next)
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

            if (SkipOffsetSearches(
                    origins,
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
        if (resolver.DispatchLayout is not { } layout)
        {
            return new VirtualDispatchFoldingResult(method, 0);
        }

        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var predecessors = BuildPredecessors(method);
        var singleAssignments = SingleAssignments(method);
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
                if (RewriteOriginWithCall(origin, call, callBlock.Statements[indirect.Index], continuation, blocks, specialized, readAfter, Fresh) is not { } next)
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

        static bool IsPureRelayValue(SemanticExpression value) => value switch
        {
            SemanticExpression.Local
                or SemanticExpression.Parameter
                or SemanticExpression.Constant
                or SemanticExpression.Unknown => true,
            SemanticExpression.Unary { Operator: "cast" or "zero_extend" or "sign_extend" or "truncate" or "as", Operand: var inner } =>
                IsPureRelayValue(inner),
            _ => false
        };
    }

    private sealed record SlotOrigin(
        int BlockId,
        string InterfaceName,
        int Slot,
        ImmutableArray<int> PathToCall,
        SemanticExpression Receiver,
        TypeKey? Closed = null);

    /// <summary>
    /// <c>blr</c> 后面是跳到汇合块，或者方法就在这里 <c>ret</c>。
    /// void 接口调用经常是 <c>blr; ret</c>，没有单独的续块。
    /// </summary>
    private readonly record struct TailAfterCall(int? BlockId, SemanticStatement.Return? Return);

    private static TailAfterCall? CallContinuation(SemanticBlock callBlock, int callIndex)
    {
        if (callBlock.Statements[callIndex] is SemanticStatement.Return returned
            && FindNestedIndirectCall(returned) is not null)
        {
            return new TailAfterCall(null, returned);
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

    private static List<SlotOrigin>? CollectSlotOrigins(
        int callBlockId,
        int receiverKey,
        SemanticExpression callReceiver,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, IReadOnlyList<int>> predecessors,
        InterfaceDispatchFacts layout,
        IReadOnlyDictionary<int, SemanticExpression> singleAssignments,
        IReadOnlyDictionary<int, ImmutableArray<SemanticExpression>> assignments)
    {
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
        int receiverKey,
        SemanticExpression callReceiver,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, IReadOnlyList<int>> predecessors,
        InterfaceDispatchFacts layout,
        IReadOnlyDictionary<int, SemanticExpression> singleAssignments,
        IReadOnlyDictionary<int, ImmutableArray<SemanticExpression>> assignments)
    {
        var along = InterfaceAlong(path, blocks, singleAssignments, assignments);
        var interfaceName = along?.Name;
        var closed = along?.Closed;
        int? slot = null;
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
                    Name: "call.unknown",
                    Arguments.Length: >= 3
                } resolve
                && MatchInterfaceResolve(resolve, receiverKey, singleAssignments, assignments)
                    is { } matched)
            {
                if (interfaceName is null)
                {
                    interfaceName = matched.Name;
                    closed = matched.Closed;
                }

                slot = matched.Slot;
            }

            if (statement is SemanticStatement.Assign
                {
                    Value: SemanticExpression.Constant
                } constant
                && SmallConstant(constant.Value) is { } assigned
                && interfaceName is not null)
            {
                slot ??= assigned;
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
            && (InterfaceReaching(block.Id, layout, blocks, predecessors, singleAssignments, assignments)
                ?? FindFastPathInterface(blocks.Values, singleAssignments, assignments)) is { } reached)
        {
            interfaceName = reached.Name;
            closed = reached.Closed;
        }

        return interfaceName is { } name && slot is { } s
            ? new SlotOrigin(
                block.Id,
                name,
                s,
                path,
                ReceiverAlong(block.Id, path, callReceiver, blocks),
                closed)
            : null;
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
                    if (found is { } seenName && seenName.Name != named.Name)
                    {
                        return null;
                    }

                    found = found is { } agreed && agreed.Closed != named.Closed ? (named.Name, null) : named;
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

                if (found is { } seenName && seenName.Name != named.Name)
                {
                    return null;
                }

                found = found is { } agreed && agreed.Closed != named.Closed ? (named.Name, null) : named;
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

    private static bool IsSlotComputationAssign(SemanticStatement.Assign assign) =>
        assign.Value switch
        {
            SemanticExpression.Constant => true,
            SemanticExpression.Local => true,
            SemanticExpression.Binary => true,
            SemanticExpression.RuntimeIntrinsic intrinsic =>
                intrinsic.Name is "load.unknown" or "load.compound" or "load.compound_part"
                    or "arm64.add" or "ptr.add" or "ptr.subtract"
                || intrinsic.Name.StartsWith(MetadataTypePrefix, StringComparison.Ordinal)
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
            || statement is SemanticStatement.Assign assign && IsSlotComputationAssign(assign)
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
            SemanticStatement.Assign { Target: SemanticExpression.Field } => true,
            SemanticStatement.Assign { Value: SemanticExpression.Call } => true,
            SemanticStatement.Assign { Value: SemanticExpression.Field } => true,
            SemanticStatement.Assign { Value: SemanticExpression.NewObject } => true,
            SemanticStatement.Expression { Value: SemanticExpression.Call } => true,
            SemanticStatement.StoreIntrinsic => true,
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
            read.UnionWith(SemanticExpressionWalk.All(returned).OfType<SemanticExpression.Local>().Select(local => local.Id));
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
        Func<int>? fresh = null)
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

        if (continuation.Return is { } returned && returned.Value is not null)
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
            if (returnedContinuation(continuation) is { } tail)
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

        static SemanticStatement.Return? returnedContinuation(TailAfterCall tail) =>
            tail.Return is { Value: null } returned ? returned : null;
    }

    private static Dictionary<int, SemanticBlock>? SkipOffsetSearches(
        IReadOnlyList<SlotOrigin> origins,
        InterfaceDispatchFacts layout,
        IReadOnlyDictionary<int, SemanticExpression> singles,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, SemanticBlock> rewritten)
    {
        var byKlass = new Dictionary<int, int>();
        foreach (var block in blocks.Values)
        {
            if (rewritten.ContainsKey(block.Id)
                || !LooksLikeInterfaceOffsetSearch(block, layout))
            {
                continue;
            }

            // 各臂的接收者可能是不同对象。只把 klass 读和同一对象的槽连起来。
            var reached = origins
                .Where(origin =>
                    HasKlassLoadOf(block, origin.Receiver, singles, assignments: null)
                    && CanReach(block.Id, origin.BlockId, blocks))
                .ToArray();
            if (reached.Length == 0
                || reached.Select(origin => (origin.InterfaceName, origin.Slot)).Distinct().Count() != 1)
            {
                continue;
            }

            byKlass[block.Id] = reached[0].BlockId;
        }

        if (byKlass.Count == 0)
        {
            return null;
        }

        var skipped = new Dictionary<int, SemanticBlock>();
        foreach (var (klassId, target) in byKlass)
        {
            if (!blocks.TryGetValue(klassId, out var klass))
            {
                continue;
            }

            var targetBlock = rewritten.GetValueOrDefault(target) ?? blocks.GetValueOrDefault(target);
            skipped[klassId] = RewriteSearchToBranch(
                klass,
                target,
                targetBlock,
                ReadAfterSearch(klassId, target, id => rewritten.GetValueOrDefault(id) ?? blocks.GetValueOrDefault(id)));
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
        var named = new List<(int BlockId, SemanticExpression Receiver, string Identity)>();
        var indirects = new List<(int BlockId, SemanticExpression Receiver)>();
        foreach (var block in method.Blocks)
        {
            if (FindIndirectCall(block) is { } indirect
                && indirect.Call.Arguments.Length > 0)
            {
                indirects.Add((block.Id, indirect.Call.Arguments[0]));
            }

            foreach (var statement in block.Statements)
            {
                if (NamedInterfaceCall(statement) is not { } call
                    || call.Receiver is not { } receiver)
                {
                    continue;
                }

                named.Add((
                    block.Id,
                    receiver,
                    call.Method?.ToString() ?? call.DisplayName));
            }
        }

        if (named.Count == 0)
        {
            return new VirtualDispatchFoldingResult(method, 0);
        }

        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            if (rewritten.ContainsKey(block.Id))
            {
                continue;
            }

            // 两个分支各做一次接口调用时，clang 把 klass 和 count 的读提到分支之前：这一块只剩 `if (count == 0)`，定义在支配它的块里。
            var hoisted = HoistedCountKlassOwner(block, layout, singles);
            if (hoisted is null && !LooksLikeInterfaceOffsetSearch(block, layout))
            {
                continue;
            }

            var fed = named
                .Where(call =>
                    (hoisted is not null
                        ? SameDispatchReceiver(hoisted, call.Receiver, singles, assignments)
                        : HasKlassLoadOf(block, call.Receiver, singles, assignments))
                    && CanReachWithoutCrossingSearch(block.Id, call.BlockId, blocks, layout))
                .ToArray();
            // 同一段搜索后面常常还有另一次接口调用（PopLast 的 get_Item 之后
            // 是 RemoveAt）。名字不唯一时取 BFS 最近的那次，不要整段放弃。
            if (fed.Length == 0
                || !TryNearestNamedCall(block.Id, fed, blocks, layout, out var nearest))
            {
                continue;
            }

            if (indirects.Any(indirect =>
                    SameDispatchReceiver(nearest.Receiver, indirect.Receiver, singles, assignments)
                    && CanReachWithoutCrossingSearch(block.Id, indirect.BlockId, blocks, layout)))
            {
                continue;
            }

            rewritten[block.Id] = RewriteSearchToBranch(
                block,
                nearest.BlockId,
                blocks.GetValueOrDefault(nearest.BlockId),
                ReadAfterSearch(block.Id, nearest.BlockId, id => rewritten.GetValueOrDefault(id) ?? blocks.GetValueOrDefault(id)));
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
            SemanticStatement.Assign { Value: SemanticExpression.Call call }
                when call.Dispatch == CallDispatch.Interface => call,
            SemanticStatement.Expression { Value: SemanticExpression.Call call }
                when call.Dispatch == CallDispatch.Interface => call,
            SemanticStatement.Return { Value: SemanticExpression.Call call }
                when call.Dispatch == CallDispatch.Interface => call,
            _ => null
        };

    /// <summary>
    /// 搜索块直落到 <paramref name="target"/> 之后还会读到的局部：从目标往后可达、又不在搜索区
    /// （从 klass 块出发、到目标之前经过的那些块，直落之后都走不到了）里的块中读到的。
    /// </summary>
    private static HashSet<int> ReadAfterSearch(int klass, int target, Func<int, SemanticBlock?> blockAt)
    {
        var region = new HashSet<int> { klass };
        var pending = new Stack<int>();
        if (blockAt(klass) is { } start)
        {
            foreach (var successor in SemanticReachability.StatementSuccessors(start))
            {
                pending.Push(successor);
            }
        }

        while (pending.TryPop(out var id))
        {
            if (id == target || !region.Add(id) || blockAt(id) is not { } block)
            {
                continue;
            }

            foreach (var successor in SemanticReachability.StatementSuccessors(block))
            {
                pending.Push(successor);
            }
        }

        var read = new HashSet<int>();
        var seen = new HashSet<int>(region);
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
    /// 删了它调用就读到一个没定义的局部）。按块内倒序把被留下语句读到的定义也一并留下。
    /// </summary>
    private static SemanticBlock RewriteSearchToBranch(
        SemanticBlock klass,
        int target,
        SemanticBlock? targetBlock,
        IReadOnlySet<int> readAfter)
    {
        var keep = new bool[klass.Statements.Length];
        var needed = new HashSet<int>(readAfter);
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
            SemanticStatement.Assign { Value: SemanticExpression.Call call } => call.DisplayName,
            SemanticStatement.Expression { Value: SemanticExpression.Call call } => call.DisplayName,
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
    /// 连续两次接口调用各有一段 interfaceOffsets 搜索时，第一段能走到第二段的
    /// 命名调用。若按「能到达的方法名必须唯一」会整段放弃，搜索循环就变成 Goto。
    /// 只数不穿过下一段搜索的命名调用——那才是这一次派发的目标。
    /// </summary>
    private static bool CanReachWithoutCrossingSearch(
        int from,
        int to,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        InterfaceDispatchFacts layout)
    {
        if (from == to)
        {
            return true;
        }

        var seen = new HashSet<int>();
        var pending = new Queue<int>();
        pending.Enqueue(from);
        while (pending.TryDequeue(out var id))
        {
            if (!seen.Add(id) || !blocks.TryGetValue(id, out var block))
            {
                continue;
            }

            foreach (var successor in SemanticReachability.StatementSuccessors(block))
            {
                if (successor == to)
                {
                    return true;
                }

                if (blocks.TryGetValue(successor, out var next)
                    && successor != from
                    && LooksLikeInterfaceOffsetSearch(next, layout))
                {
                    continue;
                }

                pending.Enqueue(successor);
            }
        }

        return false;
    }

    private static bool TryNearestNamedCall(
        int from,
        (int BlockId, SemanticExpression Receiver, string Identity)[] fed,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        InterfaceDispatchFacts layout,
        out (int BlockId, SemanticExpression Receiver, string Identity) nearest)
    {
        nearest = default;
        if (fed.Length == 1)
        {
            nearest = fed[0];
            return true;
        }

        var targets = fed
            .GroupBy(call => call.BlockId)
            .ToDictionary(group => group.Key, group => group.ToArray());
        var seen = new HashSet<int>();
        var pending = new Queue<int>();
        pending.Enqueue(from);
        while (pending.TryDequeue(out var id))
        {
            if (!seen.Add(id) || !blocks.TryGetValue(id, out var block))
            {
                continue;
            }

            if (targets.TryGetValue(id, out var hits))
            {
                if (hits.Select(call => call.Identity).Distinct().Count() != 1)
                {
                    return false;
                }

                nearest = hits[0];
                return true;
            }

            foreach (var successor in SemanticReachability.StatementSuccessors(block))
            {
                if (blocks.TryGetValue(successor, out var next)
                    && successor != from
                    && LooksLikeInterfaceOffsetSearch(next, layout))
                {
                    continue;
                }

                pending.Enqueue(successor);
            }
        }

        return false;
    }

    private static bool CanReach(
        int from,
        int to,
        IReadOnlyDictionary<int, SemanticBlock> blocks)
    {
        if (from == to)
        {
            return true;
        }

        var seen = new HashSet<int>();
        var pending = new Queue<int>();
        pending.Enqueue(from);
        while (pending.TryDequeue(out var id))
        {
            if (!seen.Add(id) || !blocks.TryGetValue(id, out var block))
            {
                continue;
            }

            foreach (var successor in SemanticReachability.StatementSuccessors(block))
            {
                if (successor == to)
                {
                    return true;
                }

                pending.Enqueue(successor);
            }
        }

        return false;
    }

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
                || block.Statements.Any(statement => statement is not (
                    SemanticStatement.Assign or SemanticStatement.Branch or SemanticStatement.ConditionalBranch))
                || block.Statements.Count(statement => statement is SemanticStatement.ConditionalBranch) != 1)
            {
                continue;
            }

            if (!TrySingleSearchExit(branch.TrueBlock, pure, blocks, out var trueExit, out var trueSkipped)
                || !TrySingleSearchExit(branch.FalseBlock, pure, blocks, out var falseExit, out var falseSkipped)
                || trueExit != falseExit)
            {
                continue;
            }

            var skipped = new HashSet<int>(trueSkipped);
            skipped.UnionWith(falseSkipped);
            if (!MentionsInterfaceLayout(block, layout)
                && !skipped.Any(id => blocks.TryGetValue(id, out var skippedBlock)
                    && MentionsInterfaceLayout(skippedBlock, layout)))
            {
                continue;
            }

            if (SearchDefsEscape(skipped, trueExit, blocks))
            {
                continue;
            }

            rewritten[block.Id] = RewriteSearchJoin(block, trueExit, blocks, skipped);
        }

        return rewritten.Count == 0
            ? new VirtualDispatchFoldingResult(method, 0)
            : new VirtualDispatchFoldingResult(
                SemanticReachability.KeepReachable(method, rewritten),
                rewritten.Count);
    }

    private static bool TrySingleSearchExit(
        int start,
        IReadOnlySet<int> pure,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        out int exit,
        out HashSet<int> skipped)
    {
        exit = 0;
        skipped = [];
        int? found = null;
        var seen = new HashSet<int>();
        var pending = new Stack<int>();
        pending.Push(start);
        while (pending.TryPop(out var id))
        {
            if (!seen.Add(id) || !blocks.TryGetValue(id, out var block))
            {
                continue;
            }

            if (!pure.Contains(id))
            {
                if (found is { } previous && previous != id)
                {
                    return false;
                }

                found = id;
                continue;
            }

            skipped.Add(id);
            var successors = SemanticReachability.StatementSuccessors(block).ToArray();
            if (successors.Length == 0)
            {
                return false;
            }

            foreach (var successor in successors)
            {
                pending.Push(successor);
            }
        }

        if (found is not { } unique)
        {
            return false;
        }

        exit = unique;
        return true;
    }

    private static bool IsOffsetSearchPure(SemanticBlock block)
    {
        foreach (var statement in block.Statements)
        {
            switch (statement)
            {
                case SemanticStatement.Branch:
                case SemanticStatement.ConditionalBranch:
                    continue;
                case SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local,
                    Value: { } value
                } when IsSearchComputation(value):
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
            switch (node)
            {
                case SemanticExpression.Field:
                case SemanticExpression.Call:
                case SemanticExpression.Parameter:
                case SemanticExpression.NewObject:
                    return false;
                case SemanticExpression.RuntimeIntrinsic intrinsic
                    when !IsSearchIntrinsic(intrinsic):
                    return false;
            }
        }

        return true;
    }

    private static bool IsSearchIntrinsic(SemanticExpression.RuntimeIntrinsic intrinsic) =>
        intrinsic.Name is "load.unknown" or "load.compound" or "load.compound_part"
            or "arm64.add" or "arm64.sub" or "ptr.add" or "ptr.subtract"
            or "arm64.nzcv.subtract" or "arm64.nzcv.add" or "arm64.nzcv.and"
        || intrinsic.Name.StartsWith("metadata.type", StringComparison.Ordinal);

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

    private static bool SearchDefsEscape(
        IReadOnlySet<int> skipped,
        int exit,
        IReadOnlyDictionary<int, SemanticBlock> blocks)
    {
        var defined = new HashSet<int>();
        foreach (var id in skipped)
        {
            if (!blocks.TryGetValue(id, out var block))
            {
                continue;
            }

            foreach (var statement in block.Statements)
            {
                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local local })
                {
                    defined.Add(local.Id);
                }
            }
        }

        if (defined.Count == 0)
        {
            return false;
        }

        var seen = new HashSet<int>(skipped);
        var pending = new Stack<int>();
        pending.Push(exit);
        while (pending.TryPop(out var id))
        {
            if (!seen.Add(id) || !blocks.TryGetValue(id, out var block))
            {
                continue;
            }

            foreach (var local in block.Statements.SelectMany(SemanticExpressionWalk.All).OfType<SemanticExpression.Local>())
            {
                if (defined.Contains(local.Id))
                {
                    return true;
                }
            }

            foreach (var successor in SemanticReachability.StatementSuccessors(block))
            {
                pending.Push(successor);
            }
        }

        return false;
    }

    /// <summary>
    /// 接口 / 虚方法槽查询的 helper 调用（不问是哪个接收者的）：全程序 helper 识别绑成 Interface / Virtual 的；没绑的看实参里有没有接口 klass 的
    /// metadata 和一个槽号常量（(对象, 接口, 槽) 或 (槽, 对象, 接口)）。
    /// </summary>
    private static bool IsSlotLookupCall(SemanticExpression value)
    {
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
            argument is SemanticExpression.RuntimeIntrinsic { Name: var name } && name.StartsWith(MetadataTypePrefix, StringComparison.Ordinal);
    }

    private static SemanticBlock RewriteSearchJoin(
        SemanticBlock block,
        int exit,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlySet<int> skipped)
    {
        var usedAfter = new HashSet<int>();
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
            && leftField.Key == rightField.Key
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
        for (var depth = 0; depth < 8; depth++)
        {
            if (current is not SemanticExpression.Local local
                || !singles.TryGetValue(local.Id, out var definition)
                || definition is not (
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
