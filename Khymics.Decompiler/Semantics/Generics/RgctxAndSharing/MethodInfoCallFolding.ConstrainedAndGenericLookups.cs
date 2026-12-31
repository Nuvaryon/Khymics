using System.Collections.Generic;
using System.Globalization;
using System.Collections.Immutable;
using Khymics.Decompiler.Disassembly;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Metadata;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public sealed partial class MethodInfoCallFolding
{
    private static bool TryMethodInfoFieldLoad(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IStaticFieldLookup? lookup,
        out SemanticExpression methodInfo,
        out long offset,
        int depth = 0)
    {
        methodInfo = default!;
        offset = 0;
        if (depth >= 16)
        {
            return false;
        }

        var current = Unwrap(expression, assignments);
        if (current is SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.compound_part",
                Arguments.Length: >= 2
            } part
            && SemanticConstants.TryInt64(part.Arguments[1], out var lane)
            && lane is >= 0 and <= 1024)
        {
            // ldp 两个指针：part 1 是下一格。MethodInfo 字段全是指针宽。
            // load.compound_part(load(MI, 8), 1) → MI+16 = 2021+ 的 invoker_method。
            var laneBytes = lookup?.PointerSize is > 0 and <= 8
                ? lookup.PointerSize.Value
                : 8;
            var laneOffset = lane * laneBytes;
            if (TryMethodInfoFieldLoad(
                    part.Arguments[0],
                    assignments,
                    lookup,
                    out methodInfo,
                    out var inner,
                    depth + 1))
            {
                if (inner > long.MaxValue - laneOffset)
                {
                    return false;
                }

                offset = inner + laneOffset;
                return true;
            }

            methodInfo = Unwrap(part.Arguments[0], assignments);
            offset = laneOffset;
            return true;
        }

        if (current is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown" or "load.compound",
                Arguments.Length: >= 1
            } load)
        {
            return false;
        }

        methodInfo = load.Arguments[0];
        if (load.Arguments.Length < 2)
        {
            return true;
        }

        return SemanticConstants.TryInt64(load.Arguments[1], out offset);
    }

    private bool SameMethodInfoRoot(
        SemanticExpression left,
        SemanticExpression right,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        if (left is SemanticExpression.Local rawLeft
            && right is SemanticExpression.Local rawRight
            && rawLeft.Id == rawRight.Id)
        {
            return true;
        }

        var a = Unwrap(left, assignments);
        var b = Unwrap(right, assignments);
        if (ReferenceEquals(a, b))
            return true;
        if (a is SemanticExpression.Local leftLocal
            && b is SemanticExpression.Local rightLocal
            && leftLocal.Id == rightLocal.Id)
        {
            return true;
        }

        static MethodKey? Identity(SemanticExpression value) => value switch
        {
            SemanticExpression.Call { Arguments.IsDefaultOrEmpty: true } call => call.Method,
            SemanticExpression.RuntimeIntrinsic usage => usage.UsageMethod,
            _ => null
        };
        var leftKey = Identity(a);
        var rightKey = Identity(b);
        if (leftKey is not null || rightKey is not null)
            return leftKey == rightKey;

        return TryMetadataMethod(left, assignments, out var leftName, out var leftArgument)
            && TryMetadataMethod(right, assignments, out var rightName, out var rightArgument)
            && string.Equals(leftName, rightName, StringComparison.Ordinal) && leftArgument == rightArgument;
    }

    private sealed record ConstrainedCallPrep(
        int TargetLocalId,
        bool IsStatic,
        SemanticExpression TypeArg,
        SemanticExpression MethodArg,
        SemanticExpression? ObjBufferArg,
        SemanticExpression DataBufferArg,
        SemanticExpression? BoxBufferArg);

    private sealed record ArgArrayStores(
        Dictionary<SemanticExpression, Dictionary<(int Base, long Offset), ArgumentCell>> Visible,
        long PointerSize,
        IReadOnlyDictionary<int, ImmutableArray<SemanticExpression>> AllDefinitions,
        SemanticMethod Method,
        IReadOnlyDictionary<int, ConstrainedCallPrep>? ConstrainedPreps = null,
        HashSet<int>? ConsumedConstrainedPreps = null)
    {
        private JointSolver.RuntimeTypeHandleFacts? _typeHandles;
        public JointSolver.RuntimeTypeHandleFacts TypeHandles => _typeHandles ??= new(Method, AllDefinitions, PointerSize);
    }

    private static RuntimeOperation? ProtocolOperation(SemanticExpression.RuntimeIntrinsic intrinsic) =>
        intrinsic.Operation ?? (intrinsic.Name is "il2cpp_codegen_get_runtime_constrained_call_data"
            or "il2cpp_codegen_get_runtime_static_constrained_call_data" ? HelperOperationMap.FromName(intrinsic.Name) : null);

    private static Dictionary<int, ConstrainedCallPrep> CollectConstrainedPreps(SemanticMethod method)
    {
        var preps = new Dictionary<int, ConstrainedCallPrep>();
        foreach (var statement in method.Blocks.SelectMany(b => b.Statements))
        {
            if (statement is not SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local target,
                    Value: SemanticExpression.RuntimeIntrinsic intr
                })
            {
                continue;
            }

            var operation = ProtocolOperation(intr);
            if (operation == RuntimeOperation.ConstrainedCallData && intr.Arguments.Length >= 4)
            {
                preps[target.Id] = new ConstrainedCallPrep(
                    target.Id,
                    IsStatic: false,
                    TypeArg: intr.Arguments[0],
                    MethodArg: intr.Arguments[1],
                    ObjBufferArg: intr.Arguments[2],
                    DataBufferArg: intr.Arguments[3],
                    BoxBufferArg: intr.Arguments.Length >= 5 ? intr.Arguments[4] : null);
            }
            else if (operation == RuntimeOperation.StaticConstrainedCallData && intr.Arguments.Length >= 3)
            {
                preps[target.Id] = new ConstrainedCallPrep(
                    target.Id,
                    IsStatic: true,
                    TypeArg: intr.Arguments[0],
                    MethodArg: intr.Arguments[1],
                    ObjBufferArg: null,
                    DataBufferArg: intr.Arguments[2],
                    BoxBufferArg: null);
            }
        }

        return preps;
    }

    private bool TryPlanConstrainedCallData(
        SemanticExpression.RuntimeIntrinsic call,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        INamedMethodResolver? resolver,
        IAbiLayoutClassifier? abi,
        IStaticFieldLookup? lookup,
        ArgArrayStores argStores,
        out PlannedCall planned)
    {
        planned = default!;
        if (call.Name != "call.indirect"
            || argStores.ConstrainedPreps is not { Count: > 0 } preps
            || call.Arguments.Length < 1)
        {
            return false;
        }

        // 直接间接调用：末格是 get_runtime_[static_]constrained_call_data 返回的 Il2CppMethodPointer；
        // 或经 invoker_method 间接调用：x0（arguments[0]）是该指针。
        ConstrainedCallPrep? prep = null;
        var invokedViaTarget = false;
        if (call.Arguments[^1] is SemanticExpression.Local targetLocal && preps.TryGetValue(targetLocal.Id, out var directPrep))
        {
            prep = directPrep;
            invokedViaTarget = true;
        }
        else if (call.Arguments.Length >= 5 && call.Arguments[0] is SemanticExpression.Local ptrLocal && preps.TryGetValue(ptrLocal.Id, out var invokerPrep))
        {
            prep = invokerPrep;
        }

        if (prep is null || EvaluationEffects.AnyObservable(prep.TypeArg)
            || !TryMetadataMethod(prep.MethodArg, assignments, out var usageName, out var methodTypeArgument))
        {
            return false;
        }

        ImmutableArray<SemanticExpression> userArgs;
        SemanticExpression? structureReturn = null;
        ImmutableArray<(int Base, long Offset)> consumedSlots = default;
        if (invokedViaTarget)
        {
            // 直接调用形态：
            // - 实例：ptr(callData.thisPtr, userArgs..., callData.method)
            // - 静态：ptr(userArgs..., resolvedMethod)
            var callArgs = call.Arguments.RemoveAt(call.Arguments.Length - 1);
            // 去掉末尾指向 DataBuffer 的 MethodInfo 读（callData.method 或 *resolvedMethod）
            if (callArgs.Length > 0 && ReferencesBuffer(callArgs[^1], prep.DataBufferArg, assignments))
            {
                callArgs = callArgs.RemoveAt(callArgs.Length - 1);
            }

            if (!prep.IsStatic && callArgs.Length > 0 && ReferencesBuffer(callArgs[0], prep.DataBufferArg, assignments))
            {
                callArgs = callArgs.RemoveAt(0);
            }

            userArgs = callArgs;
        }
        else
        {
            // invoker 形态：invoker(ptr, method, thisPtr, args, retVal, invokerTarget)
            var argsPtr = call.Arguments[3];
            structureReturn = call.Arguments.Length >= 6 ? call.Arguments[4] : null;
            userArgs = ReadArgArray(argsPtr, call, assignments, argStores, out consumedSlots, out _);
            if (userArgs.IsDefaultOrEmpty && IsScalarForwardedArg(argsPtr, assignments))
            {
                userArgs = [argsPtr];
            }
        }

        if (prep.IsStatic)
        {
            if (!TryBind(usageName, userArgs, assignments, resolver, abi, call.Evidence, out planned, methodTypeArgument, lookup as IInstanceFieldLookup, instanceOnly: false))
            {
                return false;
            }

            planned = planned with
            {
                Dispatch = CallDispatch.Direct,
                StructureReturn = structureReturn,
                ConsumedArgSlots = consumedSlots,
                InvokerResult = structureReturn is not null
            };
            argStores.ConsumedConstrainedPreps?.Add(prep.TargetLocalId);
            return true;
        }

        var constrainedType = ConstrainedReceiverType(prep.TypeArg, argStores, call.Evidence);
        var receiver = BuildConstrainedReceiver(prep.ObjBufferArg!, constrainedType, assignments, call.Evidence, argStores.AllDefinitions);
        if (!TryBind(usageName, userArgs.Insert(0, receiver), assignments, resolver, abi, call.Evidence, out planned, methodTypeArgument, lookup as IInstanceFieldLookup, instanceOnly: true))
        {
            return false;
        }

        planned = planned with
        {
            Dispatch = CallDispatch.Virtual,
            ConstrainedType = (constrainedType as TypeConstraint.ManagedValue)?.Type,
            StructureReturn = structureReturn,
            ConsumedArgSlots = consumedSlots,
            InvokerResult = structureReturn is not null
        };
        argStores.ConsumedConstrainedPreps?.Add(prep.TargetLocalId);
        return true;
    }

    private static bool ReferencesBuffer(
        SemanticExpression candidate,
        SemanticExpression buffer,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        var unwrapped = Unwrap(candidate, assignments);
        if (unwrapped is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound", Arguments: [var ptr, ..] })
        {
            unwrapped = Unwrap(ptr, assignments);
        }

        var buf = Unwrap(buffer, assignments);
        if (SemanticDefinitions.StructurallyEqual(unwrapped, buf))
        {
            return true;
        }

        if (unwrapped is SemanticExpression.Binary { Operator: "+" or "add", Left: var l }
            && SemanticDefinitions.StructurallyEqual(Unwrap(l, assignments), buf))
        {
            return true;
        }

        return false;
    }

    private static SemanticMethod DropSpentConstrainedPreps(SemanticMethod method, IReadOnlySet<int> consumedLocals)
    {
        var reads = new Dictionary<int, int>();
        foreach (var stmt in method.Blocks.SelectMany(b => b.Statements))
        {
            var walked = stmt is SemanticStatement.Assign { Target: SemanticExpression.Local } assign
                ? SemanticExpressionWalk.All(assign.Value)
                : SemanticExpressionWalk.All(stmt);
            foreach (var expr in walked)
            {
                if (expr is SemanticExpression.Local loc)
                {
                    reads[loc.Id] = reads.GetValueOrDefault(loc.Id) + 1;
                }
            }
        }

        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var builder = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            var changed = false;
            foreach (var stmt in block.Statements)
            {
                if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local target }
                    && consumedLocals.Contains(target.Id)
                    && reads.GetValueOrDefault(target.Id) == 0)
                {
                    changed = true;
                    continue;
                }

                builder.Add(stmt);
            }

            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(block.Id, builder.ToImmutable(), block.ExceptionSuccessors);
            }
        }

        return rewritten.Count == 0 ? method : SemanticReachability.KeepReachable(method, rewritten);
    }

    private static ArgArrayStores CollectArgArrayStores(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IStaticFieldLookup? lookup)
    {
        var pointerSize = lookup?.PointerSize is > 0 and <= 8
            ? lookup.PointerSize.Value
            : 8L;
        var constrainedPreps = CollectConstrainedPreps(method);
        var result = new ArgArrayStores(
            new(ReferenceEqualityComparer.Instance),
            pointerSize,
            AllAssignments(method),
            method,
            constrainedPreps.Count > 0 ? constrainedPreps : null,
            constrainedPreps.Count > 0 ? [] : null);
        if (method.Blocks.Any(b => b.Statements.Any(s => s is SemanticStatement.StoreIntrinsic
            { Name: "store.unknown" or "store.compound" })))
        {
            CollectReachingArguments(method, assignments, result, lookup as IInstanceFieldLookup);
        }

        return result;
    }

    private static IEnumerable<(int BaseId, long Offset, SemanticExpression Value)> EnumerateArgStores(
        SemanticStatement.StoreIntrinsic store,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        long pointerSize)
    {
        var count = store.KnownAddressStart
            ?? (store.Name == "store.compound" ? FrameByteIntervals.ValueOperandCount(store) : 1);
        var parts = store.Arguments.Length - count;
        if (count < 1 || parts is < 1 or > 2 || (count > 1 && store.Name != "store.compound")
            || (store.AccessWidth > 0 && store.AccessWidth % count != 0))
        {
            yield break;
        }

        var address = store.Arguments[count];
        var displacement = 0L;
        if (parts == 2 && !SemanticConstants.TryInt64(store.Arguments[^1], out displacement))
        {
            yield break;
        }

        var offset = 0L;
        if (!TryLocalId(address, out var baseId)
            && !TryAddress(address, assignments, out baseId, out offset))
        {
            yield break;
        }

        var stride = store.AccessWidth > 0 ? store.AccessWidth / count : pointerSize;
        for (var i = 0; i < count; i++)
        {
            yield return (baseId, offset + displacement + i * stride, store.Arguments[i]);
        }
    }

    private static bool IsPointerAligned(long offset, long pointerSize) =>
        pointerSize != 0 && offset % pointerSize == 0;

    private static ImmutableArray<SemanticExpression> ReadArgArray(
        SemanticExpression argsPtr,
        SemanticExpression.RuntimeIntrinsic call,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        ArgArrayStores argStores,
        out ImmutableArray<(int Base, long Offset)> slots,
        out ImmutableArray<SemanticExpression> pointers)
    {
        var visible = StoresVisibleTo(call, argStores);
        var pointer = argStores.PointerSize;
        ImmutableArray<(int Base, long Offset)> Slots(int baseId, long start, int count) =>
            [.. Enumerable.Range(0, count).Select(index => (baseId, start + index * pointer))];
        foreach (var id in LocalIds(argsPtr, assignments))
        {
            if (TrySequentialSlots(id, 0, visible, pointer) is { Length: > 0 } localSlots)
            {
                slots = Slots(id, 0, localSlots.Length);
                pointers = localSlots;
                return UnwrapArgSlots(localSlots, assignments, visible);
            }
        }

        if (TryAddress(argsPtr, assignments, out var baseId, out var start)
            && IsPointerAligned(start, pointer)
            && TrySequentialSlots(baseId, start, visible, pointer) is { Length: > 0 } frameSlots)
        {
            slots = Slots(baseId, start, frameSlots.Length);
            pointers = frameSlots;
            return UnwrapArgSlots(frameSlots, assignments, visible);
        }

        // 同一帧里即使只有一段连续写入，也不能证明它就是实参数组的起点。
        slots = [];
        pointers = [];
        return [];
    }

    private static bool IsScalarForwardedArg(
        SemanticExpression argsPtr,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        if (SemanticConstants.TryInt64(Unwrap(argsPtr, assignments), out var literal) && literal == 0
            || TryAddress(argsPtr, assignments, out _, out _)
            || Analyst.AddressForm.Of(argsPtr, assignments).IsFrame)
        {
            return false;
        }

        return argsPtr.Type is TypeConstraint.ManagedReference
            or TypeConstraint.ManagedValue
            or TypeConstraint.Enum
            or TypeConstraint.Float
            or TypeConstraint.Integer { Width: < 64 }
            or TypeConstraint.Integer { Width: 64, Signedness: not Signedness.Unknown };
    }

    /// <summary>
    /// 已规划的 invoker 调用把 args[] 读进了实参：那几格是 il2cpp 为这次调用临时搭的数组（<c>void* args[] = { … }</c>），调用之后
    /// 不会再有人读。写它们的语句（只写这些格的）删掉——留着的话 args[] 里装着的 alloca 块指针像是逃逸了，完全共享值模型就认不回那颗值
    /// （DOTween DOStartupDurationBased 交给 GetSpeedBasedDuration 的 <c>t.plugOptions</c> 拷贝）。这次写到达得了这些格的别的读、或地址的别的用处时不删：
    /// 按到达算，不按整个方法——clang 把这段栈又借给了后面的调用（下一次调用的 args[]、constrained 调用的返回缓冲，Mirror SnapshotInterpolation），
    /// 那些用处读的是之后重新写进去的值。
    /// </summary>
    private SemanticMethod WithoutConsumedArgArrays(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        long pointerSize)
    {
        if (t_consumedArgSlots is not { Count: > 0 } consumed)
        {
            return method;
        }

        // 别的读 / 地址的别的用处：落在这些格上的帧地址出现在写语句的地址操作数之外的任何地方。
        // 没人读的局部的定义（规划之后 args 指针 `x3 = fp - 56` 就没人用了，死代码还没删）不算。
        var read = new HashSet<int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            var target = statement is SemanticStatement.Assign { Target: SemanticExpression.Local local } ? local : null;
            foreach (var node in SemanticExpressionWalk.All(statement))
            {
                if (node is SemanticExpression.Local used && !ReferenceEquals(used, target))
                {
                    read.Add(used.Id);
                }
            }
        }

        var touches = new Dictionary<SemanticStatement, HashSet<(int Base, long Offset)>>(ReferenceEqualityComparer.Instance);
        // 交给还认不出的调用（call.*）的帧地址：被调方读几格不知道（invoker 按自己的形参个数读 args[]），那一格往上都可能被读。
        // 只算它碰到第一格的话，clang 把同一段栈先给 get_Item、再给 set_Item 的 args[] 时，后一次成对写的第二格（&item）
        // 看着没人读，被收成一格，set_Item 就绑不上了（g3 Dreamteck RemoveAtUnsorted 的 `list[i] = list[last]`）。
        var escapes = new Dictionary<SemanticStatement, List<(int Base, long Offset)>>(ReferenceEqualityComparer.Instance);
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            var escaped = new List<(int Base, long Offset)>();
            foreach (var call in SemanticExpressionWalk.All(statement).OfType<SemanticExpression.RuntimeIntrinsic>())
            {
                if (call.Name.StartsWith("call.", StringComparison.Ordinal))
                {
                    foreach (var argument in call.Arguments)
                    {
                        if (TryAddress(argument, assignments, out var escapeBase, out var escapeOffset))
                        {
                            escaped.Add((escapeBase, escapeOffset));
                        }
                    }
                }
            }

            if (escaped.Count > 0)
            {
                escapes[statement] = escaped;
            }

            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local unread } && !read.Contains(unread.Id))
            {
                continue;
            }

            var storeAddress = statement is SemanticStatement.StoreIntrinsic { Name: "store.unknown" or "store.compound" } store
                && EnumerateArgStores(store, assignments, pointerSize).Any()
                    ? store
                    : null;
            var touched = new HashSet<(int Base, long Offset)>();
            foreach (var expression in SemanticExpressionWalk.All(statement))
            {
                if (expression is SemanticExpression.RuntimeIntrinsic { Name: var name, Arguments: [var basis, var at, ..] } load
                    && name.StartsWith("load.", StringComparison.Ordinal)
                    && TryLocalId(basis, out var loadBase)
                    && SemanticConstants.TryInt64(at, out var loadOffset))
                {
                    touched.Add((loadBase, loadOffset));
                }

                if (storeAddress is null && TryAddress(expression, assignments, out var addressBase, out var addressOffset))
                {
                    touched.Add((addressBase, addressOffset));
                }
            }

            if (touched.Count > 0)
            {
                touches[statement] = touched;
            }
        }

        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var removed = new HashSet<SemanticStatement>(ReferenceEqualityComparer.Instance);
        var narrowed = new Dictionary<SemanticStatement, SemanticStatement>(ReferenceEqualityComparer.Instance);
        foreach (var block in method.Blocks)
        {
            for (var index = 0; index < block.Statements.Length; index++)
            {
                if (block.Statements[index] is not SemanticStatement.StoreIntrinsic { Name: "store.unknown" or "store.compound" } store
                    || EnumerateArgStores(store, assignments, pointerSize).ToList() is not { Count: > 0 } written
                    || !written.Any(slot => consumed.Contains((slot.BaseId, slot.Offset))
                        && (t_consumedArgSlotValues is not { Count: > 0 } consumedValues
                            || consumedValues.Contains((slot.BaseId, slot.Offset, slot.Value)))))
                {
                    continue;
                }

                var reached = written.All(slot => consumed.Contains((slot.BaseId, slot.Offset))
                        && (t_consumedArgSlotValues is not { Count: > 0 } consumedValues
                            || consumedValues.Contains((slot.BaseId, slot.Offset, slot.Value))))
                    ? written.Select(slot => ReachedTouch(blocks, block.Id, index, [(slot.BaseId, slot.Offset)], touches, escapes, assignments, pointerSize)).ToList()
                    : null;
                if (reached is not null && reached.All(use => use is null))
                {
                    removed.Add(store);
                    continue;
                }

                // 成对写的两格里只有一格之后还有用处（clang 把这段栈又借给了后面的调用）：没用处的那一格只为这次调用而写，去掉它；
                // 装着 alloca 缓冲指针的往往就是这一格，留着的话缓冲像是存进了内存。
                if (reached is [null, { }] or [{ }, null]
                    && store is { Name: "store.compound", Arguments: [_, _, var pairBase, var pairOffset, ..] })
                {
                    var kept = reached[0] is null ? written[1] : written[0];
                    narrowed[store] = new SemanticStatement.StoreIntrinsic(
                        "store.unknown",
                        [kept.Value, pairBase, new SemanticExpression.Constant(kept.Offset, pairOffset.Type, pairOffset.Evidence)],
                        store.Evidence)
                    {
                        AccessWidth = (int)pointerSize
                    };
                }

                if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_INVOKER") == "1")
                {
                    Console.Error.WriteLine(
                        $"[invoker]   args[] 写{(narrowed.ContainsKey(store) ? "留一格" : "不删")}：{SemanticDump.Statement(store)}，"
                        + string.Join(" ", written.Select(slot => $"({slot.BaseId},{slot.Offset}){(consumed.Contains((slot.BaseId, slot.Offset)) ? "" : "未读进")}"))
                        + (reached?.FirstOrDefault(use => use is not null) is { } use ? $" 到达另一处用处：{SemanticDump.Statement(use)}" : string.Empty));
                }
            }
        }

        if (removed.Count == 0 && narrowed.Count == 0)
        {
            return method;
        }

        var rewritten = method.Blocks
            .Where(block => block.Statements.Any(statement => removed.Contains(statement) || narrowed.ContainsKey(statement)))
            .ToDictionary(block => block.Id, block => block with
            {
                Statements = [.. block.Statements
                    .Where(statement => !removed.Contains(statement))
                    .Select(statement => narrowed.TryGetValue(statement, out var single) ? single : statement)]
            });
        return SemanticReachability.KeepReachable(method, rewritten);
    }

    /// <summary>
    /// 从 <paramref name="start"/> 处那次写往后，沿控制流（含异常边）走到第一处碰到 <paramref name="slots"/> 里还活着的格的语句；
    /// 整格（指针宽）重写过的格之后就不再是这次写的值。异常边按块入口时还活着的格算（抛出可能在块里的重写之前）。
    /// <paramref name="escapes"/> 里的帧地址交给了还认不出的调用：同一基址上那一格往上的都算碰到。没有返回 null。
    /// </summary>
    private static SemanticStatement? ReachedTouch(
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        int startBlock,
        int startIndex,
        HashSet<(int Base, long Offset)> slots,
        IReadOnlyDictionary<SemanticStatement, HashSet<(int Base, long Offset)>> touches,
        IReadOnlyDictionary<SemanticStatement, List<(int Base, long Offset)>> escapes,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        long pointerSize)
    {
        var pending = new Stack<(int Block, int Index, HashSet<(int Base, long Offset)> Live)>();
        pending.Push((startBlock, startIndex + 1, slots));
        var explored = new Dictionary<int, HashSet<(int Base, long Offset)>>();
        while (pending.TryPop(out var item))
        {
            if (!blocks.TryGetValue(item.Block, out var block))
            {
                continue;
            }

            var entry = item.Live;
            var live = entry;
            for (var index = item.Index; index < block.Statements.Length && live.Count > 0; index++)
            {
                var statement = block.Statements[index];
                if (touches.TryGetValue(statement, out var touched) && touched.Overlaps(live)
                    || escapes.TryGetValue(statement, out var escaped)
                        && live.Any(slot => escaped.Any(address => address.Base == slot.Base && slot.Offset >= address.Offset)))
                {
                    return statement;
                }

                if (statement is SemanticStatement.StoreIntrinsic { Name: "store.unknown" or "store.compound" } store
                    && (store.Name == "store.compound" || store.AccessWidth >= pointerSize))
                {
                    var killed = EnumerateArgStores(store, assignments, pointerSize).Select(slot => (slot.BaseId, slot.Offset)).Where(live.Contains).ToList();
                    if (killed.Count > 0)
                    {
                        live = [.. live.Except(killed)];
                    }
                }
            }

            foreach (var successor in SemanticReachability.StatementSuccessors(block))
            {
                Visit(successor, live);
            }

            if (!block.ExceptionSuccessors.IsDefaultOrEmpty)
            {
                foreach (var successor in block.ExceptionSuccessors)
                {
                    Visit(successor, entry);
                }
            }
        }

        return null;

        void Visit(int successor, HashSet<(int Base, long Offset)> live)
        {
            if (live.Count == 0)
            {
                return;
            }

            if (!explored.TryGetValue(successor, out var had))
            {
                explored[successor] = had = [];
            }

            if (live.IsSubsetOf(had))
            {
                return;
            }

            had.UnionWith(live);
            pending.Push((successor, 0, live));
        }
    }

    /// <summary>
    /// 只有沿每一条可达路径到达当前调用的值才可替换实参。
    /// </summary>
    private static IReadOnlyDictionary<(int Base, long Offset), ArgumentCell> StoresVisibleTo(
        SemanticExpression call,
        ArgArrayStores argStores)
    {
        if (argStores.Visible.TryGetValue(call, out var visible))
        {
            return visible;
        }

        return ImmutableDictionary<(int Base, long Offset), ArgumentCell>.Empty;
    }

    private static ImmutableArray<SemanticExpression> TrySequentialSlots(
        int baseId,
        long start,
        IReadOnlyDictionary<(int Base, long Offset), ArgumentCell> stores,
        long pointerSize)
    {
        var builder = ImmutableArray.CreateBuilder<SemanticExpression>();
        // void** 数组的每一项都占一个完整指针。单独的窄写和横跨多格的宽写都不能充当指针。
        for (var slot = 0; slot < stores.Count; slot++)
        {
            var displacement = slot * pointerSize;
            if (start > long.MaxValue - displacement
                || !stores.TryGetValue((baseId, start + displacement), out var cell) || cell.Width != pointerSize)
            {
                break;
            }

            builder.Add(cell.Value);
        }

        return builder.ToImmutable();
    }

    private static ImmutableArray<SemanticExpression> UnwrapArgSlots(
        ImmutableArray<SemanticExpression> values,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IReadOnlyDictionary<(int Base, long Offset), ArgumentCell> stores)
    {
        if (values.IsDefaultOrEmpty)
        {
            return values;
        }

        var builder = ImmutableArray.CreateBuilder<SemanticExpression>(values.Length);
        foreach (var value in values)
        {
            builder.Add(UnwrapStoredFrameArg(value, assignments, stores));
        }

        return builder.ToImmutable();
    }

    /// <summary>
    /// 完整共享泛型把值类型 / 开放 T 按指针传入：<c>args[i] = &amp;slot</c>。
    /// 通过调用点的可达写入还原包含间接地址的 void** 实参。
    /// </summary>
    private static ImmutableArray<SemanticExpression> UnwrapStoredFrameArgs(
        ImmutableArray<SemanticExpression> arguments,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        ArgArrayStores argStores,
        SemanticExpression call,
        ImmutableArray<TypeConstraint> parameterTypes = default,
        IAbiLayoutClassifier? abi = null)
    {
        if (arguments.IsDefaultOrEmpty)
        {
            return arguments;
        }

        if (!argStores.Visible.TryGetValue(call, out var visible))
        {
            return arguments;
        }
        var builder = ImmutableArray.CreateBuilder<SemanticExpression>(arguments.Length);
        for (var index = 0; index < arguments.Length; index++)
        {
            var argument = arguments[index];
            // out/ref T 的实参就是槽地址。AAPCS64 的 sp+N 也不能是托管对象：
            // types 表丢掉 byref 位时形参还是 T，仍不能把初始化 0 当成用户实参。
            // get_Item 的下标是整数，继续解成槽里的值。
            // 大于 16 字节的非 HFA 聚合按值传：寄存器里是整颗副本的指针，
            // 槽上最后一次标量写（m00 / 残留 float）不是用户实参。
            if (KeepsFrameAddress(ParameterTypeAt(parameterTypes, index), abi))
            {
                builder.Add(argument);
                continue;
            }

            builder.Add(UnwrapStoredFrameArg(argument, assignments, visible));
        }

        return builder.ToImmutable();
    }

    private static TypeConstraint? ParameterTypeAt(
        ImmutableArray<TypeConstraint> parameterTypes,
        int index) =>
        !parameterTypes.IsDefaultOrEmpty && (uint)index < (uint)parameterTypes.Length
            ? parameterTypes[index]
            : null;

    private static bool KeepsFrameAddress(TypeConstraint? type, IAbiLayoutClassifier? abi)
    {
        switch (type)
        {
            case TypeConstraint.ManagedByRef:
            case TypeConstraint.ManagedReference:
            case TypeConstraint.NativePointer:
                return true;
            case TypeConstraint.ManagedValue managed:
                if (abi is not null)
                {
                    var layout = abi.Classify(managed);
                    if (layout.IsHomogeneousFloatingAggregate
                        || layout.Kind is Aapcs64TypeKind.Integer
                            or Aapcs64TypeKind.Float32
                            or Aapcs64TypeKind.Float64)
                    {
                        return false;
                    }

                    // 分类器对非 HFA 大结构体常退回 Pointer：AAPCS64 按值传的就是副本指针。
                    return layout.Kind != Aapcs64TypeKind.Aggregate || layout.Size > 16;
                }

                return managed.Type is { Name.Length: > 0 } key
                    && !IsSystemNumericPrimitive(key);
            default:
                return false;
        }
    }

    private static bool IsSystemNumericPrimitive(TypeKey type) =>
        type.Namespace == "System"
        && !type.IsConstructed
        && type.Name is "Boolean" or "SByte" or "Byte" or "Int16" or "UInt16"
            or "Int32" or "UInt32" or "Int64" or "UInt64"
            or "IntPtr" or "UIntPtr" or "Char" or "Single" or "Double";

    private static bool IsPointerLike(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression>? assignments)
    {
        if (assignments is not null && TryAddress(expression, assignments, out _, out _))
        {
            return true;
        }

        return expression is SemanticExpression.Local
            or SemanticExpression.Binary
            or SemanticExpression.RuntimeIntrinsic
            {
                Name: "runtime.shared_return" or "arm64.store_writeback" or "ptr.add" or "arm64.add" or "arm64.sub"
            };
    }

    private static SemanticExpression UnwrapStoredFrameArg(
        SemanticExpression argument,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IReadOnlyDictionary<(int Base, long Offset), ArgumentCell> stores)
    {
        var current = argument;
        // 剥局部的定义只是为了找到帧地址去对槽：没对上槽时交回去的还是剥之前的那颗（到上一次对上的槽值为止）。把剥出来的定义式交回去，
        // 等于把它挪到了调用点求值——里面的局部在这之间被改写过就是错码（UniTask WhenAny 续体：元组那块的地址 `x8 = P - 对齐(size)`，
        // P 那颗局部之后又被赋成 `*V`，invoker 实参剥成 `P - 对齐(size)` 之后 P 被当成值，写出 `TrySetResult((ValueTuple<…>)(result - …))`）。
        var settled = argument;
        for (var hop = 0; hop < 4; hop++)
        {
            // TryAddress(Local) 对任意局部都成功（偏移 0）。下标若还是
            // `addr = sp-12` 这枚局部，会在 (addr, 0) 找不到槽就停，不再剥到帧位移。
            // 只剥地址定义：`out view` 的局部定义常是 default(T)/0，剥下去会把
            // 具名调用的 out 实参收成 0L。
            if (current is SemanticExpression.Local local
                && !stores.ContainsKey((local.Id, 0))
                && assignments.TryGetValue(local.Id, out var definition)
                && !(definition is SemanticExpression.Local { Id: var peeled } && peeled == local.Id)
                && IsAddressDefinition(definition, assignments))
            {
                current = definition;
                continue;
            }

            if (!TryAddress(current, assignments, out var baseId, out var offset)
                || !stores.TryGetValue((baseId, offset), out var stored)
                || SameStored(current, stored.Value, assignments))
            {
                break;
            }

            current = stored.Value;
            settled = stored.Value;
        }

        return settled;
    }

    private static bool IsAddressDefinition(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        var current = expression;
        for (var depth = 0; depth < 4; depth++)
        {
            switch (current)
            {
                case SemanticExpression.Binary { Operator: "+" or "-" }:
                    return true;
                case SemanticExpression.RuntimeIntrinsic
                {
                    Name: "ptr.add" or "arm64.add" or "arm64.sub" or "arm64.store_writeback"
                        or "runtime.shared_return"
                }:
                    return true;
                case SemanticExpression.Local inner
                    when assignments.TryGetValue(inner.Id, out var nested)
                    && !(nested is SemanticExpression.Local { Id: var id } && id == inner.Id):
                    current = nested;
                    continue;
                default:
                    return false;
            }
        }

        return false;
    }

    private static bool SameStored(
        SemanticExpression left,
        SemanticExpression right,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        var a = Unwrap(left, assignments);
        var b = Unwrap(right, assignments);
        return a.Equals(b);
    }

    private static bool TryAddress(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        out int baseId,
        out long offset)
    {
        baseId = -1;
        offset = 0;
        var current = Unwrap(expression, assignments);
        switch (current)
        {
            case SemanticExpression.Binary { Operator: "+" or "-" } binary
                when TryFrameBase(binary.Left, assignments, out baseId)
                    && SemanticConstants.TryInt64(binary.Right, out var delta):
                offset = binary.Operator == "-" ? -delta : delta;
                return true;
            case SemanticExpression.Binary { Operator: "+" } flipped
                when SemanticConstants.TryInt64(flipped.Left, out var addend)
                    && TryFrameBase(flipped.Right, assignments, out baseId):
                offset = addend;
                return true;
            case SemanticExpression.RuntimeIntrinsic
            {
                Name: "ptr.add" or "arm64.add",
                Arguments.Length: 2
            } add
                when TryFrameBase(add.Arguments[0], assignments, out baseId)
                    && SemanticConstants.TryInt64(add.Arguments[1], out var plus):
                offset = plus;
                return true;
            case SemanticExpression.RuntimeIntrinsic
            {
                Name: "arm64.sub",
                Arguments.Length: 2
            } sub
                when TryFrameBase(sub.Arguments[0], assignments, out baseId)
                    && SemanticConstants.TryInt64(sub.Arguments[1], out var minus):
                offset = -minus;
                return true;
            case SemanticExpression.Local local:
                baseId = local.Id;
                offset = 0;
                return true;
            default:
                return false;
        }
    }

    /// <summary>
    /// 帧基址要停在 SSA 局部上。再剥一层会走到
    /// <c>arm64.store_writeback</c>，和 <c>store(…, sp#93, -32)</c> 对不上。
    /// </summary>
    private static bool TryFrameBase(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        out int baseId) =>
        TryLocalId(expression, out baseId)
        || TryLocalId(Unwrap(expression, assignments), out baseId);

    private static IEnumerable<int> LocalIds(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        if (expression is SemanticExpression.Local local)
        {
            yield return local.Id;
        }

        if (Unwrap(expression, assignments) is SemanticExpression.Local unwrapped
            && (expression is not SemanticExpression.Local same || same.Id != unwrapped.Id))
        {
            yield return unwrapped.Id;
        }
    }

    private static bool TryLocalId(SemanticExpression expression, out int id)
    {
        if (expression is SemanticExpression.Local local)
        {
            id = local.Id;
            return true;
        }

        id = -1;
        return false;
    }

    private static bool IsFloatLike(SemanticExpression expression) =>
        expression.Type is TypeConstraint.Float
        || expression is SemanticExpression.Constant { Value: float or double };

    private static bool TryHelperMethodUsage(
        SemanticExpression.RuntimeIntrinsic helper,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        out string name,
        out TypeKey? methodTypeArgument)
    {
        name = "";
        methodTypeArgument = null;
        foreach (var argument in helper.Arguments)
        {
            var current = Unwrap(argument, assignments);
            if (current is SemanticExpression.RuntimeIntrinsic usage
                && usage.Name.StartsWith(MetadataMethodPrefix, StringComparison.Ordinal))
            {
                name = usage.Name;
                methodTypeArgument = SharedGenericUseFolding.UsageInstantiationArgument(usage);
                return true;
            }
        }

        return false;
    }

    private HashSet<int> CollectMethodInfoLocals(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IVirtualDispatchResolver? dispatchResolver = null,
        IStaticFieldLookup? lookup = null)
    {
        var locals = new HashSet<int>();
        foreach (var expression in method.Blocks
            .SelectMany(block => block.Statements)
            .SelectMany(CallExpressions))
        {
            if (expression is not SemanticExpression.RuntimeIntrinsic call
                || call.Name is not ("call.unknown" or "call.indirect")
                || !TryFindMethodInfo(
                    call.Arguments,
                    assignments,
                    dispatchResolver,
                    lookup,
                    out var index,
                    out _,
                    out _,
                    out _))
            {
                continue;
            }

            CollectLocals(call.Arguments[index], assignments, locals);
        }

        return locals;
    }

    private static IEnumerable<SemanticExpression> CallExpressions(SemanticStatement statement)
    {
        switch (statement)
        {
            case SemanticStatement.Assign assign:
                yield return assign.Value;
                break;
            case SemanticStatement.Expression expression:
                yield return expression.Value;
                break;
            case SemanticStatement.Return { Value: { } value }:
                yield return value;
                break;
            case SemanticStatement.Throw thrown:
                yield return thrown.Value;
                break;
        }
    }

    private static void CollectLocals(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        ISet<int> locals)
    {
        var current = expression;
        for (var depth = 0; depth < 8; depth++)
        {
            switch (current)
            {
                case SemanticExpression.Local local:
                    locals.Add(local.Id);
                    if (!assignments.TryGetValue(local.Id, out var definition))
                    {
                        return;
                    }

                    current = definition;
                    continue;
                case SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.unknown" or "load.compound" or "load.compound_part",
                    Arguments.Length: >= 1
                } load:
                    current = load.Arguments[0];
                    continue;
                default:
                    return;
            }
        }
    }

    private static bool IsGenericInvokePreludeCall(SemanticExpression expression) =>
        expression is SemanticExpression.RuntimeIntrinsic intrinsic
        && (intrinsic.Operation == RuntimeOperation.GenericVirtualMethodLookup
            || IsGenericInvokeHelper(intrinsic.Name)
            || IsUnboundGenericInvoke(intrinsic));

    /// <summary>
    /// <c>call.unknown(def, metadata.method)</c> 的结果是膨胀后的 MethodInfo。
    /// 第一个实参本身就是 <c>metadata.method:Callee</c> 时，这是一次直接调用。
    /// 第一个实参是托管对象（定了类型的引用 / 值）时也是直接调用：<c>def</c> 是 vtable 槽里读出来的 MethodInfo*，不是对象——
    /// <c>reader.ReadBlittable&lt;uint&gt;()</c> 这种目标没认出来的泛型实例方法，实参正好是（接收者，隐藏的 MethodInfo），结果是它的返回值
    /// （sa Mirror SyncList.OnDeserializeDelta：下标 <c>(int)reader.ReadUInt()</c> 被当成膨胀后的 MethodInfo，后面那次接口调用成了
    /// <c>objects.ReadBlittable&lt;uint&gt;()</c>）。
    /// </summary>
    private static bool IsUnboundGenericInvoke(SemanticExpression.RuntimeIntrinsic helper) =>
        IsUnboundGenericInvoke(helper, assignments: null);

    private static bool IsUnboundGenericInvoke(
        SemanticExpression.RuntimeIntrinsic helper,
        IReadOnlyDictionary<int, SemanticExpression>? assignments)
    {
        if (helper.Name != "call.unknown" || helper.Arguments.Length != 2 || IsManagedObject(helper.Arguments[0]))
        {
            return false;
        }

        var first = assignments is null
            ? helper.Arguments[0]
            : Unwrap(helper.Arguments[0], assignments);
        return first is not SemanticExpression.RuntimeIntrinsic usage
            || !usage.Name.StartsWith(MetadataMethodPrefix, StringComparison.Ordinal);
    }

    /// <summary>定了托管类型的值（<c>System.Reflection.MethodInfo</c> 除外：降层拿它标 MethodInfo*）。</summary>
    private static bool IsManagedObject(SemanticExpression expression) =>
        expression.Type is TypeConstraint.ManagedValue
        || expression.Type is TypeConstraint.ManagedReference { Type: { } type }
            && !(type.Namespace == "System.Reflection" && type.Name == "MethodInfo");

    private static bool IsGenericInvokeHelper(string name)
    {
        if (name is "il2cpp.virtual" or "il2cpp.interface")
        {
            return true;
        }

        return name.Contains("generic_virtual", StringComparison.Ordinal)
            || name.Contains("generic_interface", StringComparison.Ordinal);
    }

    private static CallDispatch GenericInvokeDispatch(string name) =>
        name.Contains("interface", StringComparison.Ordinal)
            ? CallDispatch.Interface
            : CallDispatch.Virtual;

    /// <summary>
    /// <c>get_generic_virtual_method_internal(def, inflated)</c> 的两个实参都是
    /// MethodInfo*。不能把它折成 <c>def.Foo()</c>。
    /// </summary>
    private bool IsGenericInvokePrelude(
        ImmutableArray<SemanticExpression> arguments,
        IReadOnlyDictionary<int, SemanticExpression> assignments) =>
        arguments.Length > 0
        && arguments.All(argument => IsMethodPointerLike(argument, assignments));

    private bool IsMethodPointerLike(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        var current = Unwrap(expression, assignments);
        if (TryMetadataMethod(current, assignments, out _, out _))
        {
            return true;
        }

        return current is SemanticExpression.RuntimeIntrinsic intrinsic
            && (intrinsic.Operation == RuntimeOperation.GenericVirtualMethodLookup
                || IsGenericInvokeHelper(intrinsic.Name)
                || intrinsic.Name is "load.unknown" or "load.compound" or "load.compound_part"
                    && intrinsic.Arguments.Length >= 1
                    && IsMethodPointerLike(intrinsic.Arguments[0], assignments));
    }

    private static bool IsFreshDelegateAllocation(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        var current = Unwrap(expression, assignments);
        if (current is SemanticExpression.NewObject created)
        {
            return DelegateTypes.IsDelegate(created.ObjectType);
        }

        if (current is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "call.unknown",
                Arguments.Length: >= 1
            } call)
        {
            return false;
        }

        var klass = Unwrap(call.Arguments[0], assignments);
        return klass is SemanticExpression.RuntimeIntrinsic typeUsage
            && FactDbVirtualDispatchResolver.TryParseTypeUsageName(
                typeUsage.Name,
                out var assembly,
                out var fullName)
            && FactDbVirtualDispatchResolver.TypeKeyFromFullName(assembly, fullName) is { } allocated
            && DelegateTypes.IsDelegate(allocated);
    }

    private static SemanticExpression Unwrap(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        var current = expression;
        for (var depth = 0; depth < 12; depth++)
        {
            if (current is SemanticExpression.Local local
                && assignments.TryGetValue(local.Id, out var definition))
            {
                current = definition;
                continue;
            }

            if (current is SemanticExpression.Unary
                {
                    Operator: "zero_extend" or "sign_extend" or "cast" or "truncate" or "copy",
                    Operand: var inner
                })
            {
                current = inner;
                continue;
            }

            return current;
        }

        return current;
    }

    private static bool IsMetadataUsage(SemanticExpression expression) =>
        expression is SemanticExpression.RuntimeIntrinsic intrinsic
        && (intrinsic.Name.StartsWith("metadata.", StringComparison.Ordinal)
            || intrinsic.Name.StartsWith("got.", StringComparison.Ordinal));

    /// <summary>
    /// 接口快/慢路径钻石会把同一份 <c>VirtualInvokeData</c> / MethodInfo 写进
    /// 同一个局部。多赋值不在 <see cref="SingleAssignments"/> 里，链就断了。
    /// 各臂若定出同一个接口槽，或一边是 lookup、一边是 vtable 上的 invoke data
    /// 位移，取能定名的那条——输出仍用原局部，这里只是给解引用表。
    /// 2020–6000 都是这套 interfaceOffsets + helper 钻石，不是某个脚本的形状。
    /// </summary>
    private Dictionary<int, SemanticExpression> AssignmentsForMethodInfo(
        SemanticMethod method,
        IVirtualDispatchResolver? dispatchResolver,
        IStaticFieldLookup? lookup)
    {
        var assignments = SingleAssignments(method);
        var all = AllAssignments(method);
        for (var round = 0; round < 4; round++)
        {
            var changed = false;
            foreach (var (id, values) in all)
            {
                if (values.Length < 2 || assignments.ContainsKey(id))
                {
                    continue;
                }

                if (TryAgreeInterfaceLookup(values, assignments, out var agreed)
                    || TryAgreeMethodInfo(values, assignments, dispatchResolver, lookup, out agreed)
                    || TryAgreeRgctxTable(values, assignments, out agreed)
                    || TryAgreeMetadataEntity(values, assignments, out agreed))
                {
                    assignments[id] = agreed;
                    changed = true;
                }
            }

            if (!changed)
            {
                break;
            }
        }

        return assignments;
    }

    /// <summary>
    /// 共享泛型开头的 <c>il2cpp_rgctx_method_init</c>：<c>t = method-&gt;rgctx_data; if (t == null) { InitRgctx(method); t = method-&gt;rgctx_data; }</c>，
    /// 汇合后的 t 有两次赋值，读的是同一格（初始化前后各读一次）。两边都是从 <c>runtime.methodinfo()</c> 沿常量位移读到的同一条链时，
    /// 它就是这张 RGCTX 表：随后 <c>metadata.method:M(t, 8)</c> 是槽里的 MethodInfo，不是在调用 M（g2 Extensions.GetValueAtIndexOrDefault
    /// 把 <c>rgctx_data[1].method</c> 写成了 <c>ValueAtIndexExists(rgctx, 8L)</c>）。
    /// </summary>
    private static bool TryAgreeRgctxTable(
        ImmutableArray<SemanticExpression> values,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        out SemanticExpression agreed)
    {
        agreed = default!;
        SemanticExpression? first = null;
        foreach (var value in values)
        {
            var current = Unwrap(value, assignments);
            if (!IsRgctxSlotLoad([current], assignments) || current is SemanticExpression.RuntimeIntrinsic { Name: "runtime.methodinfo" })
            {
                return false;
            }

            if (first is not null && !SemanticDefinitions.StructurallyEqual(first, current)) return false;
            first ??= current;
        }

        agreed = first!;
        return first is not null;
    }

    /// <summary>
    /// 每一路都是同一个 metadata 实体（同一枚 usage / RGCTX 项解出的类型、方法、字段……）：那是运行时解好的句柄，与走哪条路无关，
    /// 汇合后就是它。clang 把「类没初始化就先初始化」的两条路尾合并之后，约束调用的类型实参是两次读同一 RGCTX 项的 φ
    /// （UniTask AsyncReactiveProperty&lt;T&gt;.ToString 的 <c>il2cpp_codegen_runtime_constrained_call(T, …)</c>）：
    /// 认不出时接收者不定型，完全共享的值模型整块放弃。同一实体按 <see cref="SemanticDefinitions.StructurallyEqual"/>（同名不同实例不算）。
    /// </summary>
    private static bool TryAgreeMetadataEntity(
        ImmutableArray<SemanticExpression> values,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        out SemanticExpression agreed)
    {
        agreed = default!;
        SemanticExpression? first = null;
        foreach (var value in values)
        {
            var current = Unwrap(value, assignments);
            if (current is not SemanticExpression.RuntimeIntrinsic { Name: var name } || !name.StartsWith("metadata.", StringComparison.Ordinal)
                || first is not null && !SemanticDefinitions.StructurallyEqual(first, current))
            {
                return false;
            }

            first ??= current;
        }

        if (first is null)
        {
            return false;
        }

        agreed = first;
        return true;
    }

    private static bool TryAgreeInterfaceLookup(
        ImmutableArray<SemanticExpression> values,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        out SemanticExpression agreed)
    {
        agreed = default!;
        string? name = null;
        string? assembly = null;
        int? slot = null;
        SemanticExpression? lookup = null;
        foreach (var value in values)
        {
            if (TryReadInterfaceLookup(value, assignments, out var interfaceName, out var image, out var foundSlot))
            {
                if (name is null)
                {
                    name = interfaceName;
                    assembly = image;
                    slot = foundSlot;
                    lookup = Unwrap(value, assignments);
                    continue;
                }

                if (!string.Equals(name, interfaceName, StringComparison.Ordinal)
                    || slot != foundSlot
                    || !FactDbVirtualDispatchResolver.SameAssemblyName(assembly, image)
                        && !string.IsNullOrEmpty(assembly)
                        && !string.IsNullOrEmpty(image))
                {
                    return false;
                }

                continue;
            }

            if (!IsCompatibleInvokeDataArm(value, assignments))
            {
                return false;
            }
        }

        if (lookup is null)
        {
            return false;
        }

        agreed = lookup;
        return true;
    }

    private bool TryAgreeMethodInfo(
        ImmutableArray<SemanticExpression> values,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IVirtualDispatchResolver? dispatchResolver,
        IStaticFieldLookup? lookup,
        out SemanticExpression agreed)
    {
        agreed = default!;
        string? usage = null;
        SemanticExpression? chosen = null;
        foreach (var value in values)
        {
            if (TryMetadataMethod(
                value,
                assignments,
                out var name,
                out _,
                out _,
                dispatchResolver,
                lookup))
            {
                if (usage is null)
                {
                    usage = name;
                    chosen = value;
                    continue;
                }

                if (!string.Equals(usage, name, StringComparison.Ordinal))
                {
                    return false;
                }

                continue;
            }

            if (!IsCompatibleInvokeDataArm(value, assignments))
            {
                return false;
            }
        }

        if (chosen is null)
        {
            return false;
        }

        agreed = chosen;
        return true;
    }

    /// <summary>
    /// 快路径臂：<c>klass + vtable + slot×16</c> 上的指针加减 / 再 ldr。
    /// 不是用户值，也不是另一次调用。
    /// </summary>
    private static bool IsCompatibleInvokeDataArm(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        var current = Unwrap(expression, assignments);
        return current switch
        {
            SemanticExpression.Local => false,
            SemanticExpression.Binary { Operator: "+" or "-" } => true,
            SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown" or "load.compound" or "load.compound_part"
                    or "ptr.add" or "arm64.add" or "arm64.sub"
            } => true,
            _ => false
        };
    }

    private static Dictionary<int, ImmutableArray<SemanticExpression>> AllAssignments(
        SemanticMethod method)
    {
        var values = new Dictionary<int, ImmutableArray<SemanticExpression>.Builder>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local local } assign)
            {
                if (!values.TryGetValue(local.Id, out var builder))
                {
                    builder = ImmutableArray.CreateBuilder<SemanticExpression>();
                    values[local.Id] = builder;
                }

                builder.Add(assign.Value);
            }
        }

        return values.ToDictionary(entry => entry.Key, entry => entry.Value.ToImmutable());
    }

    private static Dictionary<int, SemanticExpression> SingleAssignments(SemanticMethod method)
    {
        var all = new Dictionary<int, List<SemanticExpression>>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local local } assign)
            {
                if (!all.TryGetValue(local.Id, out var list))
                {
                    all[local.Id] = list = [];
                }

                list.Add(assign.Value);
            }
        }

        var values = new Dictionary<int, SemanticExpression>();
        foreach (var (id, list) in all)
        {
            if (list.Count == 1)
            {
                values[id] = list[0];
            }
        }

        for (var round = 0; round < 3; round++)
        {
            var added = false;
            foreach (var (id, list) in all)
            {
                if (list.Count < 2 || values.ContainsKey(id))
                {
                    continue;
                }

                var first = SemanticDefinitions.Deref(list[0], values);
                var agree = true;
                for (var index = 1; index < list.Count; index++)
                {
                    var other = SemanticDefinitions.Deref(list[index], values);
                    if (!SemanticDefinitions.StructurallyEqual(first, other)
                        && !(first is SemanticExpression.RuntimeIntrinsic { Name: var n1 }
                            && other is SemanticExpression.RuntimeIntrinsic { Name: var n2 }
                            && n1 == n2
                            && n1.StartsWith(MetadataMethodPrefix, StringComparison.Ordinal)))
                    {
                        agree = false;
                        break;
                    }
                }

                if (agree)
                {
                    values[id] = first;
                    added = true;
                }
            }

            if (!added)
            {
                break;
            }
        }

        return values;
    }

    /// <summary>
    /// 被调方不读的形参被跨过程优化成 undef 后，寄存器里残留的调用方入口 <c>runtime.methodinfo</c>
    /// 落到用户形参位置上时写回形参类型默认值，避免被误删成隐藏实参导致后续实参整体错位。
    /// </summary>
    public static SemanticMethod FoldUndefinedArguments(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        // 无元数据签名的原生函数（<native>::sub_...）把入口 x1 占位绑成 runtime.methodinfo()，
        // 它实际是调用方传入的真实寄存器实参（例如 ReadOnlySpan._length），内联前绝不能折成 default。
        if (method.Method.DeclaringType is { Assembly: "", Name: "<native>" })
        {
            return method;
        }
        var definitions = new Dictionary<int, List<SemanticExpression>>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value })
            {
                if (!definitions.TryGetValue(target.Id, out var values))
                {
                    definitions[target.Id] = values = [];
                }

                values.Add(value);
            }
        }

        bool? Undefined(SemanticExpression value, HashSet<int> visiting)
        {
            switch (value)
            {
                case SemanticExpression.RuntimeIntrinsic { Name: "runtime.methodinfo", Arguments.Length: 0 }:
                    return true;
                case SemanticExpression.Unknown:
                    return false;
                case SemanticExpression.Local local when definitions.TryGetValue(local.Id, out var values):
                    if (!visiting.Add(local.Id))
                    {
                        return false;
                    }

                    var seen = false;
                    foreach (var defined in values)
                    {
                        if (Undefined(defined, visiting) is not { } each)
                        {
                            return null;
                        }

                        seen |= each;
                    }

                    return seen;
                default:
                    return null;
            }
        }

        return SemanticExpressionMap.Map(method, expression =>
        {
            if (expression is not SemanticExpression.Call { Method: not null, ParameterTypes: { IsDefaultOrEmpty: false } parameters } call
                || parameters.Length != call.Arguments.Length)
            {
                return expression;
            }

            var arguments = call.Arguments;
            for (var index = 0; index < arguments.Length; index++)
            {
                if (Undefined(arguments[index], []) == true
                    && parameters[index] is TypeConstraint.ManagedReference or TypeConstraint.ManagedValue or TypeConstraint.Integer or TypeConstraint.Float or TypeConstraint.Enum)
                {
                    arguments = arguments.SetItem(index, new SemanticExpression.RuntimeIntrinsic("Default", [], parameters[index], arguments[index].Evidence));
                }
            }

            return arguments == call.Arguments ? expression : call with { Arguments = arguments };
        });
    }
}
