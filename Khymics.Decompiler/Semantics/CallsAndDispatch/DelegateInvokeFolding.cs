using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public sealed record DelegateInvokeFoldingResult(SemanticMethod Method, int Folded);

/// <summary>
/// 把委托 <c>Invoke</c> 的内联调用折回一次方法调用。
///
/// 源码里一句 <c>handler?.Invoke(arg)</c>，il2cpp 会展开成读
/// <c>Il2CppDelegate.invoke_impl_this / method / invoke_impl</c>，再
/// <c>blr invoke_impl(invoke_impl_this, args…, method)</c>。照实翻译就是
/// 几句 <c>load.unknown</c> 加一句 <c>call.indirect</c>。
///
/// 折叠的事实链来自画像里的 <c>Il2CppDelegate</c> 实测偏移，不是猜的常量：
/// 访存必须落在同一个委托对象的 <c>invoke_impl_this</c>（或 <c>method_ptr</c>）
/// 与 <c>method</c> 上。Unity 2022 常 <c>blr x8</c>，目标即 <c>invoke_impl</c>；
/// 若那一格没进实参表，接收者必须已经是委托类型才折，避免把普通对象上碰巧
/// 等于画像偏移的字段收成 Invoke。
/// </summary>
public static class DelegateInvokeFolding
{
    public static DelegateInvokeFoldingResult Apply(
        SemanticMethod method,
        IVirtualDispatchResolver? resolver,
        IDelegateSignatureLookup? signatures = null,
        IInstanceFieldLookup? fields = null)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (resolver?.DelegateLayout is not { } layout)
        {
            return new DelegateInvokeFoldingResult(method, 0);
        }

        method = SplitTailMergedDelegateIndirectBlocks(method, layout);
        var reachable = SemanticReachability.AssignmentReachable(method);
        var definitions = SemanticDefinitions.Collect(method, reachable);
        var constructor = method.Method.Name == ".ctor" && fields is IRuntimeDelegateLookup runtime
            ? DelegateConstructor.TryBind(method, runtime, definitions, layout)
            : null;
        var allDefinitions = AllDefinitions(method);
        var registerDefinitions = VirtualDispatchFolding.CollectRegisterDefinitions(method);
        var byParameter = DelegateTypesByParameter(method);
        var rewritten = new Dictionary<int, SemanticBlock>();
        var folded = 0;
        OutgoingArea? outgoing = null;
        foreach (var block in method.Blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>();
            var changed = false;
            for (var index = 0; index < block.Statements.Length; index++)
            {
                var statement = block.Statements[index];
                if (Rewrite(
                        statement,
                        method,
                        block,
                        index,
                        reachable,
                        definitions,
                        allDefinitions,
                        registerDefinitions,
                        layout,
                        constructor,
                        signatures,
                        fields,
                        byParameter,
                        ref outgoing,
                        out var nestedFolded) is { } replacement)
                {
                    statements.Add(replacement);
                    folded += nestedFolded;
                    changed = true;
                    continue;
                }

                statements.Add(statement);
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
            ? new DelegateInvokeFoldingResult(method, 0)
            : new DelegateInvokeFoldingResult(
                rewritten.Count == 0
                    ? method
                    : SemanticReachability.KeepReachable(method, rewritten),
                folded);
    }

    private static SemanticStatement? Rewrite(
        SemanticStatement statement,
        SemanticMethod method,
        SemanticBlock block,
        int statementIndex,
        IReadOnlySet<int> reachable,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, List<SemanticExpression>> allDefinitions,
        IReadOnlyDictionary<int, List<SemanticExpression>> registerDefinitions,
        DelegateInvokeFacts layout,
        DelegateConstructor? constructor,
        IDelegateSignatureLookup? signatures,
        IInstanceFieldLookup? fields,
        IReadOnlyDictionary<int, TypeKey> byParameter,
        ref OutgoingArea? outgoing,
        out int foldedCount)
    {
        foldedCount = 0;
        var currentOutgoing = outgoing;
        var count = 0;
        // 统一递归改写语句内所有嵌套的 call.indirect 与未定型 Delegate 调用（含 Binary / Unary / ConditionalBranch / Call 实参 / NewObject），
        // 避免遗漏 if (pred(x)) 或 1 + fn(x) 等内嵌委托调用。
        var mapped = SemanticExpressionRewrite.Statement(statement, expression =>
        {
            if (constructor?.Rewrite(expression) is { } field)
            {
                count++;
                return field;
            }

            if (expression is SemanticExpression.RuntimeIntrinsic { Name: "call.indirect" } indirect
                && TryFold(
                    indirect,
                    method,
                    block,
                    statementIndex,
                    reachable,
                    definitions,
                    allDefinitions,
                    registerDefinitions,
                    layout,
                    signatures,
                    fields,
                    byParameter,
                    ref currentOutgoing) is { } folded)
            {
                count++;
                return folded;
            }

            // Unity 6000.6 外联委托调用助手：il2cpp_codegen_delegate_invoke_*(methodPtr, method, thisPtr, args, result)
            if (expression is SemanticExpression.RuntimeIntrinsic delegateHelper
                && (delegateHelper.Operation == RuntimeOperation.DelegateInvoke
                    || delegateHelper.Name.StartsWith("il2cpp_codegen_delegate_invoke_", StringComparison.Ordinal))
                && TryFoldDelegateInvokeHelper(
                    delegateHelper,
                    method,
                    block,
                    statementIndex,
                    definitions,
                    signatures,
                    fields,
                    byParameter) is { } helperFolded)
            {
                count++;
                return helperFolded;
            }

            if (expression is SemanticExpression.Call { Dispatch: CallDispatch.Delegate } invoke
                && TryRefineDelegateCall(invoke, method, block, statementIndex, reachable, definitions, signatures, fields, byParameter) is { } refined)
            {
                count++;
                return refined;
            }

            return expression;
        });
        outgoing = currentOutgoing;
        if (count == 0)
        {
            return null;
        }

        foldedCount = count;
        return mapped;
    }

    private static SemanticExpression.Call? TryRefineDelegateCall(
        SemanticExpression.Call invoke,
        SemanticMethod method,
        SemanticBlock block,
        int statementIndex,
        IReadOnlySet<int> reachable,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IDelegateSignatureLookup? signatures,
        IInstanceFieldLookup? fields,
        IReadOnlyDictionary<int, TypeKey> byParameter)
    {
        if (invoke.Receiver is not { } receiver || invoke.Method is { Name: not "Invoke" }
            || invoke.Method is null && invoke.DisplayName is "BeginInvoke" or "EndInvoke")
        {
            return null;
        }

        var reachedReceiver = SemanticDefinitions.Reaching(receiver, method, block, statementIndex, reachable);
        var typed = ResolveDelegateReceiverType(receiver, definitions, byParameter)
            ?? (!ReferenceEquals(reachedReceiver, receiver) ? ResolveDelegateReceiverType(reachedReceiver, definitions, byParameter) : null);
        if (typed is { Namespace: "System", Name: "Delegate" or "MulticastDelegate" }
            && !ReferenceEquals(reachedReceiver, receiver)
            && ResolveDelegateReceiverType(reachedReceiver, definitions, byParameter) is { } refinedDelegate
            && refinedDelegate is not { Namespace: "System", Name: "Delegate" or "MulticastDelegate" })
        {
            typed = refinedDelegate;
        }
        if (typed is not { } delegateType)
        {
            return null;
        }

        var coreLib = SemanticLayoutHelper.CoreLibAssembly(method, fields);
        var declaredReturn = WellKnownDelegateReturn(delegateType, fields, coreLib, invoke.Evidence) ?? signatures?.InvokeReturnType(delegateType);
        var needsReturn = declaredReturn is not null && ShouldAdoptDeclaredReturn(invoke.Type, declaredReturn);
        var isConcreteDelegate = delegateType is not { Namespace: "System", Name: "Delegate" or "MulticastDelegate" };
        var needsMethod = invoke.Method is null
            || (isConcreteDelegate && invoke.Method.Value.DeclaringType is { Namespace: "System", Name: "Delegate" or "MulticastDelegate" });
        var resolvedParameters = signatures?.InvokeParameterTypes(delegateType) ?? [];
        if (resolvedParameters.IsDefaultOrEmpty)
        {
            resolvedParameters = WellKnownDelegateParameters(delegateType, fields, invoke.Evidence);
        }

        // 若早趟折叠委托调用时接收者尚未定型（typed == null 或仅知 MulticastDelegate），
        // 1) FGS 泛型委托末尾的隐藏 il2cppRetVal 帧指针会留在 invoke.Arguments 末尾；
        // 2) 未定型时无法按委托元数裁掉尾随 caller-saved 占位实参（x4..v3）。接收者定型为具体委托后在此一并收敛。
        var arguments = invoke.Arguments;
        var structureReturn = invoke.StructureReturn;
        var isFullySharedCallee = invoke.IsFullySharedCallee;
        var fgsPointerParamMask = invoke.SharedGenericPointerParamBits;
        var extractedFgsReturn = false;
        if (structureReturn is null
            && delegateType.IsConstructed
            && !resolvedParameters.IsDefault
            && arguments.Length == resolvedParameters.Length + 1
            && declaredReturn is not null
            && declaredReturn is not TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Void" } }
            && declaredReturn is not TypeConstraint.ManagedByRef
            && IsKnownOrGenericDelegateOpenLayout(delegateType, resolvedParameters.Length, fields, out var openParamMask, out var openReturnVaries)
            && openReturnVaries
            && IsFrameAddressCandidate(arguments[^1], definitions))
        {
            structureReturn = arguments[^1];
            arguments = arguments[..resolvedParameters.Length];
            isFullySharedCallee = true;
            extractedFgsReturn = true;
            for (var i = 0; i < resolvedParameters.Length; i++)
            {
                if ((openParamMask & (System.Numerics.BigInteger.One << i)) != 0 && IsFgsStackBufferedValueType(resolvedParameters[i], fields))
                {
                    fgsPointerParamMask |= System.Numerics.BigInteger.One << i;
                }
            }
        }

        var trimmedTrailingPlaceholders = false;
        if (isConcreteDelegate && !extractedFgsReturn)
        {
            var expectedArity = UserArgumentCount(delegateType)
                ?? signatures?.InvokeArity(delegateType)
                ?? (!resolvedParameters.IsDefault && resolvedParameters.Length > 0 ? resolvedParameters.Length : null);
            if (expectedArity is { } arity
                && arguments.Length > arity
                && arguments.Skip(arity).All(a => a is SemanticExpression.Unknown))
            {
                arguments = arguments[..arity];
                trimmedTrailingPlaceholders = true;
            }
        }

        var effectiveReceiver = receiver;
        var upgradedReceiverCast = false;
        if (isConcreteDelegate
            && TypeKeyOf(receiver) is { Namespace: "System", Name: "Delegate" or "MulticastDelegate" })
        {
            effectiveReceiver = new SemanticExpression.Unary(
                "cast",
                receiver,
                new TypeConstraint.ManagedReference(delegateType, invoke.Evidence),
                invoke.Evidence);
            upgradedReceiverCast = true;
        }

        var needsParameters = invoke.ParameterTypes.IsDefault && arguments.Length > 0;
        if (!needsReturn && !needsMethod && !needsParameters && !extractedFgsReturn && !trimmedTrailingPlaceholders && !upgradedReceiverCast)
        {
            return null;
        }

        var returnType = needsReturn ? declaredReturn! : invoke.Type;
        var methodKey = needsMethod ? new MethodKey(delegateType, "Invoke") : invoke.Method;
        var parameterTypes = invoke.ParameterTypes;
        if (needsParameters || extractedFgsReturn || trimmedTrailingPlaceholders)
        {
            if (resolvedParameters.Length != arguments.Length)
            {
                resolvedParameters = WellKnownDelegateParameters(delegateType, fields, invoke.Evidence);
            }

            if (resolvedParameters.Length == arguments.Length)
            {
                parameterTypes = resolvedParameters;
            }
        }

        if (ReferenceEquals(returnType, invoke.Type)
            && methodKey == invoke.Method
            && parameterTypes == invoke.ParameterTypes
            && !extractedFgsReturn
            && !trimmedTrailingPlaceholders
            && !upgradedReceiverCast)
        {
            return null;
        }

        return invoke with
        {
            Method = methodKey,
            Receiver = effectiveReceiver,
            Type = returnType,
            Arguments = arguments,
            ParameterTypes = parameterTypes,
            StructureReturn = structureReturn,
            IsFullySharedCallee = isFullySharedCallee,
            SharedGenericPointerParamBits = fgsPointerParamMask
        };
    }

    /// <summary>
    /// Unity 6000.6 新增的 7 个外联委托分派助手（<c>il2cpp_codegen_delegate_invoke_*</c>）：
    /// 统一签名 <c>(Il2CppMethodPointer methodPtr, const MethodInfo* method, RuntimeDelegate* thisPtr, void** args, void* result)</c>。
    /// 当 <c>thisPtr</c> 具已知委托类型时，直接折叠为 <c>delegate.Invoke(args...)</c>（<c>closed_static</c> 且非委托接收者由 MethodInfoCallFolding 处理）。
    /// </summary>
    private static SemanticExpression.Call? TryFoldDelegateInvokeHelper(
        SemanticExpression.RuntimeIntrinsic helper,
        SemanticMethod method,
        SemanticBlock block,
        int statementIndex,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IDelegateSignatureLookup? signatures,
        IInstanceFieldLookup? fields,
        IReadOnlyDictionary<int, TypeKey> byParameter)
    {
        if (helper.Arguments.Length < 4)
        {
            return null;
        }

        var abiDesc = TargetAbiDescriptor.For(method.Abi);
        var gprArgs = abiDesc.CallArgumentRegisters
            .Where(r => abiDesc.IsGeneralPurposeRegister(r))
            .ToArray();
        SemanticExpression receiver;
        SemanticExpression argsPtr;
        SemanticExpression? resultPtr = null;
        if (!helper.ArgumentRegisters.IsDefault
            && helper.ArgumentRegisters.Length == helper.Arguments.Length
            && gprArgs.Length >= 4
            && helper.ArgumentRegisters.IndexOf(gprArgs[2]) is var rIdx and >= 0
            && helper.ArgumentRegisters.IndexOf(gprArgs[3]) is var aIdx and >= 0)
        {
            receiver = helper.Arguments[rIdx];
            argsPtr = helper.Arguments[aIdx];
            if (gprArgs.Length >= 5 && helper.ArgumentRegisters.IndexOf(gprArgs[4]) is var retIdx and >= 0)
            {
                resultPtr = helper.Arguments[retIdx];
            }
        }
        else if (!helper.ArgumentRegisters.IsDefault
            && helper.ArgumentRegisters.Length == helper.Arguments.Length
            && helper.ArgumentRegisters.IndexOf("x2") is var xrIdx and >= 0
            && helper.ArgumentRegisters.IndexOf("x3") is var xaIdx and >= 0)
        {
            receiver = helper.Arguments[xrIdx];
            argsPtr = helper.Arguments[xaIdx];
            if (helper.ArgumentRegisters.IndexOf("x4") is var xretIdx and >= 0)
            {
                resultPtr = helper.Arguments[xretIdx];
            }
        }
        else
        {
            receiver = helper.Arguments[2];
            argsPtr = helper.Arguments[3];
            resultPtr = helper.Arguments.Length >= 5 ? helper.Arguments[4] : null;
        }

        var delegateType = ResolveDelegateReceiverType(receiver, definitions, byParameter);
        if (delegateType is not { } knownDelegate)
        {
            return null;
        }

        var resolvedParams = signatures?.InvokeParameterTypes(knownDelegate) ?? [];
        if (resolvedParams.IsDefaultOrEmpty)
        {
            resolvedParams = WellKnownDelegateParameters(knownDelegate, fields, helper.Evidence);
        }

        var expectedArity = signatures?.InvokeArity(knownDelegate)
            ?? (resolvedParams.IsDefault ? (int?)null : resolvedParams.Length);

        var pointerSize = SemanticLayoutHelper.ResolvePointerSize(method, fields);
        var userArgs = CollectDelegateHelperArgs(method, block, statementIndex, argsPtr, expectedArity, definitions, pointerSize);
        if (expectedArity is { } expected && userArgs.Length != expected)
        {
            if (expected == 0)
            {
                userArgs = [];
            }
            else if (userArgs.Length > expected)
            {
                userArgs = userArgs[..expected];
            }
            else
            {
                return null;
            }
        }

        var coreLib = SemanticLayoutHelper.CoreLibAssembly(method, fields);
        var declaredReturn = WellKnownDelegateReturn(knownDelegate, fields, coreLib, helper.Evidence)
            ?? signatures?.InvokeReturnType(knownDelegate);
        var returnType = declaredReturn ?? helper.Type;
        var paramTypes = !resolvedParams.IsDefault && resolvedParams.Length == userArgs.Length
            ? resolvedParams
            : default;
        if (resultPtr is not null && SemanticConstants.TryInt64(SemanticDefinitions.Deref(resultPtr, definitions), out var retConst) && retConst == 0)
        {
            resultPtr = null;
        }

        return new SemanticExpression.Call(
            new MethodKey(knownDelegate, "Invoke"),
            "Invoke",
            receiver,
            userArgs,
            CallDispatch.Delegate,
            returnType,
            helper.Evidence,
            paramTypes)
        {
            StructureReturn = resultPtr
        };
    }

    private static ImmutableArray<SemanticExpression> CollectDelegateHelperArgs(
        SemanticMethod method,
        SemanticBlock callBlock,
        int callStatementIndex,
        SemanticExpression argsPtr,
        int? expectedArity,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        int pointerSize)
    {
        var deref = SemanticDefinitions.Deref(argsPtr, definitions);
        if (SemanticConstants.TryInt64(deref, out var constAddr) && constAddr == 0)
        {
            return [];
        }

        var stride = pointerSize > 0 ? pointerSize : 8;
        // 若 argsPtr 指向栈槽数组（void* args[]），按当前基本块调用点之前的写（或唯一到达前驱）收集写入该基址的实参，
        // 避免跨无关调用点复用同一局部时把方法内后续块的值误写进当前调用点。
        var baseLocalId = argsPtr is SemanticExpression.Local l ? l.Id : (deref is SemanticExpression.Local dl ? dl.Id : -1);
        if (baseLocalId >= 0)
        {
            var slots = new Dictionary<int, SemanticExpression>();
            void ScanStatements(IEnumerable<SemanticStatement> stmts)
            {
                foreach (var stmt in stmts)
                {
                    if (stmt is not SemanticStatement.StoreIntrinsic { Name: "store.unknown", Arguments: [var val, var dest, .. var rest] })
                    {
                        continue;
                    }

                    long offset = 0;
                    if (rest.Length == 1 && SemanticConstants.TryInt64(rest[0], out var offConst))
                    {
                        offset = offConst;
                    }
                    else if (rest.Length > 0)
                    {
                        continue;
                    }

                    var matchesBase = dest is SemanticExpression.Local destLocal && destLocal.Id == baseLocalId;
                    if (!matchesBase
                        && dest is SemanticExpression.Binary { Operator: "+" or "add", Left: SemanticExpression.Local addBase, Right: var addOff }
                        && addBase.Id == baseLocalId
                        && SemanticConstants.TryInt64(addOff, out var addConst))
                    {
                        matchesBase = true;
                        offset += addConst;
                    }

                    if (matchesBase && offset >= 0 && offset % stride == 0)
                    {
                        slots[(int)(offset / stride)] = val;
                    }
                }
            }

            ScanStatements(callBlock.Statements.Take(callStatementIndex));
            if (slots.Count == 0)
            {
                // 仅沿逆向支配/前驱链回溯（最多跳过非自身调用块），不跨无关同级分支或后续块污染。
                var preds = SemanticFlow.Predecessors(method);
                var visited = new HashSet<int> { callBlock.Id };
                var queue = new Queue<int>();
                if (preds.TryGetValue(callBlock.Id, out var directPreds))
                {
                    foreach (var p in directPreds)
                    {
                        if (visited.Add(p))
                        {
                            queue.Enqueue(p);
                        }
                    }
                }

                var blocksById = method.Blocks.ToDictionary(b => b.Id);
                var orderedPreds = new List<SemanticBlock>();
                while (queue.Count > 0)
                {
                    var pid = queue.Dequeue();
                    if (!blocksById.TryGetValue(pid, out var pb))
                    {
                        continue;
                    }

                    orderedPreds.Add(pb);
                    if (preds.TryGetValue(pid, out var up))
                    {
                        foreach (var u in up)
                        {
                            if (visited.Add(u))
                            {
                                queue.Enqueue(u);
                            }
                        }
                    }
                }

                // 若前驱中只有一个块向 baseLocalId 写入槽数组，才安全采用其写入；多块并发写入同一局部则存在歧义，不合并。
                var writerBlocks = new List<SemanticBlock>();
                foreach (var pb in orderedPreds)
                {
                    var probe = new Dictionary<int, SemanticExpression>();
                    var saved = slots;
                    slots = probe;
                    ScanStatements(pb.Statements);
                    slots = saved;
                    if (probe.Count > 0)
                    {
                        writerBlocks.Add(pb);
                    }
                }

                if (writerBlocks.Count == 1)
                {
                    ScanStatements(writerBlocks[0].Statements);
                }
            }

            if (slots.Count > 0)
            {
                var max = slots.Keys.Max();
                var builder = ImmutableArray.CreateBuilder<SemanticExpression>(max + 1);
                var contiguous = true;
                for (var i = 0; i <= max; i++)
                {
                    if (!slots.TryGetValue(i, out var item))
                    {
                        contiguous = false;
                        break;
                    }

                    builder.Add(item);
                }

                if (contiguous)
                {
                    return builder.ToImmutable();
                }
            }
        }

        return expectedArity == 1 ? [argsPtr] : [];
    }

    private static SemanticExpression.Call? TryFold(
        SemanticExpression.RuntimeIntrinsic call,
        SemanticMethod method,
        SemanticBlock block,
        int statementIndex,
        IReadOnlySet<int> reachable,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, List<SemanticExpression>> allDefinitions,
        IReadOnlyDictionary<int, List<SemanticExpression>> registerDefinitions,
        DelegateInvokeFacts layout,
        IDelegateSignatureLookup? signatures,
        IInstanceFieldLookup? fields,
        IReadOnlyDictionary<int, TypeKey> byParameter,
        ref OutgoingArea? outgoing)
    {
        // blr invoke_impl(invoke_impl_this, userArgs…, method)
        // 目标寄存器常是 x8，lowering 必须把它从 sret 规则里豁免；即便目标仍
        // 没进实参表，invoke_impl_this + method 两格已经能定这次是委托 Invoke。
        if (call.Arguments.Length < 2)
        {
            return null;
        }

        var trace = Environment.GetEnvironmentVariable("IL2CPP_TRACE_DELEGATE") == "1";
        if (trace)
        {
            Console.Error.WriteLine(
                $"[delegate] examine block={block.Id} idx={statementIndex}/{block.Statements.Length} "
                + $"args=[{string.Join(",", call.Arguments.Select(a => a is SemanticExpression.Local l ? l.Id.ToString() : a.GetType().Name))}]");
        }

        SemanticExpression? receiver = null;
        var seen = new HashSet<long>();
        var methodRegisterIndex = -1;
        var user = ImmutableArray.CreateBuilder<SemanticExpression>();
        // 降层记下的各实参寄存器（与 call.Arguments 一一对应）：形参类型已知时按 AAPCS64 逐个形参取，见 BindByRegisters。
        var userByRegister = new Dictionary<string, SemanticExpression>(StringComparer.Ordinal);
        var registers = !call.ArgumentRegisters.IsDefault && call.ArgumentRegisters.Length == call.Arguments.Length
            ? call.ArgumentRegisters
            : default;
        var argumentIndex = -1;
        // 按定义式代进实参的访存（字段、元素、load.*）→ 装着它的局部，见 RelocalizeReads。
        var readHolders = new Dictionary<SemanticExpression, SemanticExpression.Local>(ReferenceEqualityComparer.Instance);
        foreach (var argument in call.Arguments)
        {
            argumentIndex++;
            var reached = SemanticDefinitions.Reaching(
                argument,
                method,
                block,
                statementIndex,
                reachable);
            var resolved = SemanticDefinitions.Deref(reached, definitions);
            var matched = TryDelegateFieldOffset(resolved, layout, definitions, out var offset, out var from)
                || TryMergedDelegateFieldOffset(resolved, layout, definitions, allDefinitions, out offset, out from);
            if (trace)
            {
                Console.Error.WriteLine(
                    $"[delegate] arg {resolved} matched={(matched ? offset.ToString() : "no")} "
                    + $"layout(invThis={layout.InvokeImplThis} method={layout.Method} invImpl={layout.InvokeImpl} mPtr={layout.MethodPtr})");
                if (argument is SemanticExpression.Local dbgLocal)
                {
                    if (!ReferenceEquals(reached, argument))
                    {
                        Console.Error.WriteLine($"[delegate]   local {dbgLocal.Id} reached {reached}");
                    }
                    else
                    {
                        Console.Error.WriteLine(
                            $"[delegate]   local {dbgLocal.Id} NOT reached; inDefs={definitions.ContainsKey(dbgLocal.Id)}");
                        foreach (var dbgBlock in method.Blocks)
                        {
                            for (var dbgIndex = 0; dbgIndex < dbgBlock.Statements.Length; dbgIndex++)
                            {
                                if (dbgBlock.Statements[dbgIndex] is SemanticStatement.Assign
                                    {
                                        Target: SemanticExpression.Local dbgTarget
                                    } dbgAssign
                                    && dbgTarget.Id == dbgLocal.Id)
                                {
                                    var dbgDetail = dbgAssign.Value switch
                                    {
                                        SemanticExpression.RuntimeIntrinsic dbgIntrinsic =>
                                            $"intrinsic:{dbgIntrinsic.Name} args={dbgIntrinsic.Arguments.Length}"
                                            + (dbgIntrinsic.Arguments.Length >= 2
                                                && SmallConstant(dbgIntrinsic.Arguments[1]) is { } dbgConst
                                                    ? $" c1={dbgConst}"
                                                    : string.Empty)
                                            + (dbgIntrinsic.Name == "load.compound_part"
                                                && dbgIntrinsic.Arguments.Length >= 1
                                                && SemanticDefinitions.Deref(dbgIntrinsic.Arguments[0], definitions) is { } dbgToken
                                                    ? $" a0={DescribeShape(dbgToken, definitions)}"
                                                    : string.Empty),
                                        SemanticExpression.Local dbgInner => $"local:{dbgInner.Id}",
                                        SemanticExpression.Field dbgField => $"field:{dbgField.Key.Name}",
                                        var dbgOther => dbgOther.GetType().Name
                                    };
                                    Console.Error.WriteLine(
                                        $"[delegate]   def in block {dbgBlock.Id}[{dbgIndex}] {dbgDetail}");
                                    if (dbgAssign.Value is SemanticExpression.RuntimeIntrinsic { Name: "load.compound_part" } dbgPart
                                        && dbgPart.Arguments.Length >= 1
                                        && SemanticDefinitions.Deref(dbgPart.Arguments[0], definitions)
                                            is SemanticExpression.RuntimeIntrinsic { Name: "load.compound" } dbgCompound
                                        && dbgCompound.Arguments.Length >= 1
                                        && SemanticDefinitions.Deref(dbgCompound.Arguments[0], definitions)
                                            is SemanticExpression.Local dbgBaseLocal)
                                    {
                                        if (allDefinitions.TryGetValue(dbgBaseLocal.Id, out var dbgBaseDefs))
                                        {
                                            foreach (var dbgBaseDef in dbgBaseDefs)
                                            {
                                                Console.Error.WriteLine(
                                                    $"[delegate]     base {dbgBaseLocal.Id} := {DescribeShape(dbgBaseDef, definitions)}");
                                            }
                                        }
                                        else
                                        {
                                            Console.Error.WriteLine($"[delegate]     base {dbgBaseLocal.Id} := (无定义)");
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }

            if (matched)
            {
                if (receiver is null)
                {
                    receiver = from;
                }
                else if (!SameDelegate(receiver, from, definitions)
                    && !SameDelegate(
                        SemanticDefinitions.Reaching(receiver, method, block, statementIndex, reachable),
                        SemanticDefinitions.Reaching(from, method, block, statementIndex, reachable),
                        definitions))
                {
                    return null;
                }

                seen.Add(offset);
                if (offset == layout.Method
                    && !registers.IsDefault
                    && TryGeneralRegisterIndex(registers[argumentIndex], out var mRegIdx))
                {
                    methodRegisterIndex = mRegIdx;
                }

                continue;
            }

            // 定义里有调用或分配（`x0 = object_new(T)` 之后还往 x0 写了字段）：内联会复制出第二次调用，
            // 原来那次和它的字段写都脱离了实参。定义里引用到多定义局部（如循环内被覆盖的寄存器 φ）时，
            // 把循环前算好的 callee-saved 局部内联到循环体内的调用点也会读到错误版本并保活死 φ。实参仍用原来的局部。
            var userValue = !ReferenceEquals(resolved, argument)
                && (HasSideEffects(resolved)
                    || ReferencesMultiAssignedLocal(resolved, allDefinitions, registerDefinitions))
                ? argument
                : resolved;
            if (!ReferenceEquals(userValue, argument)
                && ReadsMemory(userValue)
                && HoldingLocal(argument, reached, definitions) is { } holder)
            {
                readHolders.TryAdd(userValue, holder);
            }

            user.Add(userValue);
            if (!registers.IsDefault)
            {
                userByRegister.TryAdd(registers[argumentIndex], userValue);
            }
        }

        var hasCode = layout.InvokeImplThis is { } invokeThis && seen.Contains(invokeThis)
            || layout.MethodPtr is { } methodPtr && seen.Contains(methodPtr);
        // AAPCS64 只有 x0..x7 八个整数参数寄存器：x0 是 method_code、用户实参把 x1..x7 装满（或 NGRN==7 时 9–16B 结构体溢出留空 x7）时，
        // 最后那个 delegate->method 走栈，寄存器里看不到它。
        var methodOnStack = !registers.IsDefault
            && (registers.Any(register => register is "x7" or "w7")
                || (registers.Any(register => register is "x6" or "w6") && user.Count >= 6));
        if (receiver is null
            || !hasCode
            || !seen.Contains(layout.Method) && !methodOnStack
            || (!seen.Contains(layout.InvokeImpl)
                && !LooksLikeDelegateReceiver(receiver, definitions)))
        {
            if (trace)
            {
                Console.Error.WriteLine(
                    $"[delegate] bail receiver={(receiver is null ? "null" : receiver.ToString())} "
                    + $"hasCode={hasCode} seen=[{string.Join(",", seen)}] method={layout.Method}");
            }

            return null;
        }

        var reachedReceiver = SemanticDefinitions.Reaching(receiver, method, block, statementIndex, reachable);
        var typed = ResolveDelegateReceiverType(receiver, definitions, byParameter)
            ?? (!ReferenceEquals(reachedReceiver, receiver) ? ResolveDelegateReceiverType(reachedReceiver, definitions, byParameter) : null);
        if (typed is { Namespace: "System", Name: "Delegate" or "MulticastDelegate" }
            && !ReferenceEquals(reachedReceiver, receiver)
            && ResolveDelegateReceiverType(reachedReceiver, definitions, byParameter) is { } refinedDelegate
            && refinedDelegate is not { Namespace: "System", Name: "Delegate" or "MulticastDelegate" })
        {
            typed = refinedDelegate;
        }
        var userArguments = TrimToDelegateArity(user.ToImmutable(), receiver, definitions, typed);
        // 自定义委托的形参个数在 metadata 的 Invoke 上（LeanTween 的 EaseTypeDelegate 没有形参）：多出来的是上一次调用留在
        // v0–v2 里的残值（`easeMethod(position, position.y, position.z)`）。常见委托名的表认不出它。
        if (typed is { } declared
            && signatures?.InvokeArity(declared) is { } arity
            && userArguments.Length > arity)
        {
            userArguments = userArguments[..arity];
        }

        // 形参类型只在委托类型的 Invoke 上。有了它就按 AAPCS64 逐个形参取（寄存器、栈上的出参区），与按位置收到几个实参无关：
        // 寄存器放不下的形参在栈上，按位置收集的个数本来就比形参少（cd MMScaleShakeEvent 的 28 个形参只有 15 个在寄存器里）。
        // 绑不上时才按位置——个数对不上就不贴类型，那会把实参逐个错位定型。
        var parameterTypes = typed is { } declaring
            ? signatures?.InvokeParameterTypes(declaring) ?? []
            : [];
        if (parameterTypes.Length == 0 && typed is { } wellKnown)
        {
            parameterTypes = WellKnownDelegateParameters(wellKnown, fields, call.Evidence);
        }

        var localOutgoing = outgoing;
        IReadOnlyDictionary<long, OutgoingCell>? ResolveOutgoing()
        {
            var frameCells = OutgoingArea.CellsBefore(method, block, statementIndex, ref localOutgoing, out _);
            var moved = StackArgumentBinding.MovedStackPointerCells(
                block,
                statementIndex,
                localOutgoing?.Definitions ?? definitions,
                localOutgoing?.BodySp);
            return moved is { Count: > 0 } ? moved : frameCells;
        }

        var coreLib = SemanticLayoutHelper.CoreLibAssembly(method, fields);
        var pointerSize = SemanticLayoutHelper.ResolvePointerSize(method, fields);
        var declaredReturn = typed is { } returning
            ? WellKnownDelegateReturn(returning, fields, coreLib, call.Evidence) ?? signatures?.InvokeReturnType(returning)
            : null;
        SemanticExpression? fgsStructureReturn = null;
        var isFullySharedDelegate = false;
        System.Numerics.BigInteger fgsPointerParamMask = 0;

        // Unity 6000.4 (md39) 等默认开启 Full Generic Sharing 时，泛型委托（Func<T, TResult> / Action<T> / Predicate<T> 等）
        // 的 invoke_impl 走 FGS 约定：开放 T 值类型参数按 void* 栈指针在 GPR 传入，开放返回值通过末尾紧邻 delegate->method
        // 之前的隐藏 il2cppRetVal 栈指针返回。必须先于常规 AAPCS64 绑定识别，避免丢弃 il2cppRetVal 或把浮点/值槽错位。
        if (typed is { IsConstructed: true } genericDelegate
            && !registers.IsDefault
            && TryBindFullySharedGenericDelegate(
                genericDelegate,
                parameterTypes,
                declaredReturn,
                userByRegister,
                methodRegisterIndex,
                methodOnStack,
                fields,
                definitions,
                registerDefinitions,
                call.Evidence,
                out var fgsArgs,
                out fgsStructureReturn,
                out fgsPointerParamMask))
        {
            userArguments = fgsArgs;
            isFullySharedDelegate = true;
        }
        else if (parameterTypes.Length > 0
            && !registers.IsDefault
            && BindByRegisters(call, userByRegister, parameterTypes, fields, definitions, registerDefinitions, pointerSize, ResolveOutgoing) is { } bound)
        {
            userArguments = bound;
        }
        else if (parameterTypes.Length > 0
            && !registers.IsDefault
            && HasMixedRegisterClasses(parameterTypes, fields))
        {
            // 已知委托签名混合了浮点/HFA/多寄存器与通用寄存器形参、但按寄存器精确绑定失败时，
            // 绝不能退回按 [GPR..., SIMD...] 原始位置顺序硬塞（会静默错位实参，如 Action<float, Matrix4x4>）。
            outgoing = localOutgoing;
            return null;
        }
        else if (parameterTypes.Length != userArguments.Length && typed is { } constructed)
        {
            parameterTypes = WellKnownDelegateParameters(constructed, fields, call.Evidence);
        }

        outgoing = localOutgoing;

        userArguments = RelocalizeReads(userArguments, readHolders);
        var effectiveReceiver = receiver;
        if (typed is { } concreteDelegate
            && concreteDelegate is not { Namespace: "System", Name: "Delegate" or "MulticastDelegate" }
            && TypeKeyOf(receiver) is { Namespace: "System", Name: "Delegate" or "MulticastDelegate" })
        {
            effectiveReceiver = new SemanticExpression.Unary(
                "cast",
                receiver,
                new TypeConstraint.ManagedReference(concreteDelegate, call.Evidence),
                call.Evidence);
        }

        return new SemanticExpression.Call(
            typed is { } type ? new MethodKey(type, "Invoke") : null,
            "Invoke",
            effectiveReceiver,
            userArguments,
            CallDispatch.Delegate,
            declaredReturn is not null && ShouldAdoptDeclaredReturn(call.Type, declaredReturn)
                ? declaredReturn
                : call.Type,
            call.Evidence,
            parameterTypes.Length == userArguments.Length ? parameterTypes : default,
            StructureReturn: fgsStructureReturn ?? call.StructureReturn)
        {
            IsFullySharedCallee = isFullySharedDelegate,
            SharedGenericPointerParamBits = fgsPointerParamMask
        };
    }

    private static bool TryGeneralRegisterIndex(string register, out int index)
    {
        index = -1;
        if (register.Length >= 2 && (register[0] is 'x' or 'w') && int.TryParse(register[1..], out var parsed) && parsed is >= 0 and <= 7)
        {
            index = parsed;
            return true;
        }

        return false;
    }

    /// <summary>
    /// 识别 Unity 2022+/6000.4 (md39) 完整泛型共享（FGS）泛型委托调用（如 <c>Func&lt;int, int&gt;.Invoke</c> / <c>Action&lt;Vector3&gt;.Invoke</c>）：
    /// <list type="bullet">
    /// <item>若开放返回类型随泛型形参变化（如 <c>Func&lt;..., TResult&gt;</c>），且 <c>delegate-&gt;method</c> 比常规 GPR 槽多偏 +1，
    /// 紧邻它前面的额外 GPR 是帧栈指针，则该 GPR 必为隐藏 <c>il2cppRetVal</c>。</item>
    /// <item>若无 <c>il2cppRetVal</c>（如 <c>Action&lt;int&gt;</c> / <c>Predicate&lt;int&gt;</c>），但某个开放 <c>T</c> 的非引用值类型形参
    /// 在对应 GPR 上收到的是帧栈指针（常规 AAPCS64 绝不会把 <c>sp+off</c> 当 <c>int</c>/<c>float</c>/<c>Vector3</c> 塞进 GPR），同样按 FGS 绑定。</item>
    /// </list>
    /// </summary>
    private static bool TryBindFullySharedGenericDelegate(
        TypeKey delegateType,
        ImmutableArray<TypeConstraint> parameterTypes,
        TypeConstraint? declaredReturn,
        IReadOnlyDictionary<string, SemanticExpression> userByRegister,
        int methodRegisterIndex,
        bool methodOnStack,
        IInstanceFieldLookup? fields,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, List<SemanticExpression>> registerDefinitions,
        EvidenceSet evidence,
        out ImmutableArray<SemanticExpression> boundArguments,
        out SemanticExpression? structureReturn,
        out System.Numerics.BigInteger pointerParamMask)
    {
        boundArguments = default;
        structureReturn = null;
        pointerParamMask = 0;

        if (!IsKnownOrGenericDelegateOpenLayout(delegateType, parameterTypes.Length, fields, out var openParamMask, out var openReturnVaries))
        {
            return false;
        }

        // 在 FGS 委托调用约定里：x0 = target，每个用户参数若为开放 T（位在 openParamMask）则占 1 个 GPR（void*）；
        // 其余固定类型参数按正常 AAPCS64 分配。常见 BCL 泛型委托（Func/Action/Predicate/Comparison/Converter）全部形参均为开放 T。
        var gprSlots = new int[parameterTypes.Length];
        var simdCounts = new int[parameterTypes.Length];
        var nextGpr = 1;
        var nextSimd = 0;
        var abi = fields as IAbiLayoutClassifier;
        for (var i = 0; i < parameterTypes.Length; i++)
        {
            if ((openParamMask & (System.Numerics.BigInteger.One << i)) != 0)
            {
                if (nextGpr >= 8)
                {
                    return false;
                }

                gprSlots[i] = nextGpr++;
                if (IsFgsStackBufferedValueType(parameterTypes[i], fields))
                {
                    pointerParamMask |= System.Numerics.BigInteger.One << i;
                }
            }
            else if (abi is not null)
            {
                var pAbi = abi.ClassifyParameter(parameterTypes[i]);
                if (pAbi.Kind is Disassembly.Aapcs64TypeKind.Float16 or Disassembly.Aapcs64TypeKind.Float32 or Disassembly.Aapcs64TypeKind.Float64
                    || pAbi.IsHomogeneousAggregate)
                {
                    var count = pAbi.IsHomogeneousAggregate ? pAbi.HomogeneousElementCount : 1;
                    if (nextSimd + count > 8)
                    {
                        return false;
                    }

                    gprSlots[i] = -(1 + nextSimd);
                    simdCounts[i] = count;
                    nextSimd += count;
                }
                else
                {
                    var count = pAbi.Kind == Disassembly.Aapcs64TypeKind.Aggregate && pAbi.Size is > 8 and <= 16 ? 2 : 1;
                    if (nextGpr + count > 8)
                    {
                        return false;
                    }

                    gprSlots[i] = nextGpr;
                    nextGpr += count;
                }
            }
            else
            {
                if (nextGpr >= 8)
                {
                    return false;
                }

                gprSlots[i] = nextGpr++;
            }
        }

        var hasNonVoidOpenReturn = openReturnVaries
            && declaredReturn is not null
            && declaredReturn is not TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Void" } }
            && declaredReturn is not TypeConstraint.ManagedByRef;

        // 1) 检查是否存在隐藏 il2cppRetVal：位于 x{nextGpr}，紧接着 delegate->method 在 x{nextGpr + 1}（或溢出上栈）。
        var hasSharedReturnBuffer = false;
        if (hasNonVoidOpenReturn
            && nextGpr < 8
            && (methodRegisterIndex == nextGpr + 1 || (nextGpr == 7 && methodOnStack))
            && TryGetGeneralRegister(userByRegister, nextGpr, out var retExpr)
            && IsFrameAddressCandidate(retExpr, definitions))
        {
            hasSharedReturnBuffer = true;
            structureReturn = retExpr;
        }

        // 2) 检查是否存在按帧指针传入的值类型 FGS 参数（排除 >16B 常规按指针传副本的大结构体）。
        var hasBufferedValueParam = false;
        var builder = ImmutableArray.CreateBuilder<SemanticExpression>(parameterTypes.Length);
        for (var i = 0; i < parameterTypes.Length; i++)
        {
            if (gprSlots[i] < 0)
            {
                var simdIdx = -gprSlots[i] - 1;
                var simdCount = Math.Max(1, simdCounts[i]);
                if (simdCount == 1)
                {
                    if (!userByRegister.TryGetValue($"v{simdIdx}", out var simdExpr))
                    {
                        return false;
                    }

                    builder.Add(simdExpr);
                    continue;
                }

                var simdValues = new List<SemanticExpression>(simdCount);
                for (var lane = 0; lane < simdCount; lane++)
                {
                    if (!userByRegister.TryGetValue($"v{simdIdx + lane}", out var laneExpr))
                    {
                        return false;
                    }

                    simdValues.Add(laneExpr);
                }

                if (abi is not null)
                {
                    var singleLane = VirtualDispatchFolding.IsSingleLaneRegister(simdValues[0], definitions, registerDefinitions);
                    if (!singleLane && HfaValuePacking.IsPackedValue(simdValues[0], parameterTypes[i], abi))
                    {
                        builder.Add(
                            HfaValuePacking.TryInsertScalarLanes(simdValues[0], simdValues, parameterTypes[i], abi, evidence)
                            ?? simdValues[0]);
                        continue;
                    }

                    if (HfaValuePacking.TryPackRegisterLanes(simdValues, parameterTypes[i], abi, evidence) is { } packedHfa)
                    {
                        builder.Add(packedHfa);
                        continue;
                    }

                    if (singleLane
                        && HfaValuePacking.HomogeneousCount(parameterTypes[i], abi) == simdValues.Count
                        && simdValues.All(v => v is not SemanticExpression.Unknown))
                    {
                        var elem = HfaValuePacking.ElementType(parameterTypes[i], abi, evidence);
                        var parts = simdValues.Select(v => HfaValuePacking.ReplacePlaceholder(v, elem, evidence)).ToImmutableArray();
                        if (HfaValuePacking.Create(parameterTypes[i], parts, evidence) is { } createdHfa)
                        {
                            builder.Add(createdHfa);
                            continue;
                        }
                    }
                }

                return false;
            }

            if (!TryGetGeneralRegister(userByRegister, gprSlots[i], out var gprExpr))
            {
                return false;
            }

            if ((pointerParamMask & (System.Numerics.BigInteger.One << i)) != 0
                && !IsLargeNonHfaStruct(parameterTypes[i], fields)
                && IsFrameAddressCandidate(gprExpr, definitions))
            {
                hasBufferedValueParam = true;
            }

            builder.Add(gprExpr);
        }

        if (!hasSharedReturnBuffer && !hasBufferedValueParam)
        {
            return false;
        }

        boundArguments = builder.MoveToImmutable();
        return true;
    }

    private static bool TryGetGeneralRegister(
        IReadOnlyDictionary<string, SemanticExpression> userByRegister,
        int index,
        out SemanticExpression expression) =>
        userByRegister.TryGetValue($"x{index}", out expression!)
        || userByRegister.TryGetValue($"w{index}", out expression!);

    private static bool IsKnownOrGenericDelegateOpenLayout(
        TypeKey delegateType,
        int parameterCount,
        IInstanceFieldLookup? fields,
        out System.Numerics.BigInteger openParamMask,
        out bool openReturnVaries)
    {
        openParamMask = 0;
        openReturnVaries = false;
        if (!delegateType.IsConstructed)
        {
            return false;
        }

        var stem = PrintedGenericTypeKeys.StripArity(delegateType.Name);
        if (delegateType.Namespace == "System")
        {
            if (stem == "Func" && delegateType.Arguments.Length == parameterCount + 1)
            {
                for (var i = 0; i < parameterCount; i++)
                {
                    openParamMask |= System.Numerics.BigInteger.One << i;
                }

                openReturnVaries = true;
                return true;
            }

            if (stem is "Action" or "Predicate" or "Comparison" or "EventHandler" or "Converter")
            {
                for (var i = 0; i < parameterCount; i++)
                {
                    openParamMask |= System.Numerics.BigInteger.One << i;
                }

                openReturnVaries = stem == "Converter";
                return true;
            }
        }

        // 自定义泛型委托（如 DOGetter<T> / DOSetter<T> / MyTransform<TIn, TOut>）：查开放定义的 Invoke 签名判定开放形参位与开放返回值。
        if (fields is IMethodReturnTypeLookup methodLookup)
        {
            var openInvoke = new MethodKey(delegateType.Definition, "Invoke");
            var openParams = methodLookup.MethodParameterTypesInScope(openInvoke);
            var openRet = methodLookup.MethodReturnTypeInScope(openInvoke);
            if (openParams is { IsDefault: false } openParamArray && openParamArray.Length == parameterCount)
            {
                for (var i = 0; i < parameterCount; i++)
                {
                    if (openParamArray[i] is not TypeConstraint.ManagedByRef
                        && FullySharedGenericAbi.IsOpenSharedReturn(openParamArray[i]))
                    {
                        openParamMask |= System.Numerics.BigInteger.One << i;
                    }
                }
            }

            if (openRet is not null && FullySharedGenericAbi.IsOpenSharedReturn(openRet))
            {
                openReturnVaries = true;
            }

            return openParamMask != 0 || openReturnVaries;
        }

        return false;
    }

    private static bool IsFgsStackBufferedValueType(TypeConstraint type, IInstanceFieldLookup? fields) => type switch
    {
        TypeConstraint.Integer or TypeConstraint.Float or TypeConstraint.Enum => true,
        TypeConstraint.ManagedValue { Type: var vt } => fields?.IsValueType(vt) != false,
        _ => false
    };

    private static bool IsLargeNonHfaStruct(TypeConstraint type, IInstanceFieldLookup? fields) =>
        type is TypeConstraint.ManagedValue { Type: var vt }
        && fields is IAbiLayoutClassifier abi
        && abi.ClassifyParameter(type) is { Kind: Disassembly.Aapcs64TypeKind.Aggregate, IsHomogeneousAggregate: false, Size: > 16 };

    private static bool IsFrameAddressCandidate(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (FrameAddresses.TryFlatten(expression, definitions, null, chaseLoads: false, out var root, out var offset)
            && (IsStackOrFrameRoot(root)
                || (root is SemanticExpression.RuntimeIntrinsic { Name: "Default" } && offset < 0)
                || (root is SemanticExpression.Constant c && offset < 0 && SemanticConstants.TryInt64(c, out var zeroVal) && zeroVal == 0)
                || (root is SemanticExpression.Local rootLocal
                    && definitions.TryGetValue(rootLocal.Id, out var rootDef)
                    && FramePointerAddressFolding.IsLostStackAllocation(rootDef))))
        {
            return true;
        }

        // FGS 动态 alloca 链（`sp' = sp - align16(sizeof(T))` / `Default() - N - ...` / `0 - N - ...`）或隐藏共享返回缓冲 `runtime.shared_return`：
        // 常规常量偏移展平无法穿透动态尺寸，需要沿指针减法/加法链回溯到帧基址、负偏移 Default()/0 或 shared_return。
        var visited = new HashSet<int>();
        var current = expression;
        var sawSubtract = false;
        for (var depth = 0; depth < 24; depth++)
        {
            switch (current)
            {
                case SemanticExpression.RuntimeIntrinsic { Name: "runtime.shared_return" }:
                    return true;
                case SemanticExpression.RuntimeIntrinsic { Name: "Default" } when sawSubtract:
                    return true;
                case SemanticExpression.Constant zeroConst when sawSubtract && SemanticConstants.TryInt64(zeroConst, out var zv) && zv == 0:
                    return true;
                case SemanticExpression.Unary { Operator: "cast" or "zero_extend" or "sign_extend" or "bit_cast" or "address_of" } unary:
                    current = unary.Operand;
                    continue;
                case SemanticExpression.Binary { Operator: "+" or "-" or "ptr.add" } binary:
                    if (binary.Operator == "-")
                    {
                        sawSubtract = true;
                        current = binary.Left;
                        continue;
                    }

                    if (SemanticConstants.TryInt64(binary.Right, out var rightAdd) && rightAdd < 0)
                    {
                        sawSubtract = true;
                    }
                    else if (SemanticConstants.TryInt64(binary.Left, out var leftAdd) && leftAdd < 0)
                    {
                        sawSubtract = true;
                    }

                    if (!SemanticConstants.TryInt64(binary.Left, out _))
                    {
                        current = binary.Left;
                        continue;
                    }

                    current = binary.Right;
                    continue;
                case SemanticExpression.Local local:
                    if (IsStackOrFrameRoot(local))
                    {
                        return true;
                    }

                    if (visited.Add(local.Id) && definitions.TryGetValue(local.Id, out var def))
                    {
                        current = def;
                        continue;
                    }

                    return false;
                default:
                    return IsStackOrFrameRoot(current);
            }
        }

        return false;
    }

    private static bool IsStackOrFrameRoot(SemanticExpression root) =>
        root switch
        {
            SemanticExpression.Local { PreferredName: var name } => name is "sp" or "fp" or "x29" or "rsp" or "rbp" or "esp" or "ebp" or "r11" or "r13"
                || (name is not null && (name.StartsWith("sp#", StringComparison.Ordinal)
                    || name.StartsWith("fp#", StringComparison.Ordinal)
                    || name.StartsWith("rsp#", StringComparison.Ordinal)
                    || name.StartsWith("rbp#", StringComparison.Ordinal)
                    || name.StartsWith("esp#", StringComparison.Ordinal)
                    || name.StartsWith("ebp#", StringComparison.Ordinal))),
            SemanticExpression.Unknown { Reason: var reason } =>
                reason.Contains("sp#0", StringComparison.Ordinal)
                || reason.Contains("x29#0", StringComparison.Ordinal)
                || reason.Contains("rsp#0", StringComparison.Ordinal)
                || reason.Contains("rbp#0", StringComparison.Ordinal)
                || reason.Contains("esp#0", StringComparison.Ordinal)
                || reason.Contains("ebp#0", StringComparison.Ordinal),
            SemanticExpression.RuntimeIntrinsic { Name: "runtime.shared_return" } => true,
            _ => false
        };

    /// <summary>
    /// 委托 <c>Invoke</c> 在降层时只是间接调用（<c>blr</c>），结果类型仅按通用寄存器 <c>x0</c> 猜测（哪怕带上了有符号/无符号痕迹）。
    /// 一旦元数据明确声明了该委托的返回类型（例如 <c>EasingFunction</c> 返回 <c>float</c>、或返回结构体/引用），
    /// 声明返回类型对跨寄存器类（<c>x0</c> 整数猜测 vs <c>v0</c> 浮点/结构体返回）具有绝对权威性，必须覆盖猜测，
    /// 否则后续 <see cref="CallResultClobberFolding"/> 无法从被标成 caller-saved clobber 的 <c>v0</c> 接回真实返回值。
    /// </summary>
    private static bool ShouldAdoptDeclaredReturn(TypeConstraint current, TypeConstraint declared) =>
        IsRegisterWidthGuess(current)
        || current is TypeConstraint.Integer
            && declared is TypeConstraint.Float or TypeConstraint.ManagedValue or TypeConstraint.ManagedReference or TypeConstraint.Enum;

    /// <summary>
    /// 没有类型，或只有降层按结果寄存器宽度给的整数（符号不明）：都不是这次调用返回什么的证据。证据可信度不算数——x0 是 64 位寄存器
    /// 本身就是事实（g2 SlingshotScreen 的 <c>EasingFunction.Function</c> 声明返回 float，结果类型却是带事实证据的 64 位整数，
    /// 声明贴不上，v0 的返回值接不回来，乘进去的成了 <c>default(float)</c>）；声明出来的整数都有符号。
    /// </summary>
    private static bool IsRegisterWidthGuess(TypeConstraint type) =>
        type is TypeConstraint.Unknown or TypeConstraint.Integer { Signedness: Signedness.Unknown };

    /// <summary>
    /// 形参类型已知时按 AAPCS64 逐个形参取寄存器：<c>invoke_impl(target, 形参…, method)</c> 里 target 占 x0，用户形参从 x1 / v0 起各按
    /// 各的类排，最后是隐藏的 method（与 <see cref="VirtualDispatchFolding"/> 按寄存器绑定虚调用实参是同一条规则）。按实参在列表里的位置对，
    /// 会把 <c>(float, object)</c> 排成降层的寄存器顺序 <c>(x1, v0)</c>——LeanTween 的 <c>onUpdateFloatObject(val, onUpdateParam)</c>
    /// 成了 <c>(onUpdateParam, val)</c>；HFA（Vector2 在 v0、v1）按 lane 打成一颗值，占两个 GPR 的结构体按布局拼。
    /// 寄存器放不下的形参在栈上（AAPCS64 NSAA，从调用时的 sp 起）：取调用前写进出参区那个偏移的值（<paramref name="stack"/>，
    /// 与虚调用、直接调用的栈实参同一套）。以前遇到栈上的形参就整个放弃、交回按位置：cd MMScaleShakeEvent.Trigger 把 28 个形参的
    /// 委托 Invoke 写成按「先通用寄存器、后浮点寄存器」排的 15 个实参，类型全错位（MoreMountains 一族 MM*ShakeEvent 编译错误 300 多条）。
    /// 某个形参的寄存器不在实参里、出参区里找不到它，或形参类型说不清时返回 null，交回按位置的旧逻辑。
    /// </summary>
    private static ImmutableArray<SemanticExpression>? BindByRegisters(
        SemanticExpression.RuntimeIntrinsic call,
        IReadOnlyDictionary<string, SemanticExpression> userByRegister,
        ImmutableArray<TypeConstraint> parameterTypes,
        IInstanceFieldLookup? fields,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, List<SemanticExpression>> registerDefinitions,
        int pointerSize,
        Func<IReadOnlyDictionary<long, OutgoingCell>?>? stack = null)
    {
        static ImmutableArray<SemanticExpression>? GiveUp(string why)
        {
            if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_DELEGATE") == "1")
            {
                Console.Error.WriteLine($"[delegate] 按 AAPCS64 绑不上：{why}");
            }

            return null;
        }

        if (fields is not IAbiLayoutClassifier abi
            || parameterTypes.Any(type => type is TypeConstraint.Unknown or TypeConstraint.ManagedReference { Type: null }))
        {
            return GiveUp("形参类型说不清");
        }

        var byRegister = new Dictionary<string, SemanticExpression>(userByRegister, StringComparer.Ordinal);
        if (!call.FloatRegisters.IsDefaultOrEmpty)
        {
            for (var index = 0; index < call.FloatRegisters.Length; index++)
            {
                if (!SemanticExpression.Unknown.IsFloatRegisterHole(call.FloatRegisters[index]))
                {
                    byRegister.TryAdd($"v{index}", call.FloatRegisters[index]);
                }
            }
        }

        Disassembly.Aapcs64CallLayout layout;
        try
        {
            layout = Disassembly.Aapcs64Abi.Instance.Classify(
                new Disassembly.Aapcs64MethodSignature(
                    Disassembly.Aapcs64Type.Void,
                    parameterTypes.Select((type, index) => new Disassembly.Aapcs64Parameter($"p{index}", abi.ClassifyParameter(type))),
                    hasThis: true,
                    hasRuntimeMethod: true));
        }
        catch (ArgumentException)
        {
            return GiveUp("签名分类失败");
        }

        var builder = ImmutableArray.CreateBuilder<SemanticExpression>(parameterTypes.Length);
        var user = 0;
        IReadOnlyDictionary<long, OutgoingCell>? outgoing = null;
        foreach (var parameter in layout.Parameters)
        {
            if (parameter.Parameter.HiddenKind != Disassembly.Aapcs64HiddenArgumentKind.None)
            {
                continue;
            }

            var declared = parameterTypes[user++];
            var location = parameter.Location;
            if (location.Kind is Disassembly.Aapcs64LocationKind.Stack or Disassembly.Aapcs64LocationKind.IndirectStack
                && location.StackOffset is { } stackOffset)
            {
                var slotSize = location.Kind == Disassembly.Aapcs64LocationKind.IndirectStack ? pointerSize : location.Size;
                outgoing ??= stack?.Invoke() ?? new Dictionary<long, OutgoingCell>();
                if (StackArgumentBinding.ValueAt(declared, stackOffset, slotSize, outgoing, fields, abi, call.Evidence) is not { } stacked)
                {
                    return GiveUp($"形参 {user - 1} 在栈上 +{stackOffset}（{slotSize} 字节），出参区里没有（有 {string.Join(",", outgoing.Keys.Order())}）");
                }

                builder.Add(stacked);
                continue;
            }

            if (location.Kind is not (Disassembly.Aapcs64LocationKind.GeneralRegisters
                    or Disassembly.Aapcs64LocationKind.VectorRegisters
                    or Disassembly.Aapcs64LocationKind.IndirectGeneralRegister)
                || location.Registers.IsDefaultOrEmpty)
            {
                return GiveUp($"形参 {user - 1} 在 {location.Kind}");
            }

            var values = new List<SemanticExpression>(location.Registers.Length);
            foreach (var register in location.Registers)
            {
                if (!byRegister.TryGetValue(register, out var value))
                {
                    return GiveUp($"形参 {user - 1} 的 {register} 不在实参里（有 {string.Join(",", byRegister.Keys)}）");
                }

                values.Add(value);
            }

            if (values.Count == 1)
            {
                builder.Add(values[0]);
                continue;
            }

            if (location.Kind == Disassembly.Aapcs64LocationKind.VectorRegisters)
            {
                var singleLane = VirtualDispatchFolding.IsSingleLaneRegister(values[0], definitions, registerDefinitions);
                if (!singleLane && HfaValuePacking.IsPackedValue(values[0], declared, abi))
                {
                    builder.Add(
                        HfaValuePacking.TryInsertScalarLanes(values[0], values, declared, abi, call.Evidence)
                        ?? values[0]);
                    continue;
                }

                if (HfaValuePacking.TryPackRegisterLanes(values, declared, abi, call.Evidence) is { } hfa)
                {
                    builder.Add(hfa);
                    continue;
                }

                // 若首寄存器只承载单条标量通道（其 .Type 被错误标成目标 HFA），直接把各通道按元素打包为 HFA 构造。
                if (singleLane
                    && HfaValuePacking.HomogeneousCount(declared, abi) == values.Count
                    && values.All(v => v is not SemanticExpression.Unknown))
                {
                    var elem = HfaValuePacking.ElementType(declared, abi, call.Evidence);
                    var parts = values.Select(v => HfaValuePacking.ReplacePlaceholder(v, elem, call.Evidence)).ToImmutableArray();
                    if (HfaValuePacking.Create(declared, parts, call.Evidence) is { } created)
                    {
                        builder.Add(created);
                        continue;
                    }
                }
            }

            if (values.Count == 1
                && declared is TypeConstraint.ManagedValue { Type: var valueType }
                && values[0].Type is TypeConstraint.ManagedValue { Type: var carried }
                && TypeKey.SameDefinition(carried, valueType))
            {
                builder.Add(values[0]);
                continue;
            }

            if (values.Count == 2
                && declared is TypeConstraint.ManagedValue managed)
            {
                if (fields is not null
                    && IntegerAggregateArgumentPacking.TryPack(managed, location.Size, values[0], values[1], fields, call.Evidence) is { } packed)
                {
                    builder.Add(packed);
                    continue;
                }

                // 9–16 字节非 HFA 值类型在 AAPCS64 下占两个连续通用寄存器（含子字节打包字段如 2 个 bool + 引用）：
                // 若按字段对齐的整字打包失败，保留双寄存器 lane 链交由后续 RegisterValueConstructionFolding.TryConstructPair 逐位拆回字段，
                // 绝不退回放弃 AAPCS64 绑定而丢弃第二个寄存器实参。
                if (location.Kind == Disassembly.Aapcs64LocationKind.GeneralRegisters)
                {
                    var laneIndexType = new TypeConstraint.Integer(32, Signedness.Signed, call.Evidence);
                    var seed = new SemanticExpression.RuntimeIntrinsic("Default", [], managed, call.Evidence);
                    var withLow = new SemanticExpression.RuntimeIntrinsic(
                        RegisterLanes.Insert,
                        [seed, new SemanticExpression.Constant(0L, laneIndexType, call.Evidence), values[0]],
                        managed,
                        call.Evidence);
                    var withBoth = new SemanticExpression.RuntimeIntrinsic(
                        RegisterLanes.Insert,
                        [withLow, new SemanticExpression.Constant(1L, laneIndexType, call.Evidence), values[1]],
                        managed,
                        call.Evidence);
                    builder.Add(withBoth);
                    continue;
                }
            }

            if (values.Count > 1
                && declared is TypeConstraint.ManagedValue { Type: var multiValueType }
                && values[0].Type is TypeConstraint.ManagedValue { Type: var multiCarried }
                && TypeKey.SameDefinition(multiCarried, multiValueType)
                && values.Skip(1).All(v => v is SemanticExpression.Unknown))
            {
                builder.Add(values[0]);
                continue;
            }

            return GiveUp($"形参 {user - 1} 的 {values.Count} 格拼不出 {SemanticDump.Type(declared)}");
        }

        return builder.Count == parameterTypes.Length ? builder.MoveToImmutable() : null;
    }

    /// <summary>BCL 委托 <c>Invoke</c> 的返回类型：<c>Func&lt;…, TResult&gt;</c> 是最后一个类型实参，Predicate 是 bool，Comparison 是 int，Converter 是第二个实参。</summary>
    private static TypeConstraint? WellKnownDelegateReturn(
        TypeKey delegateType,
        IInstanceFieldLookup? fields,
        string coreLib,
        Evidence.EvidenceSet evidence)
    {
        var arguments = delegateType.Arguments;
        var name = delegateType.Name;
        var tick = name.IndexOf('`');
        var stem = tick >= 0 ? name[..tick] : name;
        // Action 不返回值：x0 里剩的不是结果。留成 Unknown 的话它算一次赋值，下一句 LTO 留在 x0 里的死接收者就显得像个对象（`(bool)OnFailed()`）。
        if (delegateType.Namespace == "System" && stem == "Action")
        {
            return new TypeConstraint.ManagedValue(new TypeKey(coreLib, "System", "Void"), evidence);
        }

        if (arguments.Length == 0)
        {
            return null;
        }

        return (delegateType.Namespace, stem) switch
        {
            ("System", "Func") => ConstraintOf(arguments[^1], fields, evidence),
            ("System", "Predicate") => new TypeConstraint.Integer(1, Signedness.Unsigned, evidence),
            ("System", "Comparison") => new TypeConstraint.Integer(32, Signedness.Signed, evidence),
            ("System", "Converter") when arguments.Length == 2 => ConstraintOf(arguments[1], fields, evidence),
            _ => null
        };
    }

    /// <summary>
    /// 形参自己常常没定型：ABI 只看得出那一格装的是个引用，具体是哪个委托类型不在调用点上。
    /// 但它要是被存进过某个已定型的委托字段，那就是那个类型——同一个值不会既是这个委托又是
    /// 别的。存进两个不同类型的字段时按认不出处理，不猜。
    /// </summary>
    private static Dictionary<int, TypeKey> DelegateTypesByParameter(SemanticMethod method)
    {
        var found = new Dictionary<int, TypeKey>();
        var ambiguous = new HashSet<int>();
        foreach (var declaredParam in method.Parameters)
        {
            if (declaredParam.Type is TypeConstraint.ManagedReference { Type: { } declaredKey }
                && DelegateTypes.IsDelegate(declaredKey)
                && (declaredKey.Arity == 0 || declaredKey.IsConstructed))
            {
                found[declaredParam.Index] = declaredKey;
            }
        }

        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is not SemanticStatement.Assign
                {
                    Target: SemanticExpression.Field
                    {
                        Type: TypeConstraint.ManagedReference { Type: { } key }
                    },
                    Value: SemanticExpression.Parameter parameter
                })
            {
                continue;
            }

            if (found.TryGetValue(parameter.Index, out var existing) && existing != key)
            {
                if (TypeKey.SameDefinition(existing, key))
                {
                    if (!existing.IsConstructed && key.IsConstructed)
                    {
                        found[parameter.Index] = key;
                    }

                    continue;
                }

                ambiguous.Add(parameter.Index);
                continue;
            }

            found[parameter.Index] = key;
        }

        // 同时将局部拷贝或方法内其它已闭合 Delegate.Invoke 调用证出的委托实参编码到负键 (-1 - localId)，
        // 确保内联进来的 C++ 异常 catch/cleanup 外联小函数（funclet）中携带未构造定义（如 Action`1）的同一委托接收者收敛到闭合实例。
        var localAmbiguous = new HashSet<int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local targetLocal,
                    Value: SemanticExpression.Parameter srcParam
                }
                && found.TryGetValue(srcParam.Index, out var paramDelegate)
                && !ambiguous.Contains(srcParam.Index))
            {
                ObserveLocal(targetLocal.Id, paramDelegate);
            }

            foreach (var expr in SemanticExpressionWalk.All(statement))
            {
                if (expr is SemanticExpression.Call
                    {
                        Dispatch: CallDispatch.Delegate,
                        Method: { DeclaringType: { IsConstructed: true } constructedDel },
                        Receiver: { } callRecv
                    })
                {
                    if (callRecv is SemanticExpression.Local recvLoc)
                    {
                        ObserveLocal(recvLoc.Id, constructedDel);
                    }
                    else if (callRecv is SemanticExpression.Parameter recvParam
                        && (!found.TryGetValue(recvParam.Index, out var curP) || (!curP.IsConstructed && TypeKey.SameDefinition(curP, constructedDel))))
                    {
                        found[recvParam.Index] = constructedDel;
                    }
                }
            }
        }

        foreach (var index in ambiguous)
        {
            found.Remove(index);
        }

        foreach (var localKey in localAmbiguous)
        {
            found.Remove(localKey);
        }

        return found;

        void ObserveLocal(int localId, TypeKey candidate)
        {
            var keySlot = -1 - localId;
            if (localAmbiguous.Contains(keySlot))
            {
                return;
            }

            if (found.TryGetValue(keySlot, out var cur) && cur != candidate)
            {
                if (TypeKey.SameDefinition(cur, candidate))
                {
                    if (!cur.IsConstructed && candidate.IsConstructed)
                    {
                        found[keySlot] = candidate;
                    }

                    return;
                }

                localAmbiguous.Add(keySlot);
                return;
            }

            found[keySlot] = candidate;
        }
    }

    private static TypeKey? ResolveDelegateReceiverType(
        SemanticExpression receiver,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, TypeKey> byParameter)
    {
        var deref = SemanticDefinitions.Deref(receiver, definitions);
        var direct = TypeKeyOf(deref) ?? TypeKeyOf(receiver);
        var fromParam = ParameterDelegateType(deref, byParameter)
            ?? ParameterDelegateType(receiver, byParameter);
        if (direct is { } d)
        {
            if ((d.Arity > 0 && !d.IsConstructed)
                && fromParam is { IsConstructed: true } refined
                && TypeKey.SameDefinition(d, refined))
            {
                return refined;
            }

            return d;
        }

        return fromParam;
    }

    private static TypeKey? ParameterDelegateType(
        SemanticExpression receiver,
        IReadOnlyDictionary<int, TypeKey> byParameter) =>
        receiver switch
        {
            SemanticExpression.Parameter parameter when byParameter.TryGetValue(parameter.Index, out var key) => key,
            SemanticExpression.Local local when byParameter.TryGetValue(-1 - local.Id, out var localKey) => localKey,
            _ => null
        };

    /// <summary>
    /// BCL / Unity 的泛型委托，Invoke 的形参就是类型实参本身，不必查 script.json（那里按每个实例化各有一份
    /// <c>Action_Material__bool_$$Invoke</c>，按简单名认不出）：<c>Action&lt;T…&gt;(T…)</c>、<c>Func&lt;T…, R&gt;(T…)</c>、
    /// <c>Predicate&lt;T&gt;(T)</c>、<c>Comparison&lt;T&gt;(T, T)</c>、<c>Converter&lt;TIn, TOut&gt;(TIn)</c>、
    /// <c>EventHandler&lt;T&gt;(object, T)</c>、<c>UnityAction&lt;T…&gt;(T…)</c>。类型实参是基元就给基元约束，
    /// 其余按值类型 / 引用类型区分（查不到当引用）。
    /// </summary>
    private static ImmutableArray<TypeConstraint> WellKnownDelegateParameters(
        TypeKey delegateType,
        IInstanceFieldLookup? fields,
        Evidence.EvidenceSet evidence)
    {
        var arguments = delegateType.Arguments;
        if (arguments.Length == 0)
        {
            return [];
        }

        var name = delegateType.Name;
        var tick = name.IndexOf('`');
        var simple = tick >= 0 ? name[..tick] : name;
        IEnumerable<TypeKey> parameters;
        switch (delegateType.Namespace, simple)
        {
            case ("System", "Action"):
            case ("UnityEngine.Events", "UnityAction"):
                parameters = arguments;
                break;
            case ("System", "Func"):
                parameters = arguments.Take(arguments.Length - 1);
                break;
            case ("System", "Predicate"):
                parameters = arguments;
                break;
            case ("System", "Comparison"):
                parameters = [arguments[0], arguments[0]];
                break;
            case ("System", "Converter"):
                parameters = [arguments[0]];
                break;
            case ("System", "EventHandler"):
                parameters = [new TypeKey(delegateType.Assembly, "System", "Object"), arguments[0]];
                break;
            default:
                return [];
        }

        return [.. parameters.Select(argument => ConstraintOf(argument, fields, evidence))];
    }

    private static TypeConstraint ConstraintOf(TypeKey type, IInstanceFieldLookup? fields, Evidence.EvidenceSet evidence) =>
        type.FullName switch
        {
            "System.Boolean" => new TypeConstraint.Integer(1, Signedness.Unsigned, evidence),
            "System.Byte" => new TypeConstraint.Integer(8, Signedness.Unsigned, evidence),
            "System.SByte" => new TypeConstraint.Integer(8, Signedness.Signed, evidence),
            "System.Char" => new TypeConstraint.Integer(16, Signedness.Unsigned, evidence, IsCharacter: true),
            "System.UInt16" => new TypeConstraint.Integer(16, Signedness.Unsigned, evidence),
            "System.Int16" => new TypeConstraint.Integer(16, Signedness.Signed, evidence),
            "System.UInt32" => new TypeConstraint.Integer(32, Signedness.Unsigned, evidence),
            "System.Int32" => new TypeConstraint.Integer(32, Signedness.Signed, evidence),
            "System.UInt64" => new TypeConstraint.Integer(64, Signedness.Unsigned, evidence),
            "System.Int64" => new TypeConstraint.Integer(64, Signedness.Signed, evidence),
            "System.Single" => new TypeConstraint.Float(32, evidence),
            "System.Double" => new TypeConstraint.Float(64, evidence),
            _ => fields?.IsValueType(type) == true
                ? new TypeConstraint.ManagedValue(type, evidence)
                : new TypeConstraint.ManagedReference(type, evidence)
        };

    private static Dictionary<int, List<SemanticExpression>> AllDefinitions(SemanticMethod method)
    {
        var all = new Dictionary<int, List<SemanticExpression>>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local local, Value: var value })
            {
                if (!all.TryGetValue(local.Id, out var values))
                {
                    values = [];
                    all[local.Id] = values;
                }

                values.Add(value);
            }
        }

        return all;
    }

    /// <summary>
    /// 尾部合并之后的形状：成功 / 失败两条路各自读了一遍 <c>d.invoke_impl / method_code / method</c>，
    /// 在汇合点一起 <c>blr</c>。实参局部有两个定义，每个都是同一委托的同一格，等价于一次读。
    /// </summary>
    private static bool TryMergedDelegateFieldOffset(
        SemanticExpression expression,
        DelegateInvokeFacts layout,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, List<SemanticExpression>> allDefinitions,
        out long offset,
        out SemanticExpression receiver)
    {
        offset = 0;
        receiver = default!;
        if (expression is not SemanticExpression.Local rootLocal
            || !allDefinitions.TryGetValue(rootLocal.Id, out var rootValues)
            || rootValues.Count < 2)
        {
            return false;
        }

        var worklist = new Queue<SemanticExpression>(rootValues);
        var visitedLocals = new HashSet<int> { rootLocal.Id };
        var leafCount = 0;
        var first = true;
        while (worklist.Count > 0)
        {
            var value = worklist.Dequeue();
            var deref = SemanticDefinitions.Deref(value, definitions);
            if (deref is SemanticExpression.Local innerLocal
                && allDefinitions.TryGetValue(innerLocal.Id, out var innerValues)
                && innerValues.Count >= 2)
            {
                if (!visitedLocals.Add(innerLocal.Id))
                {
                    return false;
                }

                foreach (var iv in innerValues)
                {
                    worklist.Enqueue(iv);
                }

                continue;
            }

            if (!TryDelegateFieldOffset(deref, layout, definitions, out var candidateOffset, out var candidateReceiver))
            {
                return false;
            }

            leafCount++;
            if (first)
            {
                offset = candidateOffset;
                // 各臂各有一个临时局部装着同一个委托；接收者取它们共同的来源（字段 / 形参），
                // 不取某一臂的临时局部——那个局部在另一臂上没有定义。
                var source = SemanticDefinitions.Deref(candidateReceiver, definitions);
                receiver = source is SemanticExpression.Field or SemanticExpression.Parameter ? source : candidateReceiver;
                first = false;
                continue;
            }

            if (candidateOffset != offset || !SameDelegate(receiver, candidateReceiver, definitions))
            {
                return false;
            }
        }

        return leafCount >= 2;
    }

    private static bool TryDelegateFieldOffset(
        SemanticExpression expression,
        DelegateInvokeFacts layout,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out long offset,
        out SemanticExpression receiver)
    {
        offset = 0;
        receiver = default!;
        var current = SemanticDefinitions.Deref(expression, definitions);
        // 槽名要配上声明它的类：这些槽声明在 System.Delegate（经它派生的委托类型）上。用户类自己的同名字段不是
        // （AnyRPG UnitController.ClearTarget 把 `this.target` 交给 `OnClearTarget(target)`，它被当成委托的 target 槽，整次 Invoke 没折）。
        if (current is SemanticExpression.Field { Receiver: { } fieldReceiver } field
            && IsDelegateSlotOwner(field.Key.DeclaringType)
            && TryDelegateFieldName(field.Key.Name, layout) is { } named)
        {
            offset = named;
            receiver = fieldReceiver;
            return true;
        }

        // 16 字节复合读被拆成两半：`ldp x2,x3,[d,#base]` 一次读相邻两格，lowering 拆成
        // `load.compound_part(load.compound(d, base), k)`。基偏移可能写在令牌第二个实参上，
        // 也可能已经提前折进地址指针（`load.compound(recv + base)`）。槽位 = base + k*8。
        // 成功路径的散读解析成字段（field:method），失败路径的合并读走这条——两边落到同一槽，
        // 尾部合并的折叠才认得出来。
        if (current is SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.compound_part",
                Arguments.Length: >= 2
            } part
            && SmallConstant(part.Arguments[1]) is { } partIndex
            && SemanticDefinitions.Deref(part.Arguments[0], definitions)
                is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.compound",
                    Arguments.Length: >= 1
                } compound
            && TryCompoundBase(compound, definitions) is { } compoundAddress
            && compoundAddress.Base + partIndex * 8 is var recovered
            && (recovered == layout.InvokeImplThis
                || recovered == layout.Method
                || recovered == layout.InvokeImpl
                || recovered == layout.MethodPtr))
        {
            offset = recovered;
            receiver = compoundAddress.Receiver;
            return true;
        }

        if (current is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown",
                Arguments.Length: >= 1
            } load
            || TryCompoundBase(load, definitions) is not { } loadAddress
            || loadAddress.Base != layout.InvokeImplThis
                && loadAddress.Base != layout.Method
                && loadAddress.Base != layout.InvokeImpl
                && loadAddress.Base != layout.MethodPtr)
        {
            return false;
        }

        offset = loadAddress.Base;
        receiver = loadAddress.Receiver;
        return true;
    }

    /// <summary>
    /// 复合读令牌里的基地址：优先第二个实参的常量偏移；否则看地址指针是不是
    /// <c>recv + base</c> 的算术（16 字节读的地址常提前算进指针，令牌上就只剩它）。
    /// 两样都没有（偏移在别处丢掉了）就返回 <see langword="null"/>，宁可不认。
    /// </summary>
    private static (long Base, SemanticExpression Receiver)? TryCompoundBase(
        SemanticExpression.RuntimeIntrinsic compound,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (compound.Arguments.Length >= 2
            && SmallConstant(compound.Arguments[1]) is { } explicitBase)
        {
            return (explicitBase, compound.Arguments[0]);
        }

        var addr = SemanticDefinitions.Deref(compound.Arguments[0], definitions);
        if (addr is SemanticExpression.Binary { Operator: "+" } sum
            && SmallConstant(sum.Right) is { } foldedBase)
        {
            return (foldedBase, sum.Left);
        }

        if (addr is SemanticExpression.RuntimeIntrinsic { Name: "ptr.add", Arguments: [var ptrBase, var ptrOff] }
            && SmallConstant(ptrOff) is { } ptrFoldedBase)
        {
            return (ptrFoldedBase, ptrBase);
        }

        return null;
    }

    private static string DescribeShape(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions) => expression switch
    {
        SemanticExpression.Local local => $"local:{local.Id}",
        SemanticExpression.Field field => $"field:{field.Key.Name}",
        SemanticExpression.Binary binary =>
            $"binary:{binary.Operator}({DescribeShape(binary.Left, definitions)},{DescribeShape(binary.Right, definitions)})",
        SemanticExpression.Constant constant => $"const:{constant.Value}",
        SemanticExpression.RuntimeIntrinsic intrinsic when intrinsic.Name == "load.compound" && intrinsic.Arguments.Length >= 1 =>
            $"load.compound[{DescribeShape(SemanticDefinitions.Deref(intrinsic.Arguments[0], definitions), definitions)}]",
        SemanticExpression.RuntimeIntrinsic intrinsic =>
            $"intrinsic:{intrinsic.Name}({intrinsic.Arguments.Length}"
            + (intrinsic.Arguments.Length >= 2 && SmallConstant(intrinsic.Arguments[1]) is { } nested
                ? $" c1={nested}"
                : string.Empty)
            + ")",
        var other => other.GetType().Name
    };

    private static bool IsDelegateSlotOwner(TypeKey owner) =>
        owner is { Namespace: "System", Name: "Delegate" or "MulticastDelegate" } || DelegateTypes.IsDelegate(owner);

    /// <summary>
    /// 字段折完之后，委托槽不再是偏移，而是 Il2CppDelegate / System.Delegate 的字段名。
    /// <c>method_code</c> 是 il2cpp 托管侧对 <c>method_ptr</c> 的常见名字，不是某个游戏的符号。
    /// </summary>
    private static long? TryDelegateFieldName(string name, DelegateInvokeFacts layout) =>
        name switch
        {
            "invoke_impl" => layout.InvokeImpl,
            "method" => layout.Method,
            "invoke_impl_this" => layout.InvokeImplThis,
            "method_ptr" => layout.MethodPtr ?? layout.InvokeImplThis,
            "method_code" => layout.MethodPtr ?? layout.InvokeImplThis,
            "target" or "Target" or "m_target" or "_target" => layout.Target,
            _ => null
        };

    /// <summary>
    /// 调用约定会在用户实参后面再塞几个寄存器。委托类型的泛型元数就是源码里 Invoke 的元数。
    /// </summary>
    /// <summary>
    /// 实参按定义式代进来（看穿寄存器拷贝、按 lane 配 HFA），可其中的访存是在定义处读的：到这次调用之间同一处可能已经写过——
    /// Mirror 同步变量先读旧值、写进新值、再把旧值交给变更回调（sa NetworkRigidBody 的 <c>OnNetPositionChanged(old, m_net_position)</c>），
    /// 把 <c>this.m_net_position.y</c> 抄到调用处就成了读新值。配好之后把这些读换回装着它的局部（HFA 构造逐个 lane 换），
    /// 代不代回由只代紧邻定义的那一趟决定。
    /// </summary>
    private static ImmutableArray<SemanticExpression> RelocalizeReads(
        ImmutableArray<SemanticExpression> arguments,
        IReadOnlyDictionary<SemanticExpression, SemanticExpression.Local> holders)
    {
        if (holders.Count == 0)
        {
            return arguments;
        }

        return [.. arguments.Select(argument => Relocalize(argument, holders))];

        static SemanticExpression Relocalize(
            SemanticExpression argument,
            IReadOnlyDictionary<SemanticExpression, SemanticExpression.Local> holders)
        {
            if (holders.TryGetValue(argument, out var holder))
            {
                return holder;
            }

            if (argument is SemanticExpression.NewObject { Type: TypeConstraint.ManagedValue } created)
            {
                var lanes = created.Arguments.Select(lane => Relocalize(lane, holders)).ToImmutableArray();
                return lanes.Select((lane, index) => ReferenceEquals(lane, created.Arguments[index])).All(same => same)
                    ? created
                    : created with { Arguments = lanes };
            }

            return argument;
        }
    }

    /// <summary>定义式本身就是 <paramref name="reached"/> 一路解下去的终点的那个局部。</summary>
    private static SemanticExpression.Local? HoldingLocal(
        SemanticExpression argument,
        SemanticExpression reached,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var holder = ReferenceEquals(reached, argument) ? null : argument as SemanticExpression.Local;
        var visited = new HashSet<int>();
        for (var current = reached;
             current is SemanticExpression.Local local
             && visited.Add(local.Id)
             && definitions.TryGetValue(local.Id, out var definition);
             current = definition)
        {
            holder = local;
        }

        return holder;
    }

    private static bool ReadsMemory(SemanticExpression expression) =>
        SemanticExpressionWalk.All(expression).Any(inner => inner is SemanticExpression.Field or SemanticExpression.ArrayElement
            || inner is SemanticExpression.RuntimeIntrinsic { Name: var name } && name.StartsWith("load.", StringComparison.Ordinal));

    private static bool HasSideEffects(SemanticExpression expression) =>
        SemanticExpressionWalk.All(expression).Any(inner => inner is SemanticExpression.Call
            or SemanticExpression.NewObject
            or SemanticExpression.NewArray
            || inner is SemanticExpression.RuntimeIntrinsic intrinsic
                && intrinsic.Name.StartsWith("call.", StringComparison.Ordinal));

    private static bool ReferencesMultiAssignedLocal(
        SemanticExpression expression,
        IReadOnlyDictionary<int, List<SemanticExpression>> allDefinitions,
        IReadOnlyDictionary<int, List<SemanticExpression>> registerDefinitions) =>
        SemanticExpressionWalk.All(expression).Any(inner => inner is SemanticExpression.Local local
            && ((allDefinitions.TryGetValue(local.Id, out var defs) && defs.Count > 1)
                || (registerDefinitions.TryGetValue(local.Id, out var rdefs) && rdefs.Count > 1)));

    private static ImmutableArray<SemanticExpression> TrimToDelegateArity(
        ImmutableArray<SemanticExpression> arguments,
        SemanticExpression receiver,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        TypeKey? resolvedDelegateType = null)
    {
        var type = resolvedDelegateType
            ?? TypeKeyOf(SemanticDefinitions.Deref(receiver, definitions))
            ?? TypeKeyOf(receiver);
        if (type is null)
        {
            return arguments;
        }

        var arity = UserArgumentCount(type.Value);
        return arity is { } count && arguments.Length > count
            ? arguments[..count]
            : arguments;
    }

    /// <summary>
    /// 没有 <c>invoke_impl</c> 那一格时，接收者必须已经是委托类型，避免把普通
    /// 对象上碰巧等于画像偏移的字段收成 Invoke。
    /// </summary>
    private static bool LooksLikeDelegateReceiver(
        SemanticExpression receiver,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var type = TypeKeyOf(SemanticDefinitions.Deref(receiver, definitions))
            ?? TypeKeyOf(receiver);
        if (type is null)
        {
            return false;
        }

        return DelegateTypes.IsDelegate(type.Value);
    }

    /// <summary>
    /// C# 里能写成 <c>handler(args)</c> 的就是委托（UnityEvent 之类的普通类型只能 <c>.Invoke(args)</c>）。按元数据判断（<see cref="DelegateTypes"/>）。
    /// </summary>
    internal static bool PreferCallableSyntax(TypeKey type, IDelegateTypeLookup? facts = null) =>
        DelegateTypes.IsDelegate(type, facts);

    /// <summary>
    /// 源码里 Invoke 的用户实参个数：委托 Invoke 方法的形参个数（元数据）。以前按名字查表：WaitCallback / TimerCallback / AsyncCallback /
    /// SendOrPostCallback 给成 0（它们都带一个形参，实参被裁掉），名单外的按泛型元数猜。
    /// </summary>
    internal static int? UserArgumentCount(TypeKey type, IDelegateTypeLookup? facts = null) =>
        DelegateTypes.InvokeParameterCount(type, facts);

    internal static string? SimpleTypeName(string? name)
    {
        if (string.IsNullOrEmpty(name))
        {
            return null;
        }

        var simple = name;
        var dot = simple.LastIndexOf('.');
        if (dot >= 0)
        {
            simple = simple[(dot + 1)..];
        }

        var generic = simple.IndexOf('<');
        if (generic >= 0)
        {
            simple = simple[..generic];
        }

        var tick = simple.IndexOf('`');
        return tick >= 0 ? simple[..tick] : simple;
    }

    private static bool SameDelegate(
        SemanticExpression left,
        SemanticExpression right,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        left = SemanticDefinitions.Deref(left, definitions);
        right = SemanticDefinitions.Deref(right, definitions);
        return (left, right) switch
        {
            (SemanticExpression.Local a, SemanticExpression.Local b) => a.Id == b.Id,
            (SemanticExpression.Parameter a, SemanticExpression.Parameter b) =>
                a.Index == b.Index,
            (SemanticExpression.Field a, SemanticExpression.Field b) =>
                FieldKey.TokenCompatibleEquals(a.Key, b.Key)
                && (a.Receiver is null && b.Receiver is null
                    || a.Receiver is { } leftReceiver
                        && b.Receiver is { } rightReceiver
                        && SameDelegate(leftReceiver, rightReceiver, definitions)),
            _ => left.Equals(right)
        };
    }

    private static TypeKey? TypeKeyOf(SemanticExpression expression) => expression switch
    {
        { Type: TypeConstraint.ManagedReference { Type: { } type } } => type,
        { Type: TypeConstraint.ManagedValue { Type: var type } } => type,
        _ => null
    };

    private static long? SmallConstant(SemanticExpression expression)
    {
        if (expression is not SemanticExpression.Constant { Value: { } raw })
        {
            return null;
        }

        try
        {
            return Convert.ToInt64(raw, System.Globalization.CultureInfo.InvariantCulture);
        }
        catch (Exception exception) when (exception is FormatException or InvalidCastException or OverflowException)
        {
            return null;
        }
    }

    private static bool HasMixedRegisterClasses(
        ImmutableArray<TypeConstraint> parameterTypes,
        IInstanceFieldLookup? fields)
    {
        var abi = fields as IAbiLayoutClassifier;
        var hasSimd = false;
        var hasGpr = false;
        foreach (var type in parameterTypes)
        {
            var classified = abi?.ClassifyParameter(type);
            var isSimd = type is TypeConstraint.Float
                || classified is { Kind: Disassembly.Aapcs64TypeKind.Float16 or Disassembly.Aapcs64TypeKind.Float32 or Disassembly.Aapcs64TypeKind.Float64 or Disassembly.Aapcs64TypeKind.Vector64 or Disassembly.Aapcs64TypeKind.Vector128 }
                || classified is { IsHomogeneousAggregate: true };
            if (isSimd)
            {
                hasSimd = true;
            }
            else
            {
                hasGpr = true;
            }

            if (classified is { Kind: Disassembly.Aapcs64TypeKind.Aggregate, Size: > 8 })
            {
                return true;
            }
        }

        return hasSimd && hasGpr;
    }

    private static SemanticMethod SplitTailMergedDelegateIndirectBlocks(
        SemanticMethod method,
        DelegateInvokeFacts layout)
    {
        if (method.Blocks.Count < 3)
        {
            return method;
        }

        var blocksById = method.Blocks.ToDictionary(b => b.Id);
        var predsByBlock = new Dictionary<int, List<int>>();
        foreach (var b in method.Blocks)
        {
            foreach (var succ in SemanticReachability.StatementSuccessors(b))
            {
                if (!predsByBlock.TryGetValue(succ, out var list))
                {
                    predsByBlock[succ] = list = [];
                }

                if (!list.Contains(b.Id))
                {
                    list.Add(b.Id);
                }
            }
        }

        var singleDefs = SemanticDefinitions.Collect(method);
        var nextBlockId = method.Blocks.Max(b => b.Id) + 1;
        var addedBlocks = new List<SemanticBlock>();
        var rewritten = new Dictionary<int, SemanticBlock>();

        foreach (var blk in method.Blocks)
        {
            if (!predsByBlock.TryGetValue(blk.Id, out var preds)
                || preds.Count is < 2 or > 16
                || blk.Statements.Length is < 1 or > 4)
            {
                continue;
            }

            // Block must consist of a single `call.indirect` followed by `return` or `goto` (no loops/other calls).
            SemanticExpression.RuntimeIntrinsic? indirect = null;
            for (var i = 0; i < blk.Statements.Length; i++)
            {
                var st = blk.Statements[i];
                if (st is SemanticStatement.Expression { Value: SemanticExpression.RuntimeIntrinsic { Name: "call.indirect" } ci } && indirect is null)
                {
                    indirect = ci;
                }
                else if (st is SemanticStatement.Assign { Value: SemanticExpression.RuntimeIntrinsic { Name: "call.indirect" } cia } && indirect is null)
                {
                    indirect = cia;
                }
                else if (i == blk.Statements.Length - 1 && st is SemanticStatement.Return or SemanticStatement.Branch)
                {
                    continue;
                }
                else
                {
                    indirect = null;
                    break;
                }
            }

            if (indirect is null || indirect.Arguments.Length < 2)
            {
                continue;
            }

            // Check if at least two predecessors reach distinct delegate receivers or distinct receiver locals
            // (including across SSA phi-transfer edge blocks).
            var argLocals = indirect.Arguments.OfType<SemanticExpression.Local>().ToArray();
            if (argLocals.Length == 0)
            {
                continue;
            }

            var distinctReceivers = new HashSet<string>(StringComparer.Ordinal);
            var predsWithDelegate = 0;
            var allPredsSimple = true;
            foreach (var pId in preds)
            {
                var pBlk = rewritten.GetValueOrDefault(pId, blocksById[pId]);
                if (!pBlk.ExceptionSuccessors.IsDefaultOrEmpty && pBlk.ExceptionSuccessors.Contains(blk.Id))
                {
                    allPredsSimple = false;
                    break;
                }

                var matchedPred = false;
                foreach (var pst in pBlk.Statements)
                {
                    if (pst is SemanticStatement.Assign { Target: SemanticExpression.Local pt, Value: var pval }
                        && argLocals.Any(al => al.Id == pt.Id)
                        && TryDelegateFieldOffset(pval, layout, singleDefs, out _, out var pfRecv))
                    {
                        var reachedRecv = SemanticDefinitions.Reaching(pfRecv, method, pBlk, pBlk.Statements.Length);
                        distinctReceivers.Add(SemanticDump.Expression(SemanticDefinitions.Deref(reachedRecv, singleDefs)));
                        matchedPred = true;
                    }
                }

                if (!matchedPred)
                {
                    foreach (var argLocal in argLocals)
                    {
                        var reachedInPred = SemanticDefinitions.Reaching(argLocal, method, pBlk, pBlk.Statements.Length);
                        if (!ReferenceEquals(reachedInPred, argLocal)
                            && TryDelegateFieldOffset(reachedInPred, layout, singleDefs, out _, out var pfRecv))
                        {
                            var reachedRecv = SemanticDefinitions.Reaching(pfRecv, method, pBlk, pBlk.Statements.Length);
                            distinctReceivers.Add(SemanticDump.Expression(SemanticDefinitions.Deref(reachedRecv, singleDefs)));
                            matchedPred = true;
                        }
                    }
                }

                if (matchedPred)
                {
                    predsWithDelegate++;
                }
            }

            if (!allPredsSimple || predsWithDelegate < 2 || distinctReceivers.Count < 2)
            {
                continue;
            }

            // Clone `blk` for preds[1..], keeping original `blk` for preds[0].
            for (var pi = 1; pi < preds.Count; pi++)
            {
                var pId = preds[pi];
                var pBlk = rewritten.GetValueOrDefault(pId, blocksById[pId]);
                if (pBlk.Statements.IsDefaultOrEmpty)
                {
                    continue;
                }

                var cloneId = nextBlockId++;
                var last = pBlk.Statements[^1];
                SemanticStatement? redirected = last switch
                {
                    SemanticStatement.Branch br when br.TargetBlock == blk.Id => br with { TargetBlock = cloneId },
                    SemanticStatement.ConditionalBranch cbr when cbr.TrueBlock == blk.Id || cbr.FalseBlock == blk.Id =>
                        cbr with
                        {
                            TrueBlock = cbr.TrueBlock == blk.Id ? cloneId : cbr.TrueBlock,
                            FalseBlock = cbr.FalseBlock == blk.Id ? cloneId : cbr.FalseBlock
                        },
                    _ => null
                };
                if (redirected is null)
                {
                    continue;
                }

                addedBlocks.Add(new SemanticBlock(cloneId, blk.Statements, blk.ExceptionSuccessors));
                rewritten[pId] = pBlk with { Statements = pBlk.Statements.SetItem(pBlk.Statements.Length - 1, redirected) };
            }
        }

        if (addedBlocks.Count == 0)
        {
            return method;
        }

        var finalBlocks = method.Blocks.Select(b => rewritten.GetValueOrDefault(b.Id, b)).Concat(addedBlocks).ToList();
        return SemanticReachability.WithBlocks(method, finalBlocks);
    }
}
