using System.Collections.Immutable;
using Khymics.Decompiler.Disassembly;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;


namespace Khymics.Decompiler.Semantics.JointSolver;

/// <summary>
/// 虚派发、运行时协议、RGCTXData 与类型收窄。
/// <list type="bullet">
/// <item>运行时类结构、接口快路径与类初始化守卫（<see cref="RuntimeStructureFolding"/> + <see cref="SizeOfTypeFolding"/> + <see cref="ClassInitGuardFolding"/>）</item>
/// <item>虚/接口方法派发、流敏感层次类型收窄、委托 <c>Invoke</c> 与 <c>MethodInfo*</c> 泛型调用（<see cref="VirtualDispatchFolding"/> + <see cref="DelegateInvokeFolding"/> + <see cref="MethodInfoCallFolding"/>）</item>
/// <item>RGCTX 槽解析、符号元数据槽反向合一、类型句柄、运行时助手（含矩形多维分配与精确类型测试）、分配构造与空数组（<see cref="UnifiedTypeConstraintSolver"/> + <see cref="RuntimeHelperCallFolding"/> + <see cref="AllocationCtorFolding"/> + <see cref="ArrayEmptyFolding"/>）</item>
/// <item>共享泛型值和缓冲区由工作队列在派发之后消费。</item>
/// </list>
/// 严格纳入子求解器纪元游标（<c>TryAcquireSolverWindow</c>）与块特征位集门控，无相关脏块时 $O(1)$ 短路退出。
/// </summary>
internal static partial class JointDispatchProtocolSolver
{
    private const string DispatchSolverKey = "joint.dispatch_protocol";

    public static void NormalizeRectangularAllocationsAndGuards(
        IncrementalJointWorklist worklist,
        IStaticFieldLookup? staticFields,
        out int interfaceFastPathsFolded)
    {
        ArgumentNullException.ThrowIfNull(worklist);
        interfaceFastPathsFolded = 0;

        if (worklist.HasFeature(SemanticFeatureMask.HasMultiBlock)
            && (worklist.HasFeature(SemanticFeatureMask.HasIndirectOrUnknownCall | SemanticFeatureMask.HasUnresolvedLoad)
                || worklist.HasAnyBlockWithUnresolvedLoad))
        {
            var fastPaths = InterfaceLookupFastPathFolding.Apply(worklist.Current, staticFields);
            if (fastPaths.Folded > 0 && worklist.Commit(fastPaths.Method, fastPaths.Folded))
            {
                interfaceFastPathsFolded = fastPaths.Folded;
            }
        }

        if (worklist.HasFeature(SemanticFeatureMask.HasIndirectOrUnknownCall | SemanticFeatureMask.HasMultiBlock))
        {
            var guards = ClassInitGuardFolding.Apply(worklist.Current, staticFields);
            if (guards.Folded > 0)
            {
                worklist.Commit(guards.Method, guards.Folded);
            }
        }

        var rectAllocs = RuntimeHelperCallFolding.RectangularAllocations(worklist.Current);
        worklist.Commit(rectAllocs);
    }

    public static (SemanticMethod Method, int Folded) ApplyStep(
        IncrementalJointWorklist worklist,
        IInstanceFieldLookup? fields,
        IAbiLayoutClassifier? abi,
        IVirtualDispatchResolver? dispatchResolver,
        IDelegateSignatureLookup? delegateSignatures,
        JumpTableRegistry? jumpTables = null,
        bool includeTypeHandlesAndBoxes = true,

        bool includeRuntimeStructures = false,
        bool includeUndefinedMethodInfoArgs = false,
        bool includeExactTypeTests = false,
        bool includeOccurrenceTypeFlow = false)
    {
        ArgumentNullException.ThrowIfNull(worklist);

        var windowKey = $"{DispatchSolverKey}:{(includeTypeHandlesAndBoxes ? 'T' : '-')}{(includeRuntimeStructures ? 'R' : '-')}{(includeUndefinedMethodInfoArgs ? 'U' : '-')}{(includeExactTypeTests ? 'E' : '-')}{(includeOccurrenceTypeFlow ? 'O' : '-')}";
        if (!worklist.TryBeginStep(windowKey, out var window))
        {
            return (worklist.Current, 0);
        }

        var sinceEpoch = window.SinceEpoch;
        var runtimeFacts = includeRuntimeStructures ? fields as IRuntimeStructureFacts : null;
        var fullRun = sinceEpoch == 0 || worklist.FullInvalidationSince(sinceEpoch);
        var hasDirtyCallOrMem = fullRun
            || worklist.LastSingleDefChangeEpoch > sinceEpoch
            || worklist.HasAnyDirtyBlockWithMaskSince(
                sinceEpoch,
                BlockMemoryMask.HasCall
                | BlockMemoryMask.HasUnresolvedLoad
                | BlockMemoryMask.HasUnresolvedStore
                | BlockMemoryMask.HasFrameOp
                | BlockMemoryMask.HasSignatureUse);
        var hasRelevantDirtyWork = hasDirtyCallOrMem || worklist.LastDefinitionChangeEpoch > sinceEpoch;
        if (!hasRelevantDirtyWork)
        {
            worklist.CompleteStep(window);
            return (worklist.Current, 0);
        }

        var stepFolded = 0;
        var staticFields = fields as IStaticFieldLookup;
        var namedResolver = dispatchResolver as INamedMethodResolver;
        bool DirtyDispatch() => hasDirtyCallOrMem || stepFolded > 0;

        if (DirtyDispatch() && worklist.HasFeature(SemanticFeatureMask.HasMultiBlock))
        {
            var canaries = ElideStackCanaryBranches(worklist.Current);
            if (canaries.Folded > 0 && worklist.Commit(canaries.Method, canaries.Folded))
            {
                stepFolded += canaries.Folded;
            }
        }

        // 0. 运行时结构与 InternalCall 指针解析 + 栈实参绑定（收敛 RuntimeStructureFolding）
        if (DirtyDispatch() && runtimeFacts?.RuntimeLayout is not null)
        {
            var runtime = RuntimeStructureFolding.ApplyStep(
                worklist.Current,
                runtimeFacts,
                staticFields,
                dispatchResolver);
            if (runtime.Folded > 0 && worklist.Commit(runtime.Method, runtime.Folded))
            {
                stepFolded += runtime.Folded;
                var boundStackArgs = StackArgumentBinding.Apply(worklist.Current, fields);
                if (boundStackArgs.Folded > 0 && worklist.Commit(boundStackArgs.Method, boundStackArgs.Folded))
                {
                    stepFolded += boundStackArgs.Folded;
                }
            }
        }

        if (DirtyDispatch()
            && includeRuntimeStructures
            && fields is not null
            && worklist.HasFeature(SemanticFeatureMask.HasBoxOrTypeHandle | SemanticFeatureMask.HasUnresolvedLoad))
        {
            var sealedTests = FoldSealedKlassTests(worklist.Current, staticFields, fields);
            if (sealedTests.Folded > 0 && worklist.Commit(sealedTests.Method, sealedTests.Folded))
            {
                stepFolded += sealedTests.Folded;
            }
        }

        // 1. 接口内联快路径、类初始化守卫与 RGCTX 类型/方法槽解析
        if (DirtyDispatch()
            && worklist.HasFeature(SemanticFeatureMask.HasMultiBlock)
            && (worklist.HasFeature(SemanticFeatureMask.HasIndirectOrUnknownCall | SemanticFeatureMask.HasUnresolvedLoad)
                || worklist.HasAnyBlockWithUnresolvedLoad))
        {
            var fastPaths = InterfaceLookupFastPathFolding.Apply(worklist.Current, staticFields);
            if (fastPaths.Folded > 0 && worklist.Commit(fastPaths.Method, fastPaths.Folded))
            {
                stepFolded += fastPaths.Folded;
            }
        }

        if (DirtyDispatch() && worklist.HasFeature(SemanticFeatureMask.HasIndirectOrUnknownCall | SemanticFeatureMask.HasMultiBlock))
        {
            var guards = ClassInitGuardFolding.Apply(worklist.Current, staticFields);
            if (guards.Folded > 0 && worklist.Commit(guards.Method, guards.Folded))
            {
                stepFolded += guards.Folded;
            }
        }

        if (DirtyDispatch() && staticFields is not null && worklist.HasFeature(SemanticFeatureMask.HasSharedOrFgsGeneric | SemanticFeatureMask.HasBoxOrTypeHandle | SemanticFeatureMask.HasUnresolvedLoad))
        {
            if (worklist.HasFeature(SemanticFeatureMask.HasSharedOrFgsGeneric | SemanticFeatureMask.HasBoxOrTypeHandle))
            {
                var splitRgctx = SplitPhiRgctxSlotLoads(worklist.Current);
                if (splitRgctx.Split > 0 && worklist.Commit(splitRgctx.Method, splitRgctx.Split))
                {
                    stepFolded += splitRgctx.Split;
                }

                var rgctx = UnifiedTypeConstraintSolver.SolveRgctxSlots(worklist.Current, staticFields);
                if (rgctx.Folded > 0 && worklist.Commit(rgctx.Method, rgctx.Folded))
                {
                    stepFolded += rgctx.Folded;
                }
            }

            var sizeofs = SizeOfTypeFolding.Apply(worklist.Current, staticFields);
            if (sizeofs.Folded > 0 && worklist.Commit(sizeofs.Method, sizeofs.Folded))
            {
                stepFolded += sizeofs.Folded;
            }
        }

        if (DirtyDispatch()
            && fields is not null
            && worklist.HasFeature(SemanticFeatureMask.HasBoxOrTypeHandle | SemanticFeatureMask.HasIndirectOrUnknownCall | SemanticFeatureMask.HasUnresolvedLoad))
        {
            var symbolic = UnifiedTypeConstraintSolver.UnifySymbolicMetadataSlots(
                worklist.Current,
                fields,
                namedResolver,
                delegateSignatures);
            if (symbolic.Folded > 0 && worklist.Commit(symbolic.Method, symbolic.Folded))
            {
                stepFolded += symbolic.Folded;
            }
        }

        // 2. 虚/接口方法派发、未定义 MethodInfo 实参规整、委托 Invoke 与 MethodInfo 调用解析
        if (DirtyDispatch()
            && (worklist.HasFeature(SemanticFeatureMask.HasIndirectOrUnknownCall | SemanticFeatureMask.HasUnresolvedLoad | SemanticFeatureMask.HasClosuresOrDelegates)
                || worklist.HasAnyDirtyBlockWithMaskSince(sinceEpoch, BlockMemoryMask.HasCall)))
        {
            if (worklist.HasFeature(SemanticFeatureMask.HasMultiBlock))
            {
                var gcHandles = RecoverHandleTargets(worklist.Current);
                if (gcHandles.Folded > 0 && worklist.Commit(gcHandles.Method, gcHandles.Folded))
                {
                    stepFolded += gcHandles.Folded;
                }
            }

            if (!worklist.Current.IsStatic)
            {
                var baseCalls = FoldBaseInstanceCalls(worklist.Current, dispatchResolver);
                if (baseCalls.Folded > 0 && worklist.Commit(baseCalls.Method, baseCalls.Folded))
                {
                    stepFolded += baseCalls.Folded;
                }
            }

            if (worklist.HasFeature(SemanticFeatureMask.HasMultiBlock))
            {
                var sunkSplit = SplitSunkCalls(worklist.Current);
                if (sunkSplit.Split > 0 && worklist.Commit(sunkSplit.Method, sunkSplit.Split))
                {
                    stepFolded += sunkSplit.Split;
                }
            }

            var dispatched = VirtualDispatchFolding.Apply(worklist.Current, dispatchResolver, abi);
            if (dispatched.Folded > 0 && worklist.Commit(dispatched.Method, dispatched.Folded))
            {
                stepFolded += dispatched.Folded;
                var retyped = UnifiedTypeConstraintSolver.RetypeConstantReferences(worklist.Current);
                worklist.Commit(retyped.Method);
            }

            if (includeUndefinedMethodInfoArgs)
            {
                var undefFolded = MethodInfoCallFolding.FoldUndefinedArguments(worklist.Current);
                if (worklist.Commit(undefFolded))
                {
                    stepFolded++;
                }
            }

            var delegated = DelegateInvokeFolding.Apply(worklist.Current, dispatchResolver, delegateSignatures, fields);
            if (delegated.Folded > 0 && worklist.Commit(delegated.Method, delegated.Folded))
            {
                stepFolded += delegated.Folded;
            }

            if (worklist.HasFeature(SemanticFeatureMask.HasMultiBlock))
            {
                var splitInvokers = SplitPhiInvokerTails(worklist.Current);
                if (splitInvokers.Split > 0 && worklist.Commit(splitInvokers.Method, splitInvokers.Split))
                {
                    stepFolded += splitInvokers.Split;
                }
            }

            var named = MethodInfoCallFolding.Apply(worklist.Current, namedResolver, abi, staticFields);
            if (named.Folded > 0 && worklist.Commit(named.Method, named.Folded))
            {
                stepFolded += named.Folded;
                var retyped = UnifiedTypeConstraintSolver.RetypeConstantReferences(worklist.Current);
                worklist.Commit(retyped.Method);
            }
        }
        else if (!worklist.Current.IsStatic && (fullRun || worklist.LastDefinitionChangeEpoch > sinceEpoch))
        {
            var baseCalls = FoldBaseInstanceCalls(worklist.Current, dispatchResolver);
            if (baseCalls.Folded > 0 && worklist.Commit(baseCalls.Method, baseCalls.Folded))
            {
                stepFolded += baseCalls.Folded;
            }
        }

        if (DirtyDispatch() && worklist.HasFeature(SemanticFeatureMask.HasMultiBlock))
        {
            var sunkDirectOrBox = SplitSunkCalls(worklist.Current);
            if (sunkDirectOrBox.Split > 0 && worklist.Commit(sunkDirectOrBox.Method, sunkDirectOrBox.Split))
            {
                stepFolded += sunkDirectOrBox.Split;
            }
        }

        stepFolded += JointBitSliceAndHfaSolver.BindReturnWords(worklist, abi);

        // 3. 类型句柄、运行时助手调用、精确类型测试、装箱/拆箱、object_new + .ctor 与 Array.Empty<T>()
        if (DirtyDispatch() && includeTypeHandlesAndBoxes && worklist.HasFeature(SemanticFeatureMask.HasBoxOrTypeHandle | SemanticFeatureMask.HasIndirectOrUnknownCall))
        {
            var handles = UnifiedTypeConstraintSolver.SolveTypeHandles(worklist.Current);
            if (handles.Folded > 0 && worklist.Commit(handles.Method, handles.Folded))
            {
                stepFolded += handles.Folded;
            }

            var boxedCalls = UnifiedTypeConstraintSolver.SolveBoxedInstanceCalls(worklist.Current);
            if (boxedCalls.Folded > 0 && worklist.Commit(boxedCalls.Method, boxedCalls.Folded))
            {
                stepFolded += boxedCalls.Folded;
            }

            if (worklist.HasFeature(SemanticFeatureMask.HasMultiBlock))
            {
                var splitBoxes = SplitPhiBoxTails(worklist.Current);
                if (splitBoxes.Split > 0 && worklist.Commit(splitBoxes.Method, splitBoxes.Split))
                {
                    stepFolded += splitBoxes.Split;
                }
            }

            if (staticFields is not null || jumpTables is not null)
            {
                var valueBoxes = UnifiedTypeConstraintSolver.SolveValueBoxes(worklist.Current, staticFields, jumpTables);
                if (valueBoxes.Folded > 0 && worklist.Commit(valueBoxes.Method, valueBoxes.Folded))
                {
                    stepFolded += valueBoxes.Folded;
                }
            }
        }

        var helpersFolded = false;
        if (DirtyDispatch() && worklist.HasFeature(SemanticFeatureMask.HasIndirectOrUnknownCall | SemanticFeatureMask.HasBoxOrTypeHandle | SemanticFeatureMask.HasUnresolvedLoad))
        {
            var helpers = RuntimeHelperCallFolding.Apply(
                worklist.Current,
                staticFields,
                fields as IFieldInitializerData);
            if (helpers.Folded > 0 && worklist.Commit(helpers.Method, helpers.Folded))
            {
                stepFolded += helpers.Folded;
                helpersFolded = true;
            }

            if (includeExactTypeTests)
            {
                var exactTests = RuntimeHelperCallFolding.FoldExactTypeTests(worklist.Current, fields);
                if (worklist.Commit(exactTests))
                {
                    stepFolded++;
                }
            }

            if (staticFields is not null)
            {
                var hierarchyCasts = UnifiedTypeConstraintSolver.FoldInlineTypeHierarchyCasts(worklist.Current, staticFields);
                if (hierarchyCasts.Folded > 0 && worklist.Commit(hierarchyCasts.Method, hierarchyCasts.Folded))
                {
                    stepFolded += hierarchyCasts.Folded;
                }
            }
        }

        // 3b. 流敏感分支层次类型收窄（Occurrence Typing：收敛 VirtualDispatchFolding.ApplyTypeFlow）
        if (includeOccurrenceTypeFlow
            && fields is not null
            && worklist.HasFeature(SemanticFeatureMask.HasMultiBlock)
            && (worklist.HasAnyBlockWithUnresolvedLoad
                || worklist.HasAnyBlockWithUnresolvedStore
                || worklist.HasFeature(SemanticFeatureMask.HasIndirectOrUnknownCall | SemanticFeatureMask.HasBoxOrTypeHandle)))
        {
            (long Table, long Depth)? hierarchy = fields is IStaticFieldLookup
            {
                TypeHierarchyDisplacement: { } table,
                TypeHierarchyDepthDisplacement: { } depth
            }
                ? (table, depth)
                : null;
            var flowTyped = VirtualDispatchFolding.ApplyTypeFlow(worklist.Current, fields, hierarchy);
            if (worklist.Commit(flowTyped, 1))
            {
                stepFolded++;
                // 新的分支事实由统一工作队列传播，避免用缺省 ABI 或不同访问策略递归求解。
            }
        }

        if (helpersFolded
            || (DirtyDispatch()
                && (worklist.HasFeature(SemanticFeatureMask.HasIndirectOrUnknownCall)
                    || worklist.HasAnyDirtyBlockWithMaskSince(sinceEpoch, BlockMemoryMask.HasCall))))
        {
            var allocs = AllocationCtorFolding.Apply(worklist.Current, namedResolver, fields);
            if (allocs.Folded > 0 && worklist.Commit(allocs.Method, allocs.Folded))
            {
                stepFolded += allocs.Folded;
            }
        }

        if (DirtyDispatch()
            && staticFields is not null
            && worklist.HasFeature(SemanticFeatureMask.HasArraysOrCollections | SemanticFeatureMask.HasIndirectOrUnknownCall | SemanticFeatureMask.HasSharedOrFgsGeneric))
        {
            var empties = ArrayEmptyFolding.Apply(worklist.Current, staticFields);
            if (empties.Folded > 0 && worklist.Commit(empties.Method, empties.Folded))
            {
                stepFolded += empties.Folded;
            }
        }


        if (stepFolded > 0)
        {
            worklist.PruneDeadPureLocalsIfDirty();
        }

        worklist.CompleteStep(window);
        return (worklist.Current, stepFolded);
    }

    private static (SemanticMethod Method, int Folded) FoldBaseInstanceCalls(
        SemanticMethod method,
        IVirtualDispatchResolver? dispatchResolver)
    {
        var hostType = method.Method.DeclaringType;
        if (string.IsNullOrEmpty(hostType.Name))
        {
            return (method, 0);
        }

        var assignsByLocal = new Dictionary<int, List<SemanticExpression>>();
        var byRefWritten = SemanticDefinitions.ByRefArguments(method);
        foreach (var stmt in SemanticMethodWalk.AllStatements(method))
        {
            if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local loc, Value: var val })
            {
                if (!assignsByLocal.TryGetValue(loc.Id, out var list))
                {
                    assignsByLocal[loc.Id] = list = [];
                }

                list.Add(val);
            }
        }

        var thisAliases = new HashSet<int>();
        bool IsDirectThisParam(SemanticExpression expr) =>
            JointAnalysisState.PeelAddressCasts(expr) is SemanticExpression.Parameter p
            && (p.Index == -1 || string.Equals(p.Name, "this", StringComparison.Ordinal));

        var progressed = true;
        while (progressed)
        {
            progressed = false;
            foreach (var (id, defs) in assignsByLocal)
            {
                if (thisAliases.Contains(id) || byRefWritten.Contains(id) || defs.Count == 0)
                {
                    continue;
                }

                if (defs.TrueForAll(d =>
                    IsDirectThisParam(d)
                    || (JointAnalysisState.PeelAddressCasts(d) is SemanticExpression.Local dl && thisAliases.Contains(dl.Id))))
                {
                    thisAliases.Add(id);
                    progressed = true;
                }
            }
        }

        bool IsThisReceiver(SemanticExpression expr) =>
            IsDirectThisParam(expr)
            || (JointAnalysisState.PeelAddressCasts(expr) is SemanticExpression.Local rl && thisAliases.Contains(rl.Id));

        var folded = 0;
        SemanticExpression RewriteExpr(SemanticExpression expr)
        {
            if (expr is SemanticExpression.Lambda lambda)
            {
                var bodyChanged = false;
                var newBody = lambda.Body;
                if (!lambda.Body.IsDefaultOrEmpty)
                {
                    var b = lambda.Body.ToBuilder();
                    for (var i = 0; i < b.Count; i++)
                    {
                        var ns = SemanticExpressionMap.Map(b[i], RewriteExpr);
                        if (!ReferenceEquals(ns, b[i]))
                        {
                            b[i] = ns;
                            bodyChanged = true;
                        }
                    }

                    if (bodyChanged)
                    {
                        newBody = b.ToImmutable();
                    }
                }

                var newGraph = lambda.Graph is { } g ? FoldBaseCallsInMethod(g) : null;
                if (bodyChanged || !ReferenceEquals(newGraph, lambda.Graph))
                {
                    return lambda with { Body = newBody, Graph = newGraph };
                }

                return expr;
            }

            if (expr is SemanticExpression.Call
                {
                    Dispatch: CallDispatch.Direct,
                    Receiver: { } recv,
                    Method: { DeclaringType: var declType, Name: var callName } callTarget
                } call
                && !string.IsNullOrEmpty(declType.Name)
                && callName is not (".ctor" or ".cctor")
                && !Model.TypeKey.SameDefinition(declType, hostType)
                && IsThisReceiver(recv))
            {
                var onBase = dispatchResolver?.IsDeclaredOnBase(method.Method, callTarget);
                if (onBase != false
                    && (string.Equals(callName, method.Method.Name, StringComparison.Ordinal)
                        || onBase == true
                        || dispatchResolver?.TypeDeclaresInstanceMethod(hostType, callName) == true
                        || dispatchResolver?.IsVirtualInstanceMethod(declType, callName) == true))
                {
                    folded++;
                    return call with { Dispatch = CallDispatch.Base };
                }
            }

            return expr;
        }

        SemanticMethod FoldBaseCallsInMethod(SemanticMethod targetMethod)
        {
            var before = folded;
            var mapped = SemanticExpressionMap.Map(targetMethod, RewriteExpr);
            return folded == before ? targetMethod : mapped;
        }

        var result = FoldBaseCallsInMethod(method);
        return folded == 0 ? (method, 0) : (result, folded);
    }

    private sealed record InvokerArmOrigin(
        int ArmBlockId,
        ImmutableArray<int> RelayBlockIds,
        SemanticExpression.RuntimeIntrinsic Handle);

    internal static (SemanticMethod Method, int Split) SplitPhiInvokerTails(SemanticMethod method)
    {
        if (method.Blocks.Count < 3)
        {
            return (method, 0);
        }

        var blocks = method.Blocks.ToDictionary(b => b.Id);
        var predecessors = SemanticFlow.Predecessors(method);
        var assignCounts = new Dictionary<int, int>();
        var nextLocalId = 1;
        foreach (var st in SemanticMethodWalk.AllStatements(method))
        {
            if (st is SemanticStatement.Assign { Target: SemanticExpression.Local tgt })
            {
                assignCounts[tgt.Id] = assignCounts.GetValueOrDefault(tgt.Id) + 1;
            }

            foreach (var loc in SemanticExpressionWalk.All(st).OfType<SemanticExpression.Local>())
            {
                if (loc.Id >= nextLocalId)
                {
                    nextLocalId = loc.Id + 1;
                }
            }
        }

        var rewritten = new Dictionary<int, SemanticBlock>();
        var splitCount = 0;

        foreach (var callBlock in method.Blocks)
        {
            if (rewritten.ContainsKey(callBlock.Id)
                || callBlock.Statements.Length == 0
                || !predecessors.TryGetValue(callBlock.Id, out var directPreds)
                || directPreds.Count < 2
                || callBlock.Statements[^1] is not (SemanticStatement.Return or SemanticStatement.Branch or SemanticStatement.Throw))
            {
                continue;
            }

            int? miLocalId = null;
            var writtenBeforeCall = new HashSet<int>();
            for (var i = 0; i < callBlock.Statements.Length; i++)
            {
                var st = callBlock.Statements[i];
                var indirect = st switch
                {
                    SemanticStatement.Expression { Value: SemanticExpression.RuntimeIntrinsic { Name: "call.indirect" } c } => c,
                    SemanticStatement.Assign { Value: SemanticExpression.RuntimeIntrinsic { Name: "call.indirect" } c } => c,
                    SemanticStatement.Return { Value: SemanticExpression.RuntimeIntrinsic { Name: "call.indirect" } c } => c,
                    _ => null
                };
                if (indirect is { Arguments: [.., SemanticExpression.RuntimeIntrinsic { Name: "load.unknown", Arguments: [SemanticExpression.Local candMi, var dispExpr] }] }
                    && SemanticConstants.TryInt64(dispExpr, out var disp)
                    && disp > 0
                    && !writtenBeforeCall.Contains(candMi.Id)
                    && assignCounts.GetValueOrDefault(candMi.Id) >= 2)
                {
                    miLocalId = candMi.Id;
                    break;
                }

                if (st is SemanticStatement.Assign { Target: SemanticExpression.Local defLoc })
                {
                    writtenBeforeCall.Add(defLoc.Id);
                }
            }

            if (miLocalId is not { } targetMiId)
            {
                continue;
            }

            var origins = new List<InvokerArmOrigin>();
            var stack = new Stack<(int BlockId, ImmutableArray<int> Relays)>();
            foreach (var p in directPreds)
            {
                stack.Push((p, ImmutableArray<int>.Empty));
            }

            var allArmsValid = true;
            var visitedArms = new HashSet<int>();
            while (stack.TryPop(out var cur))
            {
                if (cur.BlockId == callBlock.Id
                    || cur.Relays.Length > 6
                    || rewritten.ContainsKey(cur.BlockId)
                    || !blocks.TryGetValue(cur.BlockId, out var blk)
                    || blk.Statements.IsDefaultOrEmpty
                    || blk.Statements[^1] is not SemanticStatement.Branch
                    || !blk.ExceptionSuccessors.SequenceEqual(callBlock.ExceptionSuccessors))
                {
                    allArmsValid = false;
                    break;
                }

                SemanticExpression.RuntimeIntrinsic? handleInBlk = null;
                var invalidAssign = false;
                for (var idx = blk.Statements.Length - 2; idx >= 0; idx--)
                {
                    if (blk.Statements[idx] is SemanticStatement.Assign { Target: SemanticExpression.Local tLoc, Value: var rhs }
                        && tLoc.Id == targetMiId)
                    {
                        if (rhs is SemanticExpression.RuntimeIntrinsic { Name: var hName } hIntr
                            && hName.StartsWith("metadata.method:", StringComparison.Ordinal))
                        {
                            handleInBlk = hIntr;
                        }
                        else
                        {
                            invalidAssign = true;
                        }

                        break;
                    }
                }

                if (invalidAssign)
                {
                    allArmsValid = false;
                    break;
                }

                if (handleInBlk is not null)
                {
                    if (!visitedArms.Add(cur.BlockId))
                    {
                        allArmsValid = false;
                        break;
                    }

                    origins.Add(new InvokerArmOrigin(cur.BlockId, cur.Relays, handleInBlk));
                    continue;
                }

                // Relay block without `miLocal` assignment: must be side-effect-free register/frame setup and step to its predecessors.
                var relayPure = true;
                for (var idx = 0; idx < blk.Statements.Length - 1; idx++)
                {
                    var rst = blk.Statements[idx];
                    if (rst is not (SemanticStatement.Assign { Target: SemanticExpression.Local } or SemanticStatement.StoreIntrinsic)
                        || SemanticExpressionWalk.All(rst).Any(e => e is SemanticExpression.Call or SemanticExpression.NewObject or SemanticExpression.NewArray
                            || (e is SemanticExpression.RuntimeIntrinsic ri && ri.Name.StartsWith("call.", StringComparison.Ordinal))))
                    {
                        relayPure = false;
                        break;
                    }
                }

                if (!relayPure
                    || !predecessors.TryGetValue(cur.BlockId, out var upPreds)
                    || upPreds.Count == 0
                    || cur.Relays.Contains(cur.BlockId))
                {
                    allArmsValid = false;
                    break;
                }

                var nextRelays = cur.Relays.Insert(0, cur.BlockId);
                foreach (var up in upPreds)
                {
                    stack.Push((up, nextRelays));
                }
            }

            if (!allArmsValid
                || origins.Count < 2
                || origins.Select(o => (o.Handle.Name, o.Handle.UsageMethod)).Distinct().Count() < 2)
            {
                continue;
            }

            foreach (var origin in origins)
            {
                var armBlk = blocks[origin.ArmBlockId];
                var suffixSource = new List<SemanticStatement>();
                foreach (var relayId in origin.RelayBlockIds)
                {
                    var relayBlk = blocks[relayId];
                    for (var idx = 0; idx < relayBlk.Statements.Length - 1; idx++)
                    {
                        suffixSource.Add(relayBlk.Statements[idx]);
                    }
                }

                suffixSource.AddRange(callBlock.Statements);

                var renameMap = new Dictionary<int, int>();
                foreach (var st in suffixSource)
                {
                    if (st is SemanticStatement.Assign { Target: SemanticExpression.Local defLoc } && defLoc.Id != targetMiId)
                    {
                        renameMap.TryAdd(defLoc.Id, nextLocalId++);
                    }
                }

                SemanticStatement RewriteSuffixStmt(SemanticStatement st)
                {
                    var mapped = SemanticExpressionRewrite.StatementReads(st, expr =>
                    {
                        if (expr is SemanticExpression.Local loc)
                        {
                            if (loc.Id == targetMiId)
                            {
                                return origin.Handle;
                            }

                            if (renameMap.TryGetValue(loc.Id, out var freshId))
                            {
                                return loc with { Id = freshId };
                            }
                        }

                        return expr;
                    });
                    return mapped is SemanticStatement.Assign { Target: SemanticExpression.Local tLoc } a
                        && renameMap.TryGetValue(tLoc.Id, out var newTargetId)
                            ? a with { Target = tLoc with { Id = newTargetId } }
                            : mapped;
                }

                var builder = ImmutableArray.CreateBuilder<SemanticStatement>(armBlk.Statements.Length - 1 + suffixSource.Count);
                for (var idx = 0; idx < armBlk.Statements.Length - 1; idx++)
                {
                    builder.Add(armBlk.Statements[idx]);
                }

                foreach (var st in suffixSource)
                {
                    builder.Add(RewriteSuffixStmt(st));
                }

                rewritten[origin.ArmBlockId] = armBlk with { Statements = builder.ToImmutable() };
            }

            splitCount++;
        }

        return splitCount == 0
            ? (method, 0)
            : (SemanticReachability.KeepReachable(method, rewritten), splitCount);
    }

    internal static (SemanticMethod Method, int Split) SplitPhiBoxTails(SemanticMethod method)
    {
        if (method.Blocks.Count < 3)
        {
            return (method, 0);
        }

        var blocks = method.Blocks.ToDictionary(b => b.Id);
        var predecessors = SemanticFlow.Predecessors(method);
        var singleDefs = SemanticDefinitions.Collect(method);
        var allAssigns = new Dictionary<int, List<SemanticExpression>>();
        var nextLocalId = 1;
        foreach (var st in SemanticMethodWalk.AllStatements(method))
        {
            if (st is SemanticStatement.Assign { Target: SemanticExpression.Local tgt, Value: var rhs })
            {
                if (!allAssigns.TryGetValue(tgt.Id, out var list))
                {
                    allAssigns[tgt.Id] = list = [];
                }

                list.Add(rhs);
            }

            foreach (var loc in SemanticExpressionWalk.All(st).OfType<SemanticExpression.Local>())
            {
                if (loc.Id >= nextLocalId)
                {
                    nextLocalId = loc.Id + 1;
                }
            }
        }

        static bool TryExtractLocalPlusOffset(
            SemanticExpression expr,
            IReadOnlyDictionary<int, SemanticExpression> localDefs,
            IReadOnlyDictionary<int, List<SemanticExpression>> multiDefs,
            out int baseLocalId,
            out long offset)
        {
            baseLocalId = -1;
            offset = 0;
            var cur = JointAnalysisState.PeelAddressCasts(expr);
            for (var depth = 0; depth < 8 && cur is SemanticExpression.Local loc; depth++)
            {
                if (localDefs.TryGetValue(loc.Id, out var def))
                {
                    cur = JointAnalysisState.PeelAddressCasts(def);
                    continue;
                }

                if (multiDefs.TryGetValue(loc.Id, out var defs)
                    && defs.Count > 0
                    && defs.All(d => SemanticDefinitions.StructurallyEqual(d, defs[0])))
                {
                    cur = JointAnalysisState.PeelAddressCasts(defs[0]);
                    continue;
                }

                baseLocalId = loc.Id;
                offset = 0;
                return true;
            }

            if (cur is SemanticExpression.Binary { Operator: "+" or "add" or "-" or "sub", Left: var bLeft, Right: var bRight }
                && SemanticConstants.TryInt64(bRight, out var binOff)
                && TryExtractLocalPlusOffset(bLeft, localDefs, multiDefs, out baseLocalId, out var innerOff))
            {
                offset = innerOff + (cur is SemanticExpression.Binary { Operator: "-" or "sub" } ? -binOff : binOff);
                return true;
            }

            if (cur is SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" or "arm64.add" or "ptr.subtract" or "arm64.sub", Arguments: [var pBase, var pOff] } pIntr
                && SemanticConstants.TryInt64(pOff, out var intrOff)
                && TryExtractLocalPlusOffset(pBase, localDefs, multiDefs, out baseLocalId, out var pInnerOff))
            {
                offset = pInnerOff + (pIntr.Name is "ptr.subtract" or "arm64.sub" ? -intrOff : intrOff);
                return true;
            }

            return false;
        }

        var rewritten = new Dictionary<int, SemanticBlock>();
        var splitCount = 0;

        foreach (var boxBlock in method.Blocks)
        {
            if (rewritten.ContainsKey(boxBlock.Id)
                || boxBlock.Statements.Length == 0
                || !predecessors.TryGetValue(boxBlock.Id, out var preds)
                || preds.Count < 2
                || preds.Distinct().Count() != preds.Count
                || preds.Any(rewritten.ContainsKey)
                || boxBlock.Statements[^1] is not (SemanticStatement.Return or SemanticStatement.Branch))
            {
                continue;
            }

            int? klassLocalId = null;
            SemanticExpression? payloadArg = null;
            var blockLocalDefs = new Dictionary<int, SemanticExpression>(singleDefs);
            for (var i = 0; i < boxBlock.Statements.Length; i++)
            {
                var st = boxBlock.Statements[i];
                var foundBox = SemanticExpressionWalk.All(st)
                    .OfType<SemanticExpression.RuntimeIntrinsic>()
                    .FirstOrDefault(ri => ri is { Operation: RuntimeOperation.Box, Arguments: [SemanticExpression.Local, _] });
                if (foundBox is { Arguments: [SemanticExpression.Local kLoc, var pArg] }
                    && allAssigns.TryGetValue(kLoc.Id, out var kDefs)
                    && kDefs.Count >= 2)
                {
                    klassLocalId = kLoc.Id;
                    payloadArg = pArg;
                    break;
                }

                if (st is SemanticStatement.Assign { Target: SemanticExpression.Local tLoc, Value: var tVal })
                {
                    blockLocalDefs[tLoc.Id] = tVal;
                }
            }

            if (klassLocalId is not { } targetKlassId || payloadArg is null)
            {
                continue;
            }

            // Guard against unsound splitting across multiple overlapping `store.compound` / `store.unknown` writes to the payload slot.
            if (TryExtractLocalPlusOffset(payloadArg, blockLocalDefs, allAssigns, out var payloadBaseId, out var payloadOffset))
            {
                var overlappingWrites = 0;
                foreach (var st in SemanticMethodWalk.AllStatements(method))
                {
                    if (st is not SemanticStatement.StoreIntrinsic { Name: "store.unknown" or "store.compound", Arguments.Length: >= 2 } store)
                    {
                        continue;
                    }

                    var addrIdx = store.KnownAddressStart ?? (store.ValueCount > 0 && store.ValueCount < store.Arguments.Length ? store.ValueCount : 1);
                    if (addrIdx >= store.Arguments.Length
                        || !TryExtractLocalPlusOffset(store.Arguments[addrIdx], singleDefs, allAssigns, out var storeBaseId, out var baseDisp)
                        || storeBaseId != payloadBaseId)
                    {
                        continue;
                    }

                    var extraDisp = 0L;
                    if (addrIdx + 1 < store.Arguments.Length && !SemanticConstants.TryInt64(store.Arguments[addrIdx + 1], out extraDisp))
                    {
                        overlappingWrites = 2;
                        break;
                    }

                    var storeStart = baseDisp + extraDisp;
                    var storeWidth = store.AccessWidth > 0 ? store.AccessWidth : (store.Name == "store.compound" ? 16 : 8);
                    if (storeStart < payloadOffset + 8 && payloadOffset < storeStart + storeWidth)
                    {
                        overlappingWrites++;
                        if (overlappingWrites >= 2)
                        {
                            break;
                        }
                    }
                }

                if (overlappingWrites >= 2)
                {
                    continue;
                }
            }

            var armTokens = new Dictionary<int, SemanticExpression.RuntimeIntrinsic>(preds.Count);
            var validPreds = true;
            foreach (var predId in preds)
            {
                if (!blocks.TryGetValue(predId, out var predBlk)
                    || predBlk.Statements.IsDefaultOrEmpty
                    || predBlk.Statements[^1] is not SemanticStatement.Branch { TargetBlock: var bt }
                    || bt != boxBlock.Id
                    || !predBlk.ExceptionSuccessors.SequenceEqual(boxBlock.ExceptionSuccessors))
                {
                    validPreds = false;
                    break;
                }

                SemanticExpression.RuntimeIntrinsic? token = null;
                for (var idx = predBlk.Statements.Length - 2; idx >= 0; idx--)
                {
                    if (predBlk.Statements[idx] is SemanticStatement.Assign { Target: SemanticExpression.Local tLoc, Value: var rhs }
                        && tLoc.Id == targetKlassId)
                    {
                        if (rhs is SemanticExpression.RuntimeIntrinsic { Name: var tn } tIntr
                            && (tn.StartsWith("metadata.type:", StringComparison.Ordinal) || tn.StartsWith("typeof:", StringComparison.Ordinal)))
                        {
                            token = tIntr;
                        }

                        break;
                    }
                }

                if (token is null)
                {
                    validPreds = false;
                    break;
                }

                armTokens[predId] = token;
            }

            if (!validPreds || armTokens.Values.Select(t => (t.Name, t.UsageType)).Distinct().Count() < 2)
            {
                continue;
            }

            foreach (var predId in preds)
            {
                var predBlk = blocks[predId];
                var armToken = armTokens[predId];
                var renameMap = new Dictionary<int, int>();
                foreach (var st in boxBlock.Statements)
                {
                    if (st is SemanticStatement.Assign { Target: SemanticExpression.Local defLoc } && defLoc.Id != targetKlassId)
                    {
                        renameMap.TryAdd(defLoc.Id, nextLocalId++);
                    }
                }

                var builder = ImmutableArray.CreateBuilder<SemanticStatement>(predBlk.Statements.Length - 1 + boxBlock.Statements.Length);
                for (var idx = 0; idx < predBlk.Statements.Length - 1; idx++)
                {
                    builder.Add(predBlk.Statements[idx]);
                }

                foreach (var st in boxBlock.Statements)
                {
                    var mapped = SemanticExpressionRewrite.StatementReads(st, expr =>
                    {
                        if (expr is SemanticExpression.Local loc)
                        {
                            if (loc.Id == targetKlassId)
                            {
                                return armToken;
                            }

                            if (renameMap.TryGetValue(loc.Id, out var freshId))
                            {
                                return loc with { Id = freshId };
                            }
                        }

                        return expr;
                    });
                    if (mapped is SemanticStatement.Assign { Target: SemanticExpression.Local tLoc } a
                        && renameMap.TryGetValue(tLoc.Id, out var newTargetId))
                    {
                        mapped = a with { Target = tLoc with { Id = newTargetId } };
                    }

                    builder.Add(mapped);
                }

                rewritten[predId] = predBlk with { Statements = builder.ToImmutable() };
            }

            splitCount++;
        }

        return splitCount == 0
            ? (method, 0)
            : (SemanticReachability.KeepReachable(method, rewritten), splitCount);
    }

    private static (SemanticMethod Method, int Folded) FoldSealedKlassTests(
        SemanticMethod method,
        IStaticFieldLookup? staticFields,
        IInstanceFieldLookup fields)
    {
        var definitions = SemanticDefinitions.CollectSeeingThroughCopies(method);
        var folded = 0;
        var mapped = SemanticExpressionMap.Map(method, expr =>
        {
            if (RuntimeStructureQueries.TrySealedKlassTest(expr, definitions, staticFields, fields) is { } test)
            {
                folded++;
                return test;
            }

            return expr;
        });
        return folded == 0 ? (method, 0) : (mapped, folded);
    }

    private static (SemanticMethod Method, int Folded) ElideStackCanaryBranches(SemanticMethod method)
    {
        var trapBlocks = new HashSet<int>();
        foreach (var blk in method.Blocks)
        {
            if (blk.Statements.IsDefaultOrEmpty)
            {
                continue;
            }

            var first = blk.Statements[0];
            var isStackChkFail = first switch
            {
                SemanticStatement.Expression { Value: SemanticExpression.RuntimeIntrinsic { Name: var name } } =>
                    name.Contains("__stack_chk_fail", StringComparison.Ordinal),
                SemanticStatement.Expression { Value: SemanticExpression.Call { DisplayName: var dName } } =>
                    dName.Contains("__stack_chk_fail", StringComparison.Ordinal),
                _ => false
            };
            if (isStackChkFail)
            {
                trapBlocks.Add(blk.Id);
            }
        }

        if (trapBlocks.Count == 0)
        {
            return (method, 0);
        }

        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var blk in method.Blocks)
        {
            if (blk.Statements.IsDefaultOrEmpty
                || blk.Statements[^1] is not SemanticStatement.ConditionalBranch cb)
            {
                continue;
            }

            var trueTrap = trapBlocks.Contains(cb.TrueBlock);
            var falseTrap = trapBlocks.Contains(cb.FalseBlock);
            if (trueTrap == falseTrap)
            {
                continue;
            }

            var survivor = trueTrap ? cb.FalseBlock : cb.TrueBlock;
            var builder = blk.Statements.ToBuilder();
            builder[^1] = new SemanticStatement.Branch(survivor, cb.Evidence);
            rewritten[blk.Id] = blk with { Statements = builder.ToImmutable() };
        }

        return rewritten.Count == 0
            ? (method, 0)
            : (SemanticReachability.KeepReachable(method, rewritten), rewritten.Count);
    }

    internal static SemanticMethod ClearUnsplitNonStackHiddenMethodInfo(SemanticMethod method) =>
        SemanticExpressionMap.Map(method, expr =>
            expr is SemanticExpression.Call { HiddenMethodInfo: not null, RuntimeMethodStackOffset: null } call
                ? call with { HiddenMethodInfo = null }
                : expr);

    private static (SemanticMethod Method, int Split) SplitPhiRgctxSlotLoads(SemanticMethod method)
    {
        if (method.Blocks.Count < 3)
        {
            return (method, 0);
        }

        var blocks = method.Blocks.ToDictionary(b => b.Id);
        var predecessors = SemanticFlow.Predecessors(method);
        var assignCounts = new Dictionary<int, int>();
        var nextLocalId = 1;
        foreach (var st in SemanticMethodWalk.AllStatements(method))
        {
            if (st is SemanticStatement.Assign { Target: SemanticExpression.Local tgt })
            {
                assignCounts[tgt.Id] = assignCounts.GetValueOrDefault(tgt.Id) + 1;
            }

            foreach (var loc in SemanticExpressionWalk.All(st).OfType<SemanticExpression.Local>())
            {
                if (loc.Id >= nextLocalId)
                {
                    nextLocalId = loc.Id + 1;
                }
            }
        }

        var rewritten = new Dictionary<int, SemanticBlock>();
        var splitCount = 0;
        foreach (var joinBlock in method.Blocks)
        {
            if (rewritten.ContainsKey(joinBlock.Id)
                || joinBlock.Statements.IsDefaultOrEmpty
                || joinBlock.Statements.Length > 12
                || !predecessors.TryGetValue(joinBlock.Id, out var preds)
                || preds.Count < 2
                || preds.Distinct().Count() != preds.Count
                || preds.Any(rewritten.ContainsKey)
                || joinBlock.Statements[^1] is not (SemanticStatement.Return or SemanticStatement.Branch or SemanticStatement.Throw))
            {
                continue;
            }

            int? slotLocalId = null;
            var writtenBefore = new HashSet<int>();
            foreach (var st in joinBlock.Statements)
            {
                var foundRgctx = SemanticExpressionWalk.All(st)
                    .OfType<SemanticExpression.RuntimeIntrinsic>()
                    .FirstOrDefault(ri => ri is { Operation: RuntimeOperation.Rgctx, Arguments: [_, SemanticExpression.Local sLoc, ..] }
                        && !writtenBefore.Contains(sLoc.Id)
                        && assignCounts.GetValueOrDefault(sLoc.Id) >= 2);
                if (foundRgctx is { Arguments: [_, SemanticExpression.Local slotLoc, ..] })
                {
                    slotLocalId = slotLoc.Id;
                    break;
                }

                if (st is SemanticStatement.Assign { Target: SemanticExpression.Local defLoc })
                {
                    writtenBefore.Add(defLoc.Id);
                }
            }

            if (slotLocalId is not { } targetSlotId)
            {
                continue;
            }

            var armSlots = new Dictionary<int, SemanticExpression.Constant>(preds.Count);
            var valid = true;
            foreach (var predId in preds)
            {
                if (!blocks.TryGetValue(predId, out var predBlk)
                    || predBlk.Statements.IsDefaultOrEmpty
                    || predBlk.Statements[^1] is not SemanticStatement.Branch { TargetBlock: var bt }
                    || bt != joinBlock.Id
                    || !predBlk.ExceptionSuccessors.SequenceEqual(joinBlock.ExceptionSuccessors))
                {
                    valid = false;
                    break;
                }

                SemanticExpression.Constant? slotConst = null;
                for (var idx = predBlk.Statements.Length - 2; idx >= 0; idx--)
                {
                    if (predBlk.Statements[idx] is SemanticStatement.Assign { Target: SemanticExpression.Local tLoc, Value: var rhs }
                        && tLoc.Id == targetSlotId)
                    {
                        if (rhs is SemanticExpression.Constant c && SemanticConstants.TryInt64(c, out var cVal) && cVal >= 0)
                        {
                            slotConst = c;
                        }

                        break;
                    }
                }

                if (slotConst is null)
                {
                    valid = false;
                    break;
                }

                armSlots[predId] = slotConst;
            }

            if (!valid || armSlots.Values.Select(c => SemanticConstants.TryInt64(c, out var v) ? v : -1L).Distinct().Count() < 2)
            {
                continue;
            }

            foreach (var predId in preds)
            {
                var predBlk = blocks[predId];
                var slotConst = armSlots[predId];
                var renameMap = new Dictionary<int, int>();
                foreach (var st in joinBlock.Statements)
                {
                    if (st is SemanticStatement.Assign { Target: SemanticExpression.Local defLoc } && defLoc.Id != targetSlotId)
                    {
                        renameMap.TryAdd(defLoc.Id, nextLocalId++);
                    }
                }

                var builder = ImmutableArray.CreateBuilder<SemanticStatement>(predBlk.Statements.Length - 1 + joinBlock.Statements.Length);
                for (var idx = 0; idx < predBlk.Statements.Length - 1; idx++)
                {
                    builder.Add(predBlk.Statements[idx]);
                }

                foreach (var st in joinBlock.Statements)
                {
                    var mapped = SemanticExpressionRewrite.StatementReads(st, expr =>
                    {
                        if (expr is SemanticExpression.Local loc)
                        {
                            if (loc.Id == targetSlotId)
                            {
                                return slotConst;
                            }

                            if (renameMap.TryGetValue(loc.Id, out var freshId))
                            {
                                return loc with { Id = freshId };
                            }
                        }

                        return expr;
                    });
                    if (mapped is SemanticStatement.Assign { Target: SemanticExpression.Local tLoc } a
                        && renameMap.TryGetValue(tLoc.Id, out var newTargetId))
                    {
                        mapped = a with { Target = tLoc with { Id = newTargetId } };
                    }

                    builder.Add(mapped);
                }

                rewritten[predId] = predBlk with { Statements = builder.ToImmutable() };
            }

            splitCount++;
        }

        return splitCount == 0
            ? (method, 0)
            : (SemanticReachability.KeepReachable(method, rewritten), splitCount);
    }

    internal static (SemanticMethod Method, int Split) SplitSunkCalls(SemanticMethod method)
    {
        if (method.Blocks.Count < 3)
        {
            return (method, 0);
        }

        var blocks = method.Blocks.ToDictionary(b => b.Id);
        var predecessors = SemanticFlow.Predecessors(method);
        var singleDefs = SemanticDefinitions.Collect(method);
        var assignCounts = new Dictionary<int, int>();
        var allAssigns = new Dictionary<int, List<SemanticExpression>>();
        var nextBlockId = method.Blocks.Max(b => b.Id) + 1;

        foreach (var st in SemanticMethodWalk.AllStatements(method))
        {
            if (st is SemanticStatement.Assign { Target: SemanticExpression.Local tgt, Value: var rhs })
            {
                assignCounts[tgt.Id] = assignCounts.GetValueOrDefault(tgt.Id) + 1;
                if (!allAssigns.TryGetValue(tgt.Id, out var list))
                {
                    allAssigns[tgt.Id] = list = [];
                }

                list.Add(rhs);
            }
        }

        var rewritten = new Dictionary<int, SemanticBlock>();
        var addedBlocks = new List<SemanticBlock>();
        var splitCount = 0;

        foreach (var joinBlock in method.Blocks)
        {
            if (rewritten.ContainsKey(joinBlock.Id)
                || joinBlock.Statements.IsDefaultOrEmpty
                || !predecessors.TryGetValue(joinBlock.Id, out var preds)
                || preds.Count < 2
                || preds.Distinct().Count() != preds.Count
                || preds.Any(rewritten.ContainsKey))
            {
                continue;
            }

            var firstStmt = joinBlock.Statements[0];
            var isTailReturn = joinBlock.Statements.Length == 1 && firstStmt is SemanticStatement.Return;

            // 1) Sunk indirect vtable-slot call: `call.indirect(..., targetLocal)`
            var indirectCall = firstStmt switch
            {
                SemanticStatement.Expression { Value: SemanticExpression.RuntimeIntrinsic { Name: "call.indirect" } c } => c,
                SemanticStatement.Return { Value: SemanticExpression.RuntimeIntrinsic { Name: "call.indirect" } c } when isTailReturn => c,
                _ => null
            };
            if (indirectCall is { Arguments: [.., SemanticExpression.Local targetLocal] }
                && assignCounts.GetValueOrDefault(targetLocal.Id) >= 2
                && TrySplitVtableSlotIndirectCall(joinBlock, firstStmt, isTailReturn, targetLocal.Id, preds, blocks, predecessors, rewritten))
            {
                splitCount++;
                continue;
            }

            // 2) Sunk direct Call on phi of structured addresses (receiver or byref argument)
            var directCall = firstStmt switch
            {
                SemanticStatement.Assign { Target: SemanticExpression.Local, Value: SemanticExpression.Call { Dispatch: CallDispatch.Direct } c }
                    when joinBlock.Statements.Length >= 2 => c,
                SemanticStatement.Expression { Value: SemanticExpression.Call { Dispatch: CallDispatch.Direct } c } => c,
                SemanticStatement.Return { Value: SemanticExpression.Call { Dispatch: CallDispatch.Direct } c } when isTailReturn => c,
                _ => null
            };
            if (directCall is not null
                && TrySplitDirectAddressPhiCall(joinBlock, firstStmt, isTailReturn, directCall, preds, blocks, assignCounts, rewritten))
            {
                splitCount++;
                continue;
            }

            // 3) Sunk Box on phi of stack slots and/or classes (including copied class phis & relay blocks)
            var boxIntrinsic = firstStmt switch
            {
                SemanticStatement.Assign { Target: SemanticExpression.Local, Value: SemanticExpression.RuntimeIntrinsic { Operation: RuntimeOperation.Box, Arguments.Length: 2 } b }
                    when joinBlock.Statements.Length >= 2 => b,
                SemanticStatement.Return { Value: SemanticExpression.RuntimeIntrinsic { Operation: RuntimeOperation.Box, Arguments.Length: 2 } b } when isTailReturn => b,
                _ => null
            };
            if (boxIntrinsic is not null
                && TrySplitSunkBox(joinBlock, firstStmt, isTailReturn, boxIntrinsic, preds, blocks, predecessors, singleDefs, allAssigns, method, rewritten, addedBlocks, ref nextBlockId))
            {
                splitCount++;
            }
        }

        if (splitCount == 0)
        {
            return (method, 0);
        }

        var updatedBlocks = method.Blocks.Select(b => rewritten.GetValueOrDefault(b.Id, b)).Concat(addedBlocks);
        return (SemanticReachability.KeepReachable(SemanticReachability.WithBlocks(method, updatedBlocks), new Dictionary<int, SemanticBlock>()), splitCount);
    }

    private static bool TrySplitVtableSlotIndirectCall(
        SemanticBlock joinBlock,
        SemanticStatement callStmt,
        bool isTailReturn,
        int targetLocalId,
        IReadOnlyList<int> preds,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, List<int>> predecessors,
        Dictionary<int, SemanticBlock> rewritten)
    {
        foreach (var predId in preds)
        {
            if (!blocks.TryGetValue(predId, out var predBlk)
                || predBlk.Statements.IsDefaultOrEmpty
                || predBlk.Statements[^1] is not SemanticStatement.Branch { TargetBlock: var bt }
                || bt != joinBlock.Id
                || !predBlk.ExceptionSuccessors.SequenceEqual(joinBlock.ExceptionSuccessors))
            {
                return false;
            }

            if (HasSlotLoadAssignment(predBlk, targetLocalId))
            {
                continue;
            }

            // Allow empty edge block `[Branch(join)]` whose sole predecessor defines `targetLocal` via a slot load.
            if (predBlk.Statements.Length == 1
                && predecessors.TryGetValue(predId, out var upPreds)
                && upPreds.Count == 1
                && blocks.TryGetValue(upPreds[0], out var upBlk)
                && HasSlotLoadAssignment(upBlk, targetLocalId))
            {
                continue;
            }

            return false;
        }

        foreach (var predId in preds)
        {
            var predBlk = blocks[predId];
            var builder = predBlk.Statements.ToBuilder();
            if (isTailReturn)
            {
                builder[^1] = callStmt;
            }
            else
            {
                builder.Insert(builder.Count - 1, callStmt);
            }

            rewritten[predId] = predBlk with { Statements = builder.ToImmutable() };
        }

        if (!isTailReturn)
        {
            rewritten[joinBlock.Id] = joinBlock with { Statements = joinBlock.Statements.RemoveAt(0) };
        }

        return true;

        static bool HasSlotLoadAssignment(SemanticBlock blk, int localId)
        {
            for (var i = blk.Statements.Length - 2; i >= 0; i--)
            {
                if (blk.Statements[i] is SemanticStatement.Assign { Target: SemanticExpression.Local tLoc, Value: var rhs }
                    && tLoc.Id == localId)
                {
                    return rhs is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound_part", Arguments.Length: >= 2 };
                }
            }

            return false;
        }
    }

    private static bool TrySplitDirectAddressPhiCall(
        SemanticBlock joinBlock,
        SemanticStatement callStmt,
        bool isTailReturn,
        SemanticExpression.Call call,
        IReadOnlyList<int> preds,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, int> assignCounts,
        Dictionary<int, SemanticBlock> rewritten)
    {
        var candidates = new List<int>();
        if (call.Receiver is SemanticExpression.Local rLoc && assignCounts.GetValueOrDefault(rLoc.Id) >= 2)
        {
            candidates.Add(rLoc.Id);
        }

        for (var i = 0; i < call.Arguments.Length; i++)
        {
            if (call.Arguments[i] is SemanticExpression.Local aLoc
                && assignCounts.GetValueOrDefault(aLoc.Id) >= 2
                && ((!call.ParameterTypes.IsDefaultOrEmpty && i < call.ParameterTypes.Length && call.ParameterTypes[i] is TypeConstraint.ManagedByRef)
                    || aLoc.Type is TypeConstraint.ManagedByRef)
                && !candidates.Contains(aLoc.Id))
            {
                candidates.Add(aLoc.Id);
            }
        }

        foreach (var addrLocalId in candidates)
        {
            var armAddresses = new Dictionary<int, SemanticExpression>(preds.Count);
            var valid = true;
            foreach (var predId in preds)
            {
                if (!blocks.TryGetValue(predId, out var predBlk)
                    || predBlk.Statements.IsDefaultOrEmpty
                    || predBlk.Statements[^1] is not SemanticStatement.Branch { TargetBlock: var bt }
                    || bt != joinBlock.Id
                    || !predBlk.ExceptionSuccessors.SequenceEqual(joinBlock.ExceptionSuccessors))
                {
                    valid = false;
                    break;
                }

                var defIdx = -1;
                SemanticExpression? armAddr = null;
                for (var i = predBlk.Statements.Length - 2; i >= 0; i--)
                {
                    if (predBlk.Statements[i] is SemanticStatement.Assign { Target: SemanticExpression.Local tLoc, Value: var rhs }
                        && tLoc.Id == addrLocalId)
                    {
                        defIdx = i;
                        armAddr = rhs;
                        break;
                    }
                }

                if (armAddr is null || !IsMemoryFreeComputedAddress(armAddr) || ClobberedAfter(predBlk, defIdx + 1, armAddr))
                {
                    valid = false;
                    break;
                }

                armAddresses[predId] = armAddr;
            }

            if (!valid)
            {
                continue;
            }

            foreach (var predId in preds)
            {
                var predBlk = blocks[predId];
                var armAddr = armAddresses[predId];
                var armCallStmt = SemanticExpressionRewrite.StatementReads(callStmt, expr =>
                    expr is SemanticExpression.Local loc && loc.Id == addrLocalId ? armAddr : expr);
                var builder = predBlk.Statements.ToBuilder();
                if (isTailReturn)
                {
                    builder[^1] = armCallStmt;
                }
                else
                {
                    builder.Insert(builder.Count - 1, armCallStmt);
                }

                rewritten[predId] = predBlk with { Statements = builder.ToImmutable() };
            }

            if (!isTailReturn)
            {
                rewritten[joinBlock.Id] = joinBlock with { Statements = joinBlock.Statements.RemoveAt(0) };
            }

            return true;
        }

        return false;
    }

    private static bool IsMemoryFreeComputedAddress(SemanticExpression expr) => expr switch
    {
        SemanticExpression.Local { PreferredName: "sp" or "fp" or "x29" } => true,
        SemanticExpression.AddressOf { Target: SemanticExpression.Local or SemanticExpression.Parameter } => true,
        SemanticExpression.Binary { Operator: "+" or "-" or "add" or "sub", Left: var l, Right: var r } =>
            (SemanticConstants.TryInt64(l, out _) && IsPureAddressBase(r))
            || (SemanticConstants.TryInt64(r, out _) && IsPureAddressBase(l)),
        SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" or "ptr.sub" or "ptr.subtract" or "arm64.add" or "arm64.sub", Arguments: [var a, var b] } =>
            (SemanticConstants.TryInt64(a, out _) && IsPureAddressBase(b))
            || (SemanticConstants.TryInt64(b, out _) && IsPureAddressBase(a)),
        _ => false
    };

    private static bool IsPureAddressBase(SemanticExpression expr) => expr switch
    {
        SemanticExpression.Local or SemanticExpression.Parameter => true,
        SemanticExpression.Unary { Operator: "cast" or "copy", Operand: var inner } => IsPureAddressBase(inner),
        SemanticExpression.Binary { Operator: "+" or "-" or "add" or "sub", Left: var l, Right: var r } =>
            (SemanticConstants.TryInt64(l, out _) && IsPureAddressBase(r))
            || (SemanticConstants.TryInt64(r, out _) && IsPureAddressBase(l)),
        _ => false
    };

    private static bool ClobberedAfter(SemanticBlock blk, int startIdx, SemanticExpression expr)
    {
        var readLocals = SemanticExpressionWalk.All(expr).OfType<SemanticExpression.Local>().Select(l => l.Id).ToHashSet();
        if (readLocals.Count == 0)
        {
            return false;
        }

        for (var i = startIdx; i < blk.Statements.Length - 1; i++)
        {
            if (blk.Statements[i] is SemanticStatement.Assign { Target: SemanticExpression.Local defLoc }
                && readLocals.Contains(defLoc.Id))
            {
                return true;
            }
        }

        return false;
    }

    private sealed record SunkBoxArmPlan(
        int ArmBlockId,
        SemanticExpression KlassExpr,
        SemanticExpression PayloadExpr,
        IReadOnlyDictionary<int, SemanticExpression.RuntimeIntrinsic>? SplitByPredecessor);

    private static bool TrySplitSunkBox(
        SemanticBlock joinBlock,
        SemanticStatement boxStmt,
        bool isTailReturn,
        SemanticExpression.RuntimeIntrinsic boxIntr,
        IReadOnlyList<int> directPreds,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, List<int>> predecessors,
        IReadOnlyDictionary<int, SemanticExpression> singleDefs,
        IReadOnlyDictionary<int, List<SemanticExpression>> allAssigns,
        SemanticMethod method,
        Dictionary<int, SemanticBlock> rewritten,
        List<SemanticBlock> addedBlocks,
        ref int nextBlockId)
    {
        var rawKlass = boxIntr.Arguments[0];
        var rawPayload = boxIntr.Arguments[1];

        // If the payload resolves globally to a single fixed frame slot across all paths, respect the overlapping-writes guard.
        if (TryExtractFixedFrameSlot(rawPayload, singleDefs, allAssigns, out var fixedBaseId, out var fixedOffset))
        {
            var overlapping = 0;
            foreach (var st in SemanticMethodWalk.AllStatements(method))
            {
                if (st is not SemanticStatement.StoreIntrinsic { Name: "store.unknown" or "store.compound", Arguments.Length: >= 2 } store)
                {
                    continue;
                }

                var addrIdx = store.KnownAddressStart ?? (store.ValueCount > 0 && store.ValueCount < store.Arguments.Length ? store.ValueCount : 1);
                if (addrIdx >= store.Arguments.Length
                    || !TryExtractFixedFrameSlot(store.Arguments[addrIdx], singleDefs, allAssigns, out var sBase, out var sDisp)
                    || sBase != fixedBaseId)
                {
                    continue;
                }

                var extra = 0L;
                if (addrIdx + 1 < store.Arguments.Length && !SemanticConstants.TryInt64(store.Arguments[addrIdx + 1], out extra))
                {
                    overlapping = 2;
                    break;
                }

                var start = sDisp + extra;
                var width = store.AccessWidth > 0 ? store.AccessWidth : (store.Name == "store.compound" ? 16 : 8);
                if (start < fixedOffset + 8 && fixedOffset < start + width && ++overlapping >= 2)
                {
                    return false;
                }
            }
        }

        var plans = new List<SunkBoxArmPlan>();
        var queue = new Stack<(int PredId, SemanticExpression Klass, SemanticExpression Payload, int Depth)>();
        foreach (var p in directPreds)
        {
            queue.Push((p, rawKlass, rawPayload, 0));
        }

        var visitedArms = new HashSet<int>();
        while (queue.TryPop(out var item))
        {
            if (item.Depth > 4
                || item.PredId == joinBlock.Id
                || rewritten.ContainsKey(item.PredId)
                || !blocks.TryGetValue(item.PredId, out var blk)
                || blk.Statements.IsDefaultOrEmpty
                || blk.Statements[^1] is not SemanticStatement.Branch
                || !blk.ExceptionSuccessors.SequenceEqual(joinBlock.ExceptionSuccessors))
            {
                return false;
            }

            var curKlass = SubstituteBlockAssignments(blk, item.Klass, singleDefs);
            var curPayload = SubstituteBlockAssignments(blk, item.Payload, singleDefs);

            // Pure register-setup relay block (no stores/calls, >= 2 predecessors): step through to its predecessors.
            var isPureRelay = blk.Statements.Take(blk.Statements.Length - 1).All(s =>
                    s is SemanticStatement.Assign { Target: SemanticExpression.Local } a
                    && !SemanticExpressionWalk.All(a.Value).Any(e => e is SemanticExpression.Call or SemanticExpression.NewObject or SemanticExpression.NewArray
                        || (e is SemanticExpression.RuntimeIntrinsic ri && (ri.Name.StartsWith("call.", StringComparison.Ordinal) || ri.Name.StartsWith("load.", StringComparison.Ordinal)))))
                && predecessors.TryGetValue(blk.Id, out var relayPreds)
                && relayPreds.Count >= 2;
            if (isPureRelay && !HasFrameStore(blk))
            {
                foreach (var rp in predecessors[blk.Id])
                {
                    queue.Push((rp, curKlass, curPayload, item.Depth + 1));
                }

                continue;
            }

            if (!visitedArms.Add(blk.Id) || !IsStackFrameAddress(curPayload))
            {
                return false;
            }

            if (IsMetadataTypeToken(curKlass, out _))
            {
                plans.Add(new SunkBoxArmPlan(blk.Id, curKlass, curPayload, null));
                continue;
            }

            if (curKlass is SemanticExpression.Local kLoc
                && predecessors.TryGetValue(blk.Id, out var upPreds)
                && upPreds.Count >= 1)
            {
                var perPred = new Dictionary<int, SemanticExpression.RuntimeIntrinsic>(upPreds.Count);
                var allUpTokens = true;
                foreach (var upId in upPreds)
                {
                    if (!blocks.TryGetValue(upId, out var upBlk)
                        || rewritten.ContainsKey(upId)
                        || !upBlk.ExceptionSuccessors.SequenceEqual(blk.ExceptionSuccessors)
                        || SubstituteBlockAssignments(upBlk, kLoc, singleDefs) is not SemanticExpression kUp
                        || !IsMetadataTypeToken(kUp, out var upToken))
                    {
                        allUpTokens = false;
                        break;
                    }

                    perPred[upId] = upToken;
                }

                if (!allUpTokens)
                {
                    return false;
                }

                if (perPred.Values.Select(t => (t.Name, t.UsageType)).Distinct().Count() == 1)
                {
                    plans.Add(new SunkBoxArmPlan(blk.Id, perPred.Values.First(), curPayload, null));
                }
                else
                {
                    // Verify `blk` can be safely cloned per predecessor (single-entry from `upPreds`).
                    plans.Add(new SunkBoxArmPlan(blk.Id, curKlass, curPayload, perPred));
                }

                continue;
            }

            return false;
        }

        if (plans.Count < 2)
        {
            return false;
        }

        // Require genuine specialization across arms (either distinct payload addresses or distinct classes).
        var distinctClasses = plans
            .SelectMany(p => p.SplitByPredecessor is { } map ? map.Values : [(SemanticExpression.RuntimeIntrinsic)p.KlassExpr])
            .Select(t => (t.Name, t.UsageType))
            .Distinct()
            .Count();
        var distinctPayloads = plans
            .Select(p => SemanticDump.Expression(p.PayloadExpr))
            .Distinct(StringComparer.Ordinal)
            .Count();
        if (distinctClasses < 2 && distinctPayloads < 2)
        {
            return false;
        }

        SemanticStatement BuildArmBoxStmt(SemanticExpression armKlass, SemanticExpression armPayload)
        {
            var newBox = boxIntr with { Arguments = [armKlass, armPayload] };
            return boxStmt switch
            {
                SemanticStatement.Assign a => a with { Value = newBox },
                SemanticStatement.Return r => r with { Value = newBox },
                _ => boxStmt
            };
        }

        foreach (var plan in plans)
        {
            var armBlk = blocks[plan.ArmBlockId];
            if (plan.SplitByPredecessor is null)
            {
                var builder = armBlk.Statements.ToBuilder();
                var armBoxStmt = BuildArmBoxStmt(plan.KlassExpr, plan.PayloadExpr);
                if (isTailReturn)
                {
                    builder[^1] = armBoxStmt;
                }
                else
                {
                    builder.Insert(builder.Count - 1, armBoxStmt);
                    builder[^1] = new SemanticStatement.Branch(joinBlock.Id, armBlk.Statements[^1].Evidence);
                }

                rewritten[plan.ArmBlockId] = armBlk with { Statements = builder.ToImmutable() };
            }
            else
            {
                foreach (var (upId, upToken) in plan.SplitByPredecessor)
                {
                    var cloneId = nextBlockId++;
                    var cloneBuilder = armBlk.Statements.ToBuilder();
                    var armBoxStmt = BuildArmBoxStmt(upToken, plan.PayloadExpr);
                    if (isTailReturn)
                    {
                        cloneBuilder[^1] = armBoxStmt;
                    }
                    else
                    {
                        cloneBuilder.Insert(cloneBuilder.Count - 1, armBoxStmt);
                        cloneBuilder[^1] = new SemanticStatement.Branch(joinBlock.Id, armBlk.Statements[^1].Evidence);
                    }

                    addedBlocks.Add(new SemanticBlock(cloneId, cloneBuilder.ToImmutable(), armBlk.ExceptionSuccessors));

                    var upBlk = rewritten.GetValueOrDefault(upId, blocks[upId]);
                    var upBuilder = upBlk.Statements.ToBuilder();
                    upBuilder[^1] = RedirectTerminator(upBuilder[^1], plan.ArmBlockId, cloneId);
                    rewritten[upId] = upBlk with { Statements = upBuilder.ToImmutable() };
                }
            }
        }

        if (!isTailReturn)
        {
            rewritten[joinBlock.Id] = joinBlock with { Statements = joinBlock.Statements.RemoveAt(0) };
        }

        return true;

        static bool HasFrameStore(SemanticBlock blk) =>
            blk.Statements.Any(s => s is SemanticStatement.StoreIntrinsic);

        static bool IsMetadataTypeToken(SemanticExpression expr, out SemanticExpression.RuntimeIntrinsic token)
        {
            if (expr is SemanticExpression.RuntimeIntrinsic { Name: var name } intr
                && (name.StartsWith("metadata.type:", StringComparison.Ordinal) || name.StartsWith("typeof:", StringComparison.Ordinal)))
            {
                token = intr;
                return true;
            }

            token = null!;
            return false;
        }

        static bool IsStackFrameAddress(SemanticExpression expr) => expr switch
        {
            SemanticExpression.Local { PreferredName: "sp" or "fp" or "x29" } => true,
            SemanticExpression.Binary { Operator: "+" or "-" or "add" or "sub", Left: var l, Right: var r } =>
                (SemanticConstants.TryInt64(l, out _) && IsStackFrameAddress(r))
                || (SemanticConstants.TryInt64(r, out _) && IsStackFrameAddress(l)),
            SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" or "ptr.sub" or "ptr.subtract" or "arm64.add" or "arm64.sub", Arguments: [var a, var b] } =>
                (SemanticConstants.TryInt64(a, out _) && IsStackFrameAddress(b))
                || (SemanticConstants.TryInt64(b, out _) && IsStackFrameAddress(a)),
            _ => false
        };

        static SemanticExpression SubstituteBlockAssignments(
            SemanticBlock blk,
            SemanticExpression expr,
            IReadOnlyDictionary<int, SemanticExpression> singleDefs)
        {
            var localMap = new Dictionary<int, SemanticExpression>();
            for (var i = 0; i < blk.Statements.Length - 1; i++)
            {
                if (blk.Statements[i] is SemanticStatement.Assign { Target: SemanticExpression.Local tLoc, Value: var rhs })
                {
                    localMap[tLoc.Id] = SemanticExpressionRewrite.Expression(rhs, n =>
                        n is SemanticExpression.Local l && localMap.TryGetValue(l.Id, out var prev) ? prev : n);
                }
            }

            var current = expr;
            for (var depth = 0; depth < 6; depth++)
            {
                var next = SemanticExpressionRewrite.Expression(current, n =>
                {
                    if (n is SemanticExpression.Local l)
                    {
                        if (localMap.TryGetValue(l.Id, out var bVal))
                        {
                            return bVal;
                        }

                        if (singleDefs.TryGetValue(l.Id, out var sVal))
                        {
                            return sVal;
                        }
                    }

                    return n;
                });
                if (ReferenceEquals(next, current))
                {
                    break;
                }

                current = next;
            }

            return current;
        }

        static SemanticStatement RedirectTerminator(SemanticStatement term, int oldTarget, int newTarget) => term switch
        {
            SemanticStatement.Branch b when b.TargetBlock == oldTarget => b with { TargetBlock = newTarget },
            SemanticStatement.ConditionalBranch cb => cb with
            {
                TrueBlock = cb.TrueBlock == oldTarget ? newTarget : cb.TrueBlock,
                FalseBlock = cb.FalseBlock == oldTarget ? newTarget : cb.FalseBlock
            },
            _ => term
        };

        static bool TryExtractFixedFrameSlot(
            SemanticExpression expr,
            IReadOnlyDictionary<int, SemanticExpression> localDefs,
            IReadOnlyDictionary<int, List<SemanticExpression>> multiDefs,
            out int baseLocalId,
            out long offset)
        {
            baseLocalId = -1;
            offset = 0;
            var cur = JointAnalysisState.PeelAddressCasts(expr);
            for (var depth = 0; depth < 8 && cur is SemanticExpression.Local loc; depth++)
            {
                if (localDefs.TryGetValue(loc.Id, out var def))
                {
                    cur = JointAnalysisState.PeelAddressCasts(def);
                    continue;
                }

                if (multiDefs.TryGetValue(loc.Id, out var defs) && defs.Count > 1)
                {
                    if (defs.All(d => SemanticDefinitions.StructurallyEqual(d, defs[0])))
                    {
                        cur = JointAnalysisState.PeelAddressCasts(defs[0]);
                        continue;
                    }

                    return false;
                }

                baseLocalId = loc.Id;
                offset = 0;
                return true;
            }

            if (cur is SemanticExpression.Binary { Operator: "+" or "add" or "-" or "sub", Left: var bLeft, Right: var bRight })
            {
                if (SemanticConstants.TryInt64(bRight, out var binOff) && TryExtractFixedFrameSlot(bLeft, localDefs, multiDefs, out baseLocalId, out var innerOff))
                {
                    offset = innerOff + (cur is SemanticExpression.Binary { Operator: "-" or "sub" } ? -binOff : binOff);
                    return true;
                }

                if (cur is SemanticExpression.Binary { Operator: "+" or "add" }
                    && SemanticConstants.TryInt64(bLeft, out var leftOff)
                    && TryExtractFixedFrameSlot(bRight, localDefs, multiDefs, out baseLocalId, out var rightInner))
                {
                    offset = rightInner + leftOff;
                    return true;
                }
            }

            if (cur is SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" or "ptr.sub" or "ptr.subtract" or "arm64.add" or "arm64.sub", Arguments: [var pBase, var pOff] } pIntr
                && SemanticConstants.TryInt64(pOff, out var intrOff)
                && TryExtractFixedFrameSlot(pBase, localDefs, multiDefs, out baseLocalId, out var pInnerOff))
            {
                offset = pInnerOff + (pIntr.Name is "ptr.subtract" or "arm64.sub" ? -intrOff : intrOff);
                return true;
            }

            return false;
        }
    }
}
