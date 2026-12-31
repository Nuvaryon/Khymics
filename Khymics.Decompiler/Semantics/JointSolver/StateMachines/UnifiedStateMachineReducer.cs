using System.Collections.Concurrent;
using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Metadata;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics.JointSolver;

public sealed record UnifiedStateMachineReduceResult(
    SemanticMethod Method,
    int ClosuresFolded,
    int AsyncFolded,
    int IteratorsFolded,
    bool StateMachineInlined);

/// <summary>
/// 第四抽象域（Domain 4）：跨过程闭包、迭代器/协程与 Async 状态机联立不动点归约器。
/// <list type="number">
/// <item>消除单发阶段墙：每个被解析出的 <c>MoveNext</c>、闭包体与 <c>&lt;&gt;m__FinallyN</c> 先经 <see cref="UnifiedJointSolver"/>
/// （Domains 1–3）与 FGS <c>field_data</c> 规范化收敛至不动点，再执行状态机/闭包图提取；</item>
/// <item>自底向上归约嵌套依赖 DAG（内层 lambda / async-lambda <c>MoveNext</c> → 显示类 → 外层 <c>MoveNext</c> → 宿主启动方法）；</item>
/// <item>内联回宿主方法后执行外层 <c>this</c>/状态机字段锚定与轻量级 <see cref="UnifiedJointSolver"/> 增量重收敛，
/// 原生吸收原先独立的捕获/未赋值字段修补与 <c>AsyncCatchAllStripping</c>。</item>
/// </list>
/// </summary>
public static class UnifiedStateMachineReducer
{
    public static UnifiedStateMachineReduceResult Reduce(
        SemanticMethod method,
        IClosureMethodResolver? closures,
        IInstanceFieldLookup? fields = null,
        Structuring.ISwitchStructureProvider? switches = null,
        JointConvergenceOptions? convergenceOptions = null,
        IncrementalJointWorklist? sharedWorklist = null,
        bool allowStandaloneIteratorMoveNext = false,
        bool forClosureInlining = false)
    {
        ArgumentNullException.ThrowIfNull(method);
        var allowStandaloneMoveNext = allowStandaloneIteratorMoveNext || forClosureInlining;

        var current = NormalizeFgsFieldData(method, fields);
        current = AnchorStandaloneStateMachineMoveNext(current, fields);
        var effectiveClosures = closures is null
            ? null
            : new ConvergingClosureResolver(closures, fields, convergenceOptions);

        var writebacks = WritebackFolding.Apply(current, fields);
        var deadReceivers = DeadReceiverFolding.Apply(writebacks.Method, fields).Method;
        var features = new SemanticFeatureTracker(deadReceivers);

        var closuresFolded = 0;
        if (features.HasAny(SemanticFeatureMask.HasClosuresOrDelegates))
        {
            var (splitEarly, splitEarlyCount) = Structuring.StructuredDelegateMethodChoicePass.SplitSelectedDelegates(features.Current);
            if (splitEarlyCount > 0)
            {
                closuresFolded += splitEarlyCount;
                features.Update(splitEarly);
            }

            if (effectiveClosures is not null || HasInlineLambda(features.Current))
            {
                var foldedClosures = DisplayClassLambdaFolding.Apply(features.Current, effectiveClosures);
                closuresFolded += foldedClosures.Folded;
                features.Update(foldedClosures.Method);
            }

            var cached = LambdaCacheCellFolding.Apply(features.Current);
            closuresFolded += cached.Folded;
            features.Update(cached.Method);
        }

        var mayHaveStateMachine = features.HasAny(SemanticFeatureMask.HasStateMachineOrEnumerator)
            || MightHostStateMachine(features.Current, fields);

        var asyncResult = mayHaveStateMachine
            ? AsyncStateMachineFolding.Apply(features.Current, effectiveClosures, fields, switches)
            : new AsyncStateMachineFoldingResult(features.Current, 0);
        features.Update(asyncResult.Method);

        var iteratorResult = mayHaveStateMachine
            && (allowStandaloneMoveNext || !IteratorStateMachineFolding.IsIteratorMoveNext(features.Current))
            ? IteratorStateMachineFolding.Apply(features.Current, effectiveClosures, switches, fields)
            : new IteratorStateMachineFoldingResult(features.Current, 0);
        features.Update(iteratorResult.Method);

        var stateMachineInlined = asyncResult.Folded > 0 || iteratorResult.Folded > 0;
        if (!stateMachineInlined)
        {
            var anchoredHost = AnchorPromotedHostReceiversAndFields(features.Current, fields);
            features.Update(anchoredHost);
        }

        var hostChanged = stateMachineInlined
            || closuresFolded > 0
            || writebacks.Folded > 0
            || !ReferenceEquals(features.Current, writebacks.Method)
            || !ReferenceEquals(current, method);

        if (!hostChanged)
        {
            return new UnifiedStateMachineReduceResult(method, 0, 0, 0, false);
        }

        if (!stateMachineInlined && closuresFolded == 0 && writebacks.Folded == 0)
        {
            return new UnifiedStateMachineReduceResult(features.Current, 0, 0, 0, false);
        }

        var host = features.Current;
        if (stateMachineInlined)
        {
            host = AnchorPromotedHostReceiversAndFields(host, fields);
        }

        var hostOptions = BuildHostNormalizationOptions(convergenceOptions, fields);
        host = UnifiedJointSolver.SolveFullConvergence(host, hostOptions, sharedWorklist).Method;

        if (stateMachineInlined)
        {
            host = AnchorPromotedHostReceiversAndFields(host, fields);
            if (iteratorResult.Folded > 0)
            {
                host = IteratorStateMachineFolding.Refine(host, null, fields);
                host = IteratorStateMachineFolding.RebindRecoveredStorage(host);
            }
        }

        features.Update(host);
        if (features.HasAny(SemanticFeatureMask.HasFrameAddress | SemanticFeatureMask.HasIndirectOrUnknownCall))
        {
            features.Update(WritebackFolding.Apply(features.Current, fields).Method);
        }

        features.Update(BaseConstructorFolding.Apply(features.Current).Method);

        if (features.HasAny(SemanticFeatureMask.HasClosuresOrDelegates))
        {
            var (splitLate, splitLateCount) = Structuring.StructuredDelegateMethodChoicePass.SplitSelectedDelegates(features.Current);
            if (splitLateCount > 0)
            {
                closuresFolded += splitLateCount;
                features.Update(splitLate);
            }

            if (effectiveClosures is not null || HasInlineLambda(features.Current))
            {
                var nestedClosures = DisplayClassLambdaFolding.Apply(features.Current, effectiveClosures);
                if (nestedClosures.Folded > 0 || !ReferenceEquals(nestedClosures.Method, features.Current))
                {
                    closuresFolded += nestedClosures.Folded;
                    var lightOptions = hostOptions with
                    {
                        IncludeHfaPacking = false,
                        IncludeStackForwarding = false
                    };
                    var reconverged = UnifiedJointSolver.SolveFullConvergence(nestedClosures.Method, lightOptions, sharedWorklist).Method;
                    features.Update(reconverged);
                }
            }

            var nestedCached = LambdaCacheCellFolding.Apply(features.Current);
            closuresFolded += nestedCached.Folded;
            features.Update(nestedCached.Method);
        }

        return new UnifiedStateMachineReduceResult(
            features.Current,
            closuresFolded,
            asyncResult.Folded,
            iteratorResult.Folded,
            stateMachineInlined);
    }

    private static JointConvergenceOptions BuildHostNormalizationOptions(
        JointConvergenceOptions? template,
        IInstanceFieldLookup? fields)
    {
        if (template is not null)
        {
            return template with
            {
                Fields = template.Fields ?? fields,
                Abi = template.Abi ?? fields as IAbiLayoutClassifier,
                IncludeFirstWord = false,
                FinalizeLateReturns = false,
                IncludeHfaPacking = true,
                ProjectCompoundParts = true,
                IncludeTypeAndAccess = true,
                IncludeDispatchAndFgs = true,
                IncludeStackForwarding = true,
                IncludeFrameRecovery = false,
                IncludeTypeHandlesAndBoxes = true,
                IncludeImplicitChecks = true
            };
        }

        return new JointConvergenceOptions(
            Fields: fields,
            Abi: fields as IAbiLayoutClassifier,
            IncludeFirstWord: false,
            FinalizeLateReturns: false,
            IncludeHfaPacking: true,
            ProjectCompoundParts: true,
            IncludeTypeAndAccess: true,
            IncludeDispatchAndFgs: true,
            IncludeStackForwarding: true,
            IncludeFrameRecovery: false,
            IncludeTypeHandlesAndBoxes: true,
            CancellationToken: DecompilerCancellation.Current)
        {
            IncludeImplicitChecks = true
        };
    }

    /// <summary>
    /// 状态机内联回宿主方法后，将未赋值却仅作为宿主实例成员接收者的 callee-saved 寄存器局部锚定为宿主 <c>this</c>，
    /// 并将残留未绑定的状态机提升字段读回绑到同名局部或宿主形参（等价吸收原独立尾置修补趟）。
    /// </summary>
    public static SemanticMethod AnchorPromotedHostReceiversAndFields(
        SemanticMethod host,
        IInstanceFieldLookup? fields)
    {
        if (host.IsStatic)
        {
            return host;
        }

        var self = host.Parameters.FirstOrDefault(p => p.Index == -1);
        if (self is null)
        {
            var ev = host.Blocks.SelectMany(b => b.Statements).Select(s => s.Evidence).FirstOrDefault() ?? EvidenceSet.Empty;
            self = new SemanticExpression.Parameter(
                -1,
                "this",
                new TypeConstraint.ManagedReference(host.Method.DeclaringType, ev),
                ev);
        }

        var assigned = new HashSet<int>();
        var spLocals = new HashSet<int>();
        foreach (var stmt in SemanticMethodWalk.AllStatements(host))
        {
            if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local target })
            {
                assigned.Add(target.Id);
            }

            foreach (var expr in SemanticExpressionWalk.All(stmt))
            {
                if (expr is SemanticExpression.Local loc
                    && loc.PreferredName is { } n
                    && (n.Equals("sp", StringComparison.OrdinalIgnoreCase)
                        || n.Equals("wsp", StringComparison.OrdinalIgnoreCase)
                        || n.Equals("fp", StringComparison.OrdinalIgnoreCase)
                        || n.Equals("x29", StringComparison.OrdinalIgnoreCase)
                        || n.StartsWith("sp#", StringComparison.Ordinal)))
                {
                    spLocals.Add(loc.Id);
                }
            }
        }

        var returnedWhole = host.ReturnType is TypeConstraint.ManagedValue
            ? host.Blocks.SelectMany(b => b.Statements)
                .OfType<SemanticStatement.Return>()
                .Select(r => r.Value switch
                {
                    SemanticExpression.Local l => (int?)l.Id,
                    SemanticExpression.RuntimeIntrinsic { Name: "load.compound" or "load.unknown", Arguments: [SemanticExpression.Local l] } => l.Id,
                    _ => null
                })
                .OfType<int>()
                .ToHashSet()
            : [];

        var hostType = host.Method.DeclaringType;
        var isCompilerClosureOrSm = DisplayClassLambdaFolding.IsStateMachineName(hostType.Name)
            || DisplayClassLambdaFolding.IsDisplayClassName(hostType.Name);
        var candidates = new HashSet<int>();
        var foreign = new HashSet<int>();

        static bool TryPointerOffsetLocal(SemanticExpression expr, out SemanticExpression.Local local, out long offset)
        {
            local = null!;
            offset = 0;
            if (expr is SemanticExpression.RuntimeIntrinsic { Name: "ptr.add", Arguments: [var p0, var p1] })
            {
                if (p1 is SemanticExpression.Local l1 && SemanticConstants.TryInt64(p0, out offset))
                {
                    local = l1;
                    return true;
                }

                if (p0 is SemanticExpression.Local l0 && SemanticConstants.TryInt64(p1, out offset))
                {
                    local = l0;
                    return true;
                }
            }
            else if (expr is SemanticExpression.Binary { Operator: "+", Left: var b0, Right: var b1 })
            {
                if (b0 is SemanticExpression.Local bl0 && SemanticConstants.TryInt64(b1, out offset))
                {
                    local = bl0;
                    return true;
                }

                if (b1 is SemanticExpression.Local bl1 && SemanticConstants.TryInt64(b0, out offset))
                {
                    local = bl1;
                    return true;
                }
            }

            return false;
        }

        bool EligibleCandidate(SemanticExpression.Local loc) =>
            !assigned.Contains(loc.Id)
            && !spLocals.Contains(loc.Id)
            && !returnedWhole.Contains(loc.Id)
            && loc.Type is not TypeConstraint.ManagedValue;

        var hasHoistedThisRewrite = false;
        foreach (var expr in SemanticMethodWalk.AllExpressions(host))
        {
            if (expr is SemanticExpression.Field { IsStatic: false, Receiver: { } fRecv } f)
            {
                if (!isCompilerClosureOrSm && CompilerGeneratedNames.IsOuterThisField(f.Key.Name))
                {
                    if (fRecv is SemanticExpression.Parameter { Index: -1 }
                        && TypeKey.SameDefinition(f.Key.DeclaringType, hostType))
                    {
                        hasHoistedThisRewrite = true;
                        continue;
                    }

                    if (fRecv is SemanticExpression.Local smLoc
                        && !assigned.Contains(smLoc.Id)
                        && DisplayClassLambdaFolding.IsStateMachineName(f.Key.DeclaringType.Name)
                        && (f.Type is TypeConstraint.Unknown
                            || (f.Type is TypeConstraint.ManagedReference { Type: { } ft }
                                && TypeKey.SameDefinition(ft, hostType))))
                    {
                        hasHoistedThisRewrite = true;
                        continue;
                    }
                }

                if (fRecv is SemanticExpression.Local fl)
                {
                    if (TypeKey.SameDefinition(f.Key.DeclaringType, hostType))
                    {
                        if (EligibleCandidate(fl))
                        {
                            candidates.Add(fl.Id);
                        }
                    }
                    else
                    {
                        foreign.Add(fl.Id);
                    }
                }
                else if (TryPointerOffsetLocal(fRecv, out var fPtrLoc, out _)
                    && !TypeKey.SameDefinition(f.Key.DeclaringType, hostType))
                {
                    foreign.Add(fPtrLoc.Id);
                }
            }
            else if (expr is SemanticExpression.Call { Receiver: { } cRecv, Method: { DeclaringType: var decl } })
            {
                if (cRecv is SemanticExpression.Local cl)
                {
                    if (TypeKey.SameDefinition(decl, hostType))
                    {
                        if (EligibleCandidate(cl))
                        {
                            candidates.Add(cl.Id);
                        }
                    }
                    else
                    {
                        foreign.Add(cl.Id);
                    }
                }
                else if (TryPointerOffsetLocal(cRecv, out var cPtrLoc, out _)
                    && !TypeKey.SameDefinition(decl, hostType))
                {
                    foreign.Add(cPtrLoc.Id);
                }
            }
            else if (fields is not null
                && TryPointerOffsetLocal(expr, out var ptrLoc, out var ptrOffset)
                && ptrOffset > 0
                && EligibleCandidate(ptrLoc)
                && fields.FindInstanceField(hostType, ptrOffset, hostType) is not null)
            {
                candidates.Add(ptrLoc.Id);
            }
        }

        candidates.ExceptWith(foreign);
        if (candidates.Count == 0 && !hasHoistedThisRewrite)
        {
            return host;
        }

        SemanticExpression RewriteHostNode(SemanticExpression node)
        {
            if (node is SemanticExpression.Local loc && candidates.Contains(loc.Id))
            {
                return self;
            }

            if (!isCompilerClosureOrSm
                && node is SemanticExpression.Field { IsStatic: false, Receiver: { } recv } fld
                && CompilerGeneratedNames.IsOuterThisField(fld.Key.Name))
            {
                if (recv is SemanticExpression.Parameter { Index: -1 }
                    && TypeKey.SameDefinition(fld.Key.DeclaringType, hostType))
                {
                    return self;
                }

                if (recv is SemanticExpression.Local smLoc
                    && !assigned.Contains(smLoc.Id)
                    && DisplayClassLambdaFolding.IsStateMachineName(fld.Key.DeclaringType.Name)
                    && (fld.Type is TypeConstraint.Unknown
                        || (fld.Type is TypeConstraint.ManagedReference { Type: { } ft }
                            && TypeKey.SameDefinition(ft, hostType))))
                {
                    return self;
                }
            }

            return node;
        }

        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in host.Blocks)
        {
            var stmts = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            var changed = false;
            foreach (var stmt in block.Statements)
            {
                var next = SemanticExpressionMap.Map(stmt, RewriteHostNode, descendIntoLambdas: true);
                changed |= !ReferenceEquals(next, stmt);
                stmts.Add(next);
            }

            if (changed)
            {
                rewritten[block.Id] = block with { Statements = stmts.ToImmutable() };
            }
        }

        return rewritten.Count == 0 ? host : SemanticReachability.KeepReachable(host, rewritten);
    }

    private static bool MightHostStateMachine(SemanticMethod method, IInstanceFieldLookup? fields)
    {
        if (fields is IStateMachineAttributeLookup attr
            && attr.TryGetStateMachine(method.Method, out _, out _))
        {
            return true;
        }

        var retName = method.ReturnType switch
        {
            TypeConstraint.ManagedReference { Type.Name: var rn } => rn,
            TypeConstraint.ManagedValue { Type.Name: var vn } => vn,
            _ => null
        };
        return retName is "IEnumerator" or "IEnumerator`1" or "IEnumerable" or "IEnumerable`1"
            or "Task" or "Task`1" or "ValueTask" or "ValueTask`1"
            or "UniTask" or "UniTask`1" or "UniTaskVoid"
            or "Awaitable" or "Awaitable`1";
    }

    public static SemanticMethod AnchorStandaloneStateMachineMoveNext(
        SemanticMethod method,
        IInstanceFieldLookup? fields)
    {
        if (method.IsStatic
            || !DisplayClassLambdaFolding.IsStateMachineName(method.Method.DeclaringType.Name)
            || !(string.Equals(method.Method.Name, "MoveNext", StringComparison.Ordinal)
                || method.Method.Name.EndsWith(".MoveNext", StringComparison.Ordinal)))
        {
            return method;
        }

        var owner = method.Method.DeclaringType;
        var ev = method.Blocks.SelectMany(b => b.Statements).Select(s => s.Evidence).FirstOrDefault() ?? EvidenceSet.Empty;
        var self = method.Parameters.FirstOrDefault(p => p.Index == -1)
            ?? new SemanticExpression.Parameter(
                -1,
                "this",
                new TypeConstraint.ManagedReference(owner, ev),
                ev);

        var stateBinding = fields?.FindInstanceFieldByName(owner, "<>1__state", owner)
            ?? fields?.FindInstanceFieldByName(owner, "__1__state", owner)
            ?? fields?.FindInstanceFieldByName(owner, "1__state", owner);
        var canBindZeroOffsetState = stateBinding is not null
            && fields?.FindInstanceField(owner, 0, owner) is null;

        var blockMap = method.Blocks.ToDictionary(b => b.Id);
        var reachableIds = new HashSet<int>();
        var queue = new Queue<int>();
        if (blockMap.ContainsKey(method.EntryBlockId))
        {
            reachableIds.Add(method.EntryBlockId);
            queue.Enqueue(method.EntryBlockId);
        }
        else
        {
            foreach (var b in method.Blocks)
            {
                reachableIds.Add(b.Id);
            }
        }

        while (queue.TryDequeue(out var bid))
        {
            var blk = blockMap[bid];
            foreach (var succ in SemanticReachability.Successors(blk))
            {
                if (blockMap.ContainsKey(succ) && reachableIds.Add(succ))
                {
                    queue.Enqueue(succ);
                }
            }
        }

        var assigned = new HashSet<int>();
        var spLocals = new HashSet<int>();
        foreach (var blkId in reachableIds)
        {
            foreach (var stmt in blockMap[blkId].Statements)
            {
                if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var rhs }
                    && rhs is not SemanticExpression.RuntimeIntrinsic { Name: "Default" })
                {
                    assigned.Add(target.Id);
                }

                foreach (var expr in SemanticExpressionWalk.All(stmt))
                {
                    if (expr is SemanticExpression.Local loc
                        && loc.PreferredName is { } n
                        && (n.Equals("sp", StringComparison.OrdinalIgnoreCase)
                            || n.Equals("wsp", StringComparison.OrdinalIgnoreCase)
                            || n.Equals("fp", StringComparison.OrdinalIgnoreCase)
                            || n.Equals("x29", StringComparison.OrdinalIgnoreCase)
                            || n.StartsWith("sp#", StringComparison.Ordinal)))
                    {
                        spLocals.Add(loc.Id);
                    }
                    else if (expr is SemanticExpression.Unary { Operator: "&" or "ref" or "out", Operand: SemanticExpression.Local escaped })
                    {
                        assigned.Add(escaped.Id);
                    }
                    else if (expr is SemanticExpression.Call { ParameterTypes.IsDefaultOrEmpty: false } call)
                    {
                        var count = Math.Min(call.Arguments.Length, call.ParameterTypes.Length);
                        for (var i = 0; i < count; i++)
                        {
                            if (call.ParameterTypes[i] is TypeConstraint.ManagedByRef
                                && call.Arguments[i] is SemanticExpression.Local byRefArg)
                            {
                                assigned.Add(byRefArg.Id);
                            }
                        }
                    }
                }
            }
        }

        var localBindings = new Dictionary<int, SemanticExpression.Field>();
        var receiverOwnerTypes = new Dictionary<int, HashSet<TypeKey>>();
        foreach (var blkId in reachableIds)
        {
            foreach (var stmt in blockMap[blkId].Statements)
            {
                foreach (var expr in SemanticExpressionWalk.All(stmt))
                {
                    if (expr is SemanticExpression.Local namedLoc
                        && !assigned.Contains(namedLoc.Id)
                        && !spLocals.Contains(namedLoc.Id)
                        && namedLoc.PreferredName is { Length: > 0 } pref
                        && fields?.FindInstanceFieldByName(owner, pref, owner) is { } namedField)
                    {
                        localBindings.TryAdd(
                            namedLoc.Id,
                            new SemanticExpression.Field(namedField.Key, self, false, namedField.Type, namedLoc.Evidence));
                    }
                    else if (expr is SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.Local fLoc, Key.DeclaringType: var fDecl }
                        && !assigned.Contains(fLoc.Id)
                        && !spLocals.Contains(fLoc.Id)
                        && !TypeKey.SameDefinition(fDecl, owner)
                        && !DisplayClassLambdaFolding.IsStateMachineName(fDecl.Name))
                    {
                        if (!receiverOwnerTypes.TryGetValue(fLoc.Id, out var set))
                        {
                            receiverOwnerTypes[fLoc.Id] = set = [];
                        }

                        var targetType = fLoc.Type is TypeConstraint.ManagedReference { Type: { } lt } ? lt : fDecl;
                        set.Add(targetType);
                    }
                    else if (expr is SemanticExpression.Call { Receiver: SemanticExpression.Local cLoc, Method.DeclaringType: var cDecl }
                        && !assigned.Contains(cLoc.Id)
                        && !spLocals.Contains(cLoc.Id)
                        && !TypeKey.SameDefinition(cDecl, owner)
                        && !DisplayClassLambdaFolding.IsStateMachineName(cDecl.Name))
                    {
                        if (!receiverOwnerTypes.TryGetValue(cLoc.Id, out var set))
                        {
                            receiverOwnerTypes[cLoc.Id] = set = [];
                        }

                        var targetType = cLoc.Type is TypeConstraint.ManagedReference { Type: { } lt } ? lt : cDecl;
                        set.Add(targetType);
                    }
                }
            }
        }

        var outerBinding = fields?.FindInstanceFieldByName(owner, "<>4__this", owner)
            ?? fields?.FindInstanceFieldByName(owner, "__4__this", owner)
            ?? fields?.FindInstanceFieldByName(owner, "4__this", owner)
            ?? fields?.FindInstanceFieldByName(owner, "$this", owner);

        foreach (var (locId, targetTypes) in receiverOwnerTypes)
        {
            if (localBindings.ContainsKey(locId) || targetTypes.Count != 1)
            {
                continue;
            }

            var expectedHost = targetTypes.First();
            if (outerBinding is { } boundOuter)
            {
                var compatible = boundOuter.Type switch
                {
                    TypeConstraint.Unknown => true,
                    TypeConstraint.ManagedReference { Type: { } bt } =>
                        TypeKey.SameDefinition(bt, expectedHost)
                        || fields?.IsAssignableTo(bt, expectedHost, owner) == true,
                    _ => false
                };
                if (!compatible)
                {
                    continue;
                }

                var fieldType = boundOuter.Type is TypeConstraint.Unknown
                    ? new TypeConstraint.ManagedReference(expectedHost, ev)
                    : boundOuter.Type;
                localBindings[locId] = new SemanticExpression.Field(boundOuter.Key, self, false, fieldType, ev);
            }
            else if (fields is not IStateMachineAttributeLookup)
            {
                localBindings[locId] = new SemanticExpression.Field(
                    new FieldKey(owner, "<>4__this"),
                    self,
                    false,
                    new TypeConstraint.ManagedReference(expectedHost, ev),
                    ev);
            }
        }

        if (localBindings.Count == 0 && !canBindZeroOffsetState)
        {
            return method;
        }

        static bool IsDirectSelf(SemanticExpression expr) =>
            expr is SemanticExpression.Parameter { Index: -1 };

        SemanticExpression RewriteMoveNextExpr(SemanticExpression expr)
        {
            if (expr is SemanticExpression.Local loc && localBindings.TryGetValue(loc.Id, out var boundField))
            {
                return boundField;
            }

            if (canBindZeroOffsetState
                && expr is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown", Arguments: var loadArgs }
                && ((loadArgs.Length == 1 && IsDirectSelf(loadArgs[0]))
                    || (loadArgs.Length == 2 && IsDirectSelf(loadArgs[0]) && SemanticConstants.TryInt64(loadArgs[1], out var loff) && loff == 0)))
            {
                return new SemanticExpression.Field(stateBinding!.Key, self, false, stateBinding.Type, expr.Evidence);
            }

            return expr;
        }

        var rewrittenBlocks = new Dictionary<int, SemanticBlock>();
        var anyChanged = false;
        foreach (var block in method.Blocks)
        {
            if (!reachableIds.Contains(block.Id))
            {
                continue;
            }

            var stmts = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            var blockChanged = false;
            foreach (var stmt in block.Statements)
            {
                if (canBindZeroOffsetState
                    && stmt is SemanticStatement.StoreIntrinsic { Name: "store.unknown", Arguments: var storeArgs } storeStmt
                    && ((storeArgs.Length == 2 && IsDirectSelf(storeArgs[1]))
                        || (storeArgs.Length == 3 && IsDirectSelf(storeArgs[1]) && SemanticConstants.TryInt64(storeArgs[2], out var soff) && soff == 0)))
                {
                    var mappedVal = SemanticExpressionRewrite.Expression(storeArgs[0], RewriteMoveNextExpr);
                    var targetField = new SemanticExpression.Field(stateBinding!.Key, self, false, stateBinding.Type, storeStmt.Evidence);
                    stmts.Add(new SemanticStatement.Assign(targetField, mappedVal, storeStmt.Evidence));
                    blockChanged = true;
                    continue;
                }

                var next = SemanticExpressionRewrite.StatementReads(stmt, RewriteMoveNextExpr, descendIntoLambdas: true);
                blockChanged |= !ReferenceEquals(next, stmt);
                stmts.Add(next);
            }

            if (blockChanged)
            {
                anyChanged = true;
                rewrittenBlocks[block.Id] = block with { Statements = stmts.ToImmutable() };
            }
        }

        if (!anyChanged)
        {
            return method;
        }

        var updatedParams = method.Parameters.Any(p => p.Index == -1)
            ? method.Parameters
            : [self, .. method.Parameters];
        var updatedReturnType = method.ReturnType;
        if (updatedReturnType is TypeConstraint.Unknown)
        {
            var concreteReturns = method.Blocks
                .Select(b => rewrittenBlocks.GetValueOrDefault(b.Id) ?? b)
                .SelectMany(b => b.Statements)
                .OfType<SemanticStatement.Return>()
                .Where(r => r.Value is not null && r.Value.Type is not TypeConstraint.Unknown)
                .Select(r => r.Value!.Type)
                .ToList();
            if (concreteReturns.Count == 1)
            {
                updatedReturnType = concreteReturns[0];
            }
        }

        var updated = new SemanticMethod(method.Method, method.IsStatic, updatedReturnType, updatedParams)
        {
            EntryBlockId = method.EntryBlockId
        };
        updated.CopyMetadataFrom(method, copyDiagnostics: true);
        foreach (var block in method.Blocks)
        {
            updated.AddBlock(rewrittenBlocks.GetValueOrDefault(block.Id) ?? block);
        }

        return updated;
    }

    /// <summary>
    /// 规范化完全共享泛型（FGS）中的 <c>il2cpp.field_data(obj, k * FieldInfoSize + load.unknown(metadata.type:T(), ClassFieldsDisplacement))</c>
    /// 字段指针及基于该指针的 <c>load.unknown</c> / <c>store.unknown</c> / <c>StructureReturn</c>，使状态机字段在提取前即归约为标准 <see cref="SemanticExpression.Field"/>。
    /// </summary>
    internal static SemanticMethod NormalizeFgsFieldData(
        SemanticMethod method,
        IInstanceFieldLookup? fields)
    {
        method = DistributeSelectPointerLoads(method, fields);

        if (fields is not IStaticFieldLookup
            {
                ClassFieldsDisplacement: >= 0 and var fieldsOffset,
                FieldInfoSize: > 0 and var fieldInfoSize
            }
            || fields is not IStateMachineAttributeLookup attrLookup)
        {
            return method;
        }

        var hasFieldData = method.Blocks
            .SelectMany(b => b.Statements)
            .SelectMany(SemanticExpressionWalk.All)
            .Any(e => e is SemanticExpression.RuntimeIntrinsic { Name: "il2cpp.field_data" });
        if (!hasFieldData)
        {
            return method;
        }

        var current = method;
        for (var round = 0; round < 4; round++)
        {
            var next = NormalizeFgsFieldDataOnce(current, attrLookup, fieldsOffset, fieldInfoSize);
            if (ReferenceEquals(next, current))
            {
                break;
            }

            current = next;
        }

        return current;
    }

    private static SemanticMethod NormalizeFgsFieldDataOnce(
        SemanticMethod method,
        IStateMachineAttributeLookup attrLookup,
        long fieldsOffset,
        long fieldInfoSize)
    {
        var definitions = SemanticDefinitions.Collect(method);

        bool TryResolveFieldDataExpr(SemanticExpression expr, out SemanticExpression.Field fieldExpr)
        {
            fieldExpr = null!;
            if (expr is not SemanticExpression.RuntimeIntrinsic
                {
                    Name: "il2cpp.field_data",
                    Arguments: [var receiver, var fieldInfoPtr, ..]
                })
            {
                return false;
            }

            if (!TryExtractFieldTableIndex(fieldInfoPtr, definitions, fieldsOffset, fieldInfoSize, out var ownerKey, out var fieldIdx)
                || !attrLookup.TryResolveFieldByMetadataIndex(ownerKey, fieldIdx, out var fieldKey, out var fieldType))
            {
                return false;
            }

            fieldExpr = new SemanticExpression.Field(fieldKey, receiver, false, fieldType, expr.Evidence);
            return true;
        }

        var fieldPtrLocals = new Dictionary<int, SemanticExpression.Field>();
        var assignCounts = new Dictionary<int, int>();
        foreach (var stmt in method.Blocks.SelectMany(b => b.Statements))
        {
            if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var rhs })
            {
                assignCounts[target.Id] = assignCounts.GetValueOrDefault(target.Id) + 1;
                if (TryResolveFieldDataExpr(rhs, out var resolved))
                {
                    fieldPtrLocals[target.Id] = resolved;
                }
            }
        }

        foreach (var id in fieldPtrLocals.Keys.ToList())
        {
            if (assignCounts.GetValueOrDefault(id) != 1)
            {
                fieldPtrLocals.Remove(id);
            }
        }

        bool TryDerefFieldPtr(SemanticExpression ptrExpr, out SemanticExpression.Field fieldExpr)
        {
            if (ptrExpr is SemanticExpression.Local loc && fieldPtrLocals.TryGetValue(loc.Id, out fieldExpr!))
            {
                return true;
            }

            return TryResolveFieldDataExpr(ptrExpr, out fieldExpr);
        }

        var rewrittenBlocks = new Dictionary<int, SemanticBlock>();
        var changed = false;
        foreach (var block in method.Blocks)
        {
            var stmts = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            var blockChanged = false;
            foreach (var stmt in block.Statements)
            {
                if (stmt is SemanticStatement.StoreIntrinsic
                    {
                        Name: "store.unknown",
                        Arguments: [var storedVal, var destPtr]
                    } store2
                    && TryDerefFieldPtr(destPtr, out var storeField2))
                {
                    var mappedVal = RewriteLoadsAndSrets(storedVal, TryDerefFieldPtr);
                    stmts.Add(new SemanticStatement.Assign(storeField2, mappedVal, store2.Evidence));
                    blockChanged = true;
                    continue;
                }

                if (stmt is SemanticStatement.StoreIntrinsic
                    {
                        Name: "store.unknown",
                        Arguments: [var storedVal3, var destPtr3, var offExpr3]
                    } store3
                    && SemanticConstants.TryInt64(offExpr3, out var off3)
                    && off3 == 0
                    && TryDerefFieldPtr(destPtr3, out var storeField3))
                {
                    var mappedVal = RewriteLoadsAndSrets(storedVal3, TryDerefFieldPtr);
                    stmts.Add(new SemanticStatement.Assign(storeField3, mappedVal, store3.Evidence));
                    blockChanged = true;
                    continue;
                }

                if (stmt is SemanticStatement.Expression
                    {
                        Value: SemanticExpression.RuntimeIntrinsic
                        {
                            Name: "il2cpp.field_data" or "il2cpp.set_field_value",
                            Arguments: [var fgsRecv, var fgsFieldInfoPtr, var fgsValExpr, ..]
                        } fgsSet
                    } exprStmt
                    && fgsSet.Arguments.Length >= 3
                    && TryExtractFieldTableIndex(fgsFieldInfoPtr, definitions, fieldsOffset, fieldInfoSize, out var fgsOwner, out var fgsIdx)
                    && attrLookup.TryResolveFieldByMetadataIndex(fgsOwner, fgsIdx, out var fgsKey, out var fgsType))
                {
                    var targetField = new SemanticExpression.Field(fgsKey, fgsRecv, false, fgsType, fgsSet.Evidence);
                    var mappedVal = RewriteLoadsAndSrets(fgsValExpr, TryDerefFieldPtr);
                    if (mappedVal is SemanticExpression.Local scratchBufLoc
                        && stmts.Count > 0
                        && TryUnwrapPrecedingScratchCopy(stmts[^1], scratchBufLoc.Id, fgsType, out var copiedSrc))
                    {
                        stmts.RemoveAt(stmts.Count - 1);
                        mappedVal = RewriteLoadsAndSrets(copiedSrc, TryDerefFieldPtr);
                    }
                    else if (mappedVal.Type is TypeConstraint.NativePointer or TypeConstraint.Unknown
                        && fgsType is not (TypeConstraint.NativePointer or TypeConstraint.Unknown))
                    {
                        mappedVal = new SemanticExpression.RuntimeIntrinsic("load.unknown", [mappedVal], fgsType, fgsSet.Evidence);
                    }

                    stmts.Add(new SemanticStatement.Assign(targetField, mappedVal, exprStmt.Evidence));
                    blockChanged = true;
                    continue;
                }

                var mappedStmt = SemanticExpressionMap.Map(stmt, e => RewriteLoadsAndSretsOne(e, TryDerefFieldPtr));
                blockChanged |= !ReferenceEquals(mappedStmt, stmt);
                stmts.Add(mappedStmt);
            }

            if (blockChanged)
            {
                changed = true;
                rewrittenBlocks[block.Id] = block with { Statements = stmts.ToImmutable() };
            }
        }

        if (!changed)
        {
            return method;
        }

        var updated = SemanticReachability.KeepReachable(method, rewrittenBlocks);

        // 清理已失去所有读取点的 `x = il2cpp.field_data(...)` 死临时地址赋值。
        var remainingReads = new HashSet<int>();
        foreach (var stmt in updated.Blocks.SelectMany(b => b.Statements))
        {
            var roots = stmt is SemanticStatement.Assign { Target: SemanticExpression.Local assignedLoc } a
                && fieldPtrLocals.ContainsKey(assignedLoc.Id)
                ? [a.Value]
                : SemanticExpressionWalk.Roots(stmt);
            foreach (var root in roots)
            {
                foreach (var node in SemanticExpressionWalk.All(root))
                {
                    if (node is SemanticExpression.Local l)
                    {
                        remainingReads.Add(l.Id);
                    }
                    else if (node is SemanticExpression.Call { StructureReturn: SemanticExpression.Local srLoc })
                    {
                        remainingReads.Add(srLoc.Id);
                    }
                }
            }
        }

        var deadPtrIds = fieldPtrLocals.Keys.Where(id => !remainingReads.Contains(id)).ToHashSet();
        if (deadPtrIds.Count == 0)
        {
            return updated;
        }

        var pruned = new Dictionary<int, SemanticBlock>();
        foreach (var block in updated.Blocks)
        {
            var kept = block.Statements
                .Where(s => !(s is SemanticStatement.Assign { Target: SemanticExpression.Local t } && deadPtrIds.Contains(t.Id)))
                .ToImmutableArray();
            if (kept.Length != block.Statements.Length)
            {
                pruned[block.Id] = block with { Statements = kept };
            }
        }

        return pruned.Count == 0 ? updated : SemanticReachability.KeepReachable(updated, pruned);
    }

    private static bool HasInlineLambda(SemanticMethod method) =>
        method.Blocks
            .SelectMany(b => b.Statements)
            .SelectMany(SemanticExpressionWalk.All)
            .Any(e => e is SemanticExpression.Lambda);

    private static bool TryUnwrapPrecedingScratchCopy(
        SemanticStatement prevStmt,
        int scratchLocalId,
        TypeConstraint targetType,
        out SemanticExpression copiedSource)
    {
        copiedSource = null!;
        if (prevStmt is not SemanticStatement.Expression
            {
                Value: SemanticExpression.Call
                {
                    Method.Name: "CopyBlockUnaligned",
                    Arguments: [var dstArg, var srcArg, _]
                }
            })
        {
            return false;
        }

        static SemanticExpression PeelPointerCast(SemanticExpression expr)
        {
            while (expr is SemanticExpression.Unary
                {
                    Operator: "cast" or "reinterpret",
                    Type: TypeConstraint.NativePointer or TypeConstraint.Integer { Width: 64 },
                    Operand: var inner
                })
            {
                expr = inner;
            }

            return expr;
        }

        if (PeelPointerCast(dstArg) is not SemanticExpression.Local dstLoc || dstLoc.Id != scratchLocalId)
        {
            return false;
        }

        var peeledSrc = PeelPointerCast(srcArg);
        if (peeledSrc is SemanticExpression.AddressOf { Target: var addrTarget })
        {
            peeledSrc = addrTarget;
        }
        else if (peeledSrc is SemanticExpression.Unary
            {
                Operator: "cast",
                Type: TypeConstraint.ManagedReference { Type.Name: "Object" },
                Operand: var unboxedSrc
            })
        {
            peeledSrc = unboxedSrc;
        }

        if (peeledSrc is SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Field)
        {
            copiedSource = peeledSrc.Type is TypeConstraint.Unknown && targetType is not TypeConstraint.Unknown
                ? peeledSrc with { Type = targetType }
                : peeledSrc;
            return true;
        }

        return false;
    }

    private delegate bool FieldPtrResolver(SemanticExpression ptrExpr, out SemanticExpression.Field fieldExpr);

    private static SemanticExpression RewriteLoadsAndSrets(SemanticExpression root, FieldPtrResolver resolver) =>
        SemanticExpressionMap.Map(root, e => RewriteLoadsAndSretsOne(e, resolver));

    private static SemanticExpression RewriteLoadsAndSretsOne(SemanticExpression expr, FieldPtrResolver resolver)
    {
        if (expr is SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown",
                Arguments: [var srcPtr]
            }
            && resolver(srcPtr, out var loadedField))
        {
            return loadedField;
        }

        if (expr is SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown",
                Arguments: [var srcPtr2, var offExpr]
            } loadUnk2
            && SemanticConstants.TryInt64(offExpr, out var off)
            && resolver(srcPtr2, out var loadedField2))
        {
            if (off == 0)
            {
                return loadedField2;
            }

            if (loadedField2.Type is TypeConstraint.ManagedValue)
            {
                return loadUnk2 with { Arguments = [loadedField2, offExpr] };
            }
        }

        if (expr is SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.compound",
                Arguments: [var compPtr]
            } loadComp1
            && resolver(compPtr, out var compField1)
            && compField1.Type is TypeConstraint.ManagedValue)
        {
            var zeroOff = new SemanticExpression.Constant(
                0L,
                new TypeConstraint.Integer(64, Signedness.Signed, expr.Evidence),
                expr.Evidence);
            return loadComp1 with { Arguments = [compField1, zeroOff] };
        }

        if (expr is SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.compound",
                Arguments: [var compPtr2, var compOffExpr]
            } loadComp2
            && SemanticConstants.TryInt64(compOffExpr, out _)
            && resolver(compPtr2, out var compField2)
            && compField2.Type is TypeConstraint.ManagedValue)
        {
            return loadComp2 with { Arguments = [compField2, compOffExpr] };
        }

        if (expr is SemanticExpression.Call { StructureReturn: { } sret } call
            && resolver(sret, out var sretField))
        {
            return call with { StructureReturn = sretField };
        }

        return expr;
    }

    /// <summary>
    /// Clang 常将三元分支 <c>cond ? this.&lt;field&gt;5__k : string.Empty</c> 合并为地址选择后再解引用：
    /// <c>load.unknown(ssa.select(cond, this + fieldOff, load.unknown(typeof(String), staticFieldsOff)))</c>。
    /// 将外层 <c>load.unknown</c> 下推到 <c>ssa.select</c> 的两臂，使实例字段折叠与静态字段折叠各自还原出强类型字段访问，
    /// 彻底消除残留的状态机指针算术 <c>this + fieldOff</c> 与未折回状态机类型引用。
    /// </summary>
    internal static SemanticMethod DistributeSelectPointerLoads(SemanticMethod method, IInstanceFieldLookup? fields)
    {
        var hasSelect = false;
        var hasLoadUnknown = false;
        foreach (var expr in method.Blocks.SelectMany(b => b.Statements).SelectMany(SemanticExpressionWalk.All))
        {
            if (expr is SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect" or "arm64.csel", Arguments.Length: 3 })
            {
                hasSelect = true;
            }
            else if (expr is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" })
            {
                hasLoadUnknown = true;
            }

            if (hasSelect && hasLoadUnknown)
            {
                break;
            }
        }

        if (!hasSelect || !hasLoadUnknown)
        {
            return method;
        }

        var definitions = SemanticDefinitions.Collect(method);

        static SemanticExpression PeelCast(SemanticExpression e)
        {
            while (e is SemanticExpression.Unary { Operator: "cast" or "reinterpret" or "copy", Operand: var inner })
            {
                e = inner;
            }

            return e;
        }

        static bool IsPureAddressArm(SemanticExpression expr, IReadOnlyDictionary<int, SemanticExpression> defs, int depth = 0)
        {
            if (depth > 6)
            {
                return false;
            }

            foreach (var node in SemanticExpressionWalk.All(expr))
            {
                switch (node)
                {
                    case SemanticExpression.Call or SemanticExpression.NewObject or SemanticExpression.NewArray
                        or SemanticExpression.Await or SemanticExpression.StackAlloc or SemanticExpression.Lambda:
                        return false;
                    case SemanticExpression.RuntimeIntrinsic ri
                        when ri.Name is not ("load.unknown" or "ptr.add" or "ptr.subtract" or "arm64.add" or "arm64.sub"
                            or "ssa.select" or "cselect" or "arm64.csel")
                            && !ri.Name.StartsWith("typeof:", StringComparison.Ordinal)
                            && !ri.Name.StartsWith("metadata.", StringComparison.Ordinal):
                        return false;
                    case SemanticExpression.Local loc when depth < 4 && defs.TryGetValue(loc.Id, out var def):
                        if (!IsPureAddressArm(def, defs, depth + 1))
                        {
                            return false;
                        }
                        break;
                }
            }

            return true;
        }

        static bool ReferencesMachineOrTypeMetadata(SemanticExpression expr, IReadOnlyDictionary<int, SemanticExpression> defs, int depth = 0)
        {
            if (depth > 6)
            {
                return false;
            }

            foreach (var node in SemanticExpressionWalk.All(expr))
            {
                switch (node)
                {
                    case SemanticExpression.Parameter { Index: -1 }:
                        return true;
                    case SemanticExpression.RuntimeIntrinsic { Name: var n }
                        when n.StartsWith("typeof:", StringComparison.Ordinal)
                            || n.StartsWith("metadata.type:", StringComparison.Ordinal):
                        return true;
                    case SemanticExpression.Local loc when defs.TryGetValue(loc.Id, out var def):
                        if (ReferencesMachineOrTypeMetadata(def, defs, depth + 1))
                        {
                            return true;
                        }
                        break;
                }
            }

            return false;
        }

        var singleSelectLocals = new Dictionary<int, SemanticExpression.RuntimeIntrinsic>();
        foreach (var (locId, defExpr) in definitions)
        {
            if (PeelCast(defExpr) is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "ssa.select" or "cselect" or "arm64.csel",
                    Arguments: [_, var tArm, var fArm]
                } sel
                && IsPureAddressArm(tArm, definitions)
                && IsPureAddressArm(fArm, definitions)
                && (ReferencesMachineOrTypeMetadata(tArm, definitions) || ReferencesMachineOrTypeMetadata(fArm, definitions)))
            {
                singleSelectLocals[locId] = sel;
            }
        }

        var changed = false;
        var rewrittenBlocks = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var blockChanged = false;
            var mappedStmts = block.Statements
                .Select(stmt =>
                {
                    var mapped = SemanticExpressionMap.Map(
                        stmt,
                        node =>
                        {
                            if (node is not SemanticExpression.RuntimeIntrinsic
                                {
                                    Name: "load.unknown",
                                    Arguments: [var ptrExpr, .. var rest]
                                } load
                                || (rest.Length > 0 && !(rest is [SemanticExpression.Constant] && SemanticConstants.TryInt64(rest[0], out _))))
                            {
                                return node;
                            }

                            var peeledPtr = PeelCast(ptrExpr);
                            SemanticExpression.RuntimeIntrinsic? selectIntr = null;
                            if (peeledPtr is SemanticExpression.RuntimeIntrinsic
                                {
                                    Name: "ssa.select" or "cselect" or "arm64.csel",
                                    Arguments: [_, var directTrue, var directFalse]
                                } directSel
                                && IsPureAddressArm(directTrue, definitions)
                                && IsPureAddressArm(directFalse, definitions)
                                && (ReferencesMachineOrTypeMetadata(directTrue, definitions) || ReferencesMachineOrTypeMetadata(directFalse, definitions)))
                            {
                                selectIntr = directSel;
                            }
                            else if (peeledPtr is SemanticExpression.Local ptrLoc
                                && singleSelectLocals.TryGetValue(ptrLoc.Id, out var fromLoc))
                            {
                                selectIntr = fromLoc;
                            }

                            if (selectIntr is null)
                            {
                                return node;
                            }

                            var cond = selectIntr.Arguments[0];
                            var trueArm = selectIntr.Arguments[1];
                            var falseArm = selectIntr.Arguments[2];
                            if (trueArm is SemanticExpression.Local tl && definitions.TryGetValue(tl.Id, out var tDef) && IsPureAddressArm(tDef, definitions))
                            {
                                trueArm = tDef;
                            }

                            if (falseArm is SemanticExpression.Local fl && definitions.TryGetValue(fl.Id, out var fDef) && IsPureAddressArm(fDef, definitions))
                            {
                                falseArm = fDef;
                            }

                            var trueLoad = load with { Arguments = [trueArm, .. rest] };
                            var falseLoad = load with { Arguments = [falseArm, .. rest] };
                            return selectIntr with
                            {
                                Arguments = [cond, trueLoad, falseLoad],
                                Type = load.Type
                            };
                        },
                        descendIntoLambdas: false);
                    if (!ReferenceEquals(mapped, stmt))
                    {
                        blockChanged = true;
                    }

                    return mapped;
                })
                .ToImmutableArray();

            if (blockChanged)
            {
                changed = true;
                rewrittenBlocks[block.Id] = block with { Statements = mappedStmts };
            }
        }

        if (!changed)
        {
            return method;
        }

        var updated = SemanticReachability.KeepReachable(method, rewrittenBlocks);
        for (var sweep = true; sweep;)
        {
            sweep = false;
            var readIds = new HashSet<int>();
            foreach (var stmt in updated.Blocks.SelectMany(b => b.Statements))
            {
                var roots = stmt is SemanticStatement.Assign { Target: SemanticExpression.Local aLoc } assignStmt
                    ? [assignStmt.Value]
                    : SemanticExpressionWalk.Roots(stmt);
                foreach (var r in roots)
                {
                    foreach (var n in SemanticExpressionWalk.All(r))
                    {
                        if (n is SemanticExpression.Local rl)
                        {
                            readIds.Add(rl.Id);
                        }
                    }
                }
            }

            var prunedBlocks = new Dictionary<int, SemanticBlock>();
            foreach (var blk in updated.Blocks)
            {
                var kept = blk.Statements
                    .Where(s => !(s is SemanticStatement.Assign { Target: SemanticExpression.Local t, Value: var v }
                        && !readIds.Contains(t.Id)
                        && IsPureAddressArm(v, definitions)))
                    .ToImmutableArray();
                if (kept.Length != blk.Statements.Length)
                {
                    prunedBlocks[blk.Id] = blk with { Statements = kept };
                    sweep = true;
                }
            }

            if (prunedBlocks.Count > 0)
            {
                updated = SemanticReachability.KeepReachable(updated, prunedBlocks);
            }
        }

        if (fields is not null)
        {
            var accessWl = new IncrementalJointWorklist(updated);
            JointAccessPathSolver.ApplyIncremental(accessWl, fields, fields as IAbiLayoutClassifier, includeStackValueCtors: false);
            return accessWl.Current;
        }

        return updated;
    }

    private static bool TryExtractFieldTableIndex(
        SemanticExpression expr,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        long fieldsOffset,
        long fieldInfoSize,
        out TypeKey ownerKey,
        out int fieldIndex)
    {
        ownerKey = default;
        fieldIndex = -1;
        long extra = 0;
        var current = SemanticDefinitions.Deref(expr, definitions);
        for (var depth = 0; depth < 6; depth++)
        {
            if (current is SemanticExpression.Binary { Operator: "+" or "add", Left: var l, Right: var r })
            {
                if (SemanticConstants.TryInt64(l, out var lc))
                {
                    extra += lc;
                    current = SemanticDefinitions.Deref(r, definitions);
                    continue;
                }

                if (SemanticConstants.TryInt64(r, out var rc))
                {
                    extra += rc;
                    current = SemanticDefinitions.Deref(l, definitions);
                    continue;
                }
            }
            else if (current is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "ptr.add" or "arm64.add",
                    Arguments: [var pl, var pr]
                })
            {
                if (SemanticConstants.TryInt64(pl, out var plc))
                {
                    extra += plc;
                    current = SemanticDefinitions.Deref(pr, definitions);
                    continue;
                }

                if (SemanticConstants.TryInt64(pr, out var prc))
                {
                    extra += prc;
                    current = SemanticDefinitions.Deref(pl, definitions);
                    continue;
                }
            }

            break;
        }

        if (extra < 0 || extra % fieldInfoSize != 0 || extra / fieldInfoSize > int.MaxValue)
        {
            return false;
        }

        if (current is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown",
                Arguments: [var klassExpr, var dispExpr]
            }
            || !SemanticConstants.TryInt64(dispExpr, out var disp)
            || disp != fieldsOffset)
        {
            return false;
        }

        var klassDeref = SemanticDefinitions.Deref(klassExpr, definitions);
        if (klassDeref is SemanticExpression.RuntimeIntrinsic typeIntrinsic
            && FactDbVirtualDispatchResolver.TryParseTypeUsageName(typeIntrinsic.Name, out var asm, out var fullName)
            && FactDbVirtualDispatchResolver.TypeKeyFromFullName(asm, fullName) is { Name.Length: > 0 } resolvedOwner)
        {
            ownerKey = resolvedOwner;
            fieldIndex = (int)(extra / fieldInfoSize);
            return true;
        }

        return false;
    }

    private sealed class ConvergingClosureResolver(
        IClosureMethodResolver inner,
        IInstanceFieldLookup? fields,
        JointConvergenceOptions? templateOptions) : IClosureMethodResolver, IClosureSwitchLookup, Pipeline.INestedStateMachineLookup
    {
        private readonly ConcurrentDictionary<SemanticMethod, SemanticMethod> _converged =
            new(ReferenceEqualityComparer.Instance);
        private readonly System.Runtime.CompilerServices.ConditionalWeakTable<SemanticMethod, Structuring.ISwitchStructureProvider> _switches = new();
        private readonly System.Runtime.CompilerServices.ConditionalWeakTable<SemanticMethod, Disassembly.JumpTableRegistry> _registries = new();

        public TypeKey? TryFindNestedStateMachine(MethodKey hostMethod, bool expectAsync, IInstanceFieldLookup? fieldLookup) =>
            (inner as Pipeline.INestedStateMachineLookup)?.TryFindNestedStateMachine(hostMethod, expectAsync, fieldLookup ?? fields);

        public void CaptureCurrentSwitchProvider(SemanticMethod method, Structuring.ISwitchStructureProvider? switches) =>
            (inner as IClosureSwitchLookup)?.CaptureCurrentSwitchProvider(method, switches);

        public Structuring.ISwitchStructureProvider? GetClosureSwitchProvider(SemanticMethod closureMethod) =>
            _switches.TryGetValue(closureMethod, out var mapped)
                ? mapped
                : (inner as IClosureSwitchLookup)?.GetClosureSwitchProvider(closureMethod);

        public Disassembly.JumpTableRegistry? GetClosureJumpTableRegistry(SemanticMethod closureMethod) =>
            _registries.TryGetValue(closureMethod, out var reg)
                ? reg
                : (inner as IClosureSwitchLookup)?.GetClosureJumpTableRegistry(closureMethod);

        public SemanticMethod? ResolveClosure(string metadataMethodUsage, TypeKey enclosingType)
        {
            var resolved = inner.ResolveClosure(metadataMethodUsage, enclosingType);
            if (resolved is null)
            {
                return null;
            }

            var converged = ConvergeOnce(resolved);
            if ((inner as IClosureSwitchLookup)?.GetClosureSwitchProvider(resolved) is { } sw)
            {
                _switches.AddOrUpdate(converged, sw);
            }

            if ((inner as IClosureSwitchLookup)?.GetClosureJumpTableRegistry(resolved) is { } reg)
            {
                _registries.AddOrUpdate(converged, reg);
            }

            return converged;
        }

        public SemanticMethod? ResolveNativeFunction(ulong address) =>
            inner.ResolveNativeFunction(address);

        public SemanticMethod? ResolveNativeFunction(ulong address, TypeConstraint? returnType) =>
            inner.ResolveNativeFunction(address, returnType);

        public SemanticMethod? ResolveNativeFloatLanes(ulong address, int laneCount) =>
            inner.ResolveNativeFloatLanes(address, laneCount);

        private SemanticMethod ConvergeOnce(SemanticMethod body) =>
            _converged.GetOrAdd(body, candidate =>
            {
                var normalized = NormalizeFgsFieldData(candidate, fields);
                var needsConvergence = !ReferenceEquals(normalized, candidate)
                    || NeedsPreExtractionConvergence(normalized);
                if (!needsConvergence)
                {
                    return normalized;
                }

                var opts = BuildHostNormalizationOptions(templateOptions, fields);
                var prevContext = SemanticMethodContext.Enter(normalized.Method);
                try
                {
                    var preStripped = StripCompilerCatchAllEdges(normalized);
                    var preEh = preStripped.Folded > 0
                        ? CxxLandingPadFolding.Apply(FinallyHandlerFolding.Apply(preStripped.Method).Method).Method
                        : normalized;
                    var solved = UnifiedJointSolver.SolveFullConvergence(preEh, opts).Method;
                    var postFgs = NormalizeFgsFieldData(solved, fields);
                    var postStripped = StripCompilerCatchAllEdges(postFgs);
                    if (postStripped.Folded > 0)
                    {
                        var afterEh = CxxLandingPadFolding.Apply(FinallyHandlerFolding.Apply(postStripped.Method).Method).Method;
                        return EmptyBranchCollapse.Apply(afterEh, null);
                    }

                    return postFgs;
                }
                finally
                {
                    SemanticMethodContext.Leave(prevContext);
                }
            });

        private static bool NeedsPreExtractionConvergence(SemanticMethod method)
        {
            var isSm = DisplayClassLambdaFolding.IsStateMachineName(method.Method.DeclaringType.Name);
            foreach (var stmt in method.Blocks.SelectMany(b => b.Statements))
            {
                if (stmt is SemanticStatement.StoreIntrinsic
                    || (isSm && stmt is SemanticStatement.Throw { Value: SemanticExpression.NewObject { ObjectType.Name: "NullReferenceException" } }))
                {
                    return true;
                }

                foreach (var expr in SemanticExpressionWalk.All(stmt))
                {
                    if (expr is SemanticExpression.Binary { Operator: "compare" }
                        || expr is SemanticExpression.RuntimeIntrinsic
                        {
                            Name: "load.unknown" or "il2cpp.field_data" or "il2cpp.set_field_value"
                        })
                    {
                        return true;
                    }
                }
            }

            return false;
        }
    }

    /// <summary>
    /// 剥离 async 状态机 <c>MoveNext</c> 外层由编译器生成的 <c>catch (Exception ex) { state = -2; builder.SetException(ex); }</c> 异常边，
    /// 同时完整保留 <see cref="SemanticMethod.LandingPads"/> 与局部符号表元数据，使用户自身的 <c>try/catch/finally</c> 结构化完整还原。
    /// </summary>
    public static (SemanticMethod Method, int Folded) StripCompilerCatchAllEdges(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (!DisplayClassLambdaFolding.IsStateMachineName(method.Method.DeclaringType.Name)
            || !(string.Equals(method.Method.Name, "MoveNext", StringComparison.Ordinal)
                || method.Method.Name.EndsWith(".MoveNext", StringComparison.Ordinal)))
        {
            return (method, 0);
        }

        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var pads = AsyncStateMachineGraph.FindCompilerCatchAllPads(blocks);
        if (pads.Count == 0)
        {
            return (method, 0);
        }

        var folded = 0;
        var updatedBlocks = new List<SemanticBlock>(method.Blocks.Count);
        foreach (var block in method.Blocks)
        {
            if (block.ExceptionSuccessors.IsDefaultOrEmpty || !block.ExceptionSuccessors.Any(pads.Contains))
            {
                updatedBlocks.Add(block);
                continue;
            }

            folded++;
            updatedBlocks.Add(block with
            {
                ExceptionSuccessors = [.. block.ExceptionSuccessors.Where(pad => !pads.Contains(pad))]
            });
        }

        return folded == 0
            ? (method, 0)
            : (SemanticReachability.WithBlocks(method, updatedBlocks), folded);
    }
}
