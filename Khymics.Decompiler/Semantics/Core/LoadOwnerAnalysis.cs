using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 单趟方法分析结果快照：统一收集访存求解所需的局部角色、
/// 使用点类型、不可靠宿主、同址负载共享与 klass 位移例外，避免多次全方法遍历。
/// </summary>
internal sealed class LoadMethodAnalysis
{
    private readonly SemanticMethod _method;
    private ReachingDefinitions? _reaching;

    private LoadMethodAnalysis(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticExpression> methodDefinitions,
        Dictionary<int, TypeKey> receiverUses,
        HashSet<int> unreliableOwners,
        IReadOnlyDictionary<(string Token, long Offset), TypeKey>? equivalentLoadOwners,
        HashSet<int> dataLoadBases,
        HashSet<int> storeBases,
        HashSet<int> addressBases,
        HashSet<int> mergedLoadBases,
        HashSet<int> mergedReceivers,
        HashSet<(int ReceiverKey, long Offset)> instanceLoadsAtKlassOffsets,
        HashSet<int> klassLoads,
        HashSet<int> laneExtracted,
        HashSet<int> callReceivers)
    {
        _method = method;
        MethodDefinitions = methodDefinitions;
        ReceiverUses = receiverUses;
        UnreliableOwners = unreliableOwners;
        EquivalentLoadOwners = equivalentLoadOwners;
        DataLoadBases = dataLoadBases;
        StoreBases = storeBases;
        AddressBases = addressBases;
        MergedLoadBases = mergedLoadBases;
        MergedReceivers = mergedReceivers;
        InstanceLoadsAtKlassOffsets = instanceLoadsAtKlassOffsets;
        KlassLoads = klassLoads;
        LaneExtracted = laneExtracted;
        CallReceivers = callReceivers;
    }

    public IReadOnlyDictionary<int, SemanticExpression> MethodDefinitions { get; }
    public Dictionary<int, TypeKey> ReceiverUses { get; }
    public HashSet<int> UnreliableOwners { get; }
    public IReadOnlyDictionary<(string Token, long Offset), TypeKey>? EquivalentLoadOwners { get; }
    public HashSet<int> DataLoadBases { get; }
    public HashSet<int> StoreBases { get; }
    public HashSet<int> AddressBases { get; }
    public HashSet<int> MergedLoadBases { get; }
    public HashSet<int> MergedReceivers { get; }
    public HashSet<(int ReceiverKey, long Offset)> InstanceLoadsAtKlassOffsets { get; }
    public HashSet<int> KlassLoads { get; }
    public HashSet<int> LaneExtracted { get; }
    public HashSet<int> CallReceivers { get; }

    internal (int Block, int Index) UseSite { private get; set; }

    // 局部可能由多个 SSA 值合并而来。只取各条路径最后赋值共有的类型，绝不重放赋值右侧的调用。
    internal SemanticExpression? ReachingScalar(SemanticExpression.Local local, IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        _reaching ??= new ReachingDefinitions(_method);
        if (!_reaching.TryGetAssignments(local.Id, UseSite, out var assignments))
        {
            return null;
        }

        TypeConstraint? common = null;
        foreach (var assignment in assignments)
        {
            var value = assignment.Value;
            if (value.Type is not (TypeConstraint.Integer or TypeConstraint.Float)
                || !LoadOwnerAnalysis.IsCountLike(value, definitions)
                || (common is not null && !TypeConstraintShape.Same(common, value.Type)))
            {
                return null;
            }

            common = value.Type;
        }

        return assignments is [{ Value: SemanticExpression.Constant literal }]
            ? literal
            : common is null ? null : local with { Type = common };
    }

    internal static LoadMethodAnalysis Analyze(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, SemanticExpression>? reaching,
        IInstanceFieldLookup lookup)
    {
        var context = method.Method.DeclaringType;
        var layout = lookup as IStaticFieldLookup;

        var unreliable = new HashSet<int>();
        var referenceLocals = new HashSet<int>();
        var fromLocals = new Dictionary<int, TypeKey?>();
        var fromFields = new Dictionary<int, TypeKey?>();
        var fromCalls = new Dictionary<int, TypeKey?>();
        var collectionOwners = new Dictionary<int, TypeKey?>();
        var slotTypes = new Dictionary<(string Token, long Offset), TypeKey?>();

        var dataLoadBases = new HashSet<int>();
        var storeBases = new HashSet<int>();
        var addressBases = new HashSet<int>();
        var assignCounts = new Dictionary<int, int>();
        var copySources = new Dictionary<int, List<int>>();
        var callReceivers = new HashSet<int>();
        var laneExtracted = new HashSet<int>();

        var objectUses = new HashSet<int>();
        var instanceLoadsAtKlassOffsets = new HashSet<(int ReceiverKey, long Offset)>();
        var loadAssigns = new List<(int TargetId, SemanticExpression.RuntimeIntrinsic Load)>();
        var klassOffsetLoads = new List<(int BasisId, long Offset)>();
        var klassComparedLocals = new HashSet<int>();

        // 单趟遍历整方法：同时采集局部角色、使用点类型、klass 例外与 lane 提取。
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target } assign)
            {
                assignCounts[target.Id] = assignCounts.GetValueOrDefault(target.Id) + 1;
                if (target.Type is TypeConstraint.ManagedReference)
                {
                    referenceLocals.Add(target.Id);
                }

                if (LoadOwnerAnalysis.IsUnreliableOwnerAssignment(target, assign.Value, definitions, lookup, context))
                {
                    unreliable.Add(target.Id);
                }

                if (SemanticDefinitions.Deref(assign.Value, definitions) is SemanticExpression.Call or SemanticExpression.ArrayElement
                    && LoadOwnerAnalysis.CollectionElementType(assign.Value, definitions) is { } element)
                {
                    LoadOwnerAnalysis.RecordUse(collectionOwners, target.Id, element);
                }

                if (assign.Value is SemanticExpression.Local src && src.Id != target.Id)
                {
                    if (!copySources.TryGetValue(target.Id, out var list))
                    {
                        copySources[target.Id] = list = [];
                    }

                    list.Add(src.Id);
                }
                else if (assign.Value is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound" } assignedLoad)
                {
                    loadAssigns.Add((target.Id, assignedLoad));
                }
            }
            else if (statement is SemanticStatement.StoreIntrinsic store
                && JointSolver.UnifiedMemoryFacts.StoreBaseIndex(store) is { } basisIndex
                && store.Arguments[basisIndex] is SemanticExpression.Local storeBase)
            {
                storeBases.Add(storeBase.Id);
            }

            foreach (var expression in SemanticExpressionWalk.All(statement))
            {
                switch (expression)
                {
                    case SemanticExpression.Local local:
                        if (LoadOwnerAnalysis.ConcreteManaged(local.Type) is { } localType)
                        {
                            LoadOwnerAnalysis.RecordUse(fromLocals, local.Id, localType);
                        }

                        break;

                    case SemanticExpression.Call call:
                        if (call.Receiver is SemanticExpression.Local callReceiver)
                        {
                            callReceivers.Add(callReceiver.Id);
                            objectUses.Add(callReceiver.Id);
                            if (call.Method is { } callee
                                && SharedGenericUseFolding.ConcreteWitness(callee.DeclaringType) is { } calleeOwner)
                            {
                                LoadOwnerAnalysis.RecordUse(fromCalls, callReceiver.Id, calleeOwner);
                            }
                        }
                        else
                        {
                            RememberInlineLoadIfObject(call.Receiver, definitions, lookup, instanceLoadsAtKlassOffsets);
                        }

                        var operatorType = LoadOwnerAnalysis.OperatorUseType(call);
                        var metadataParams = lookup is IMethodReturnTypeLookup sigs && call.Method is { } opCallee
                            ? (sigs.MethodParameterTypes(opCallee) ?? sigs.MethodParameterTypesInScope(opCallee) ?? default)
                            : default;
                        for (var argIndex = 0; argIndex < call.Arguments.Length; argIndex++)
                        {
                            var argument = call.Arguments[argIndex];
                            if (argument is SemanticExpression.Local argLocal)
                            {
                                objectUses.Add(argLocal.Id);
                                TypeKey? expected = null;
                                var paramConstraint = !call.ParameterTypes.IsDefaultOrEmpty && argIndex < call.ParameterTypes.Length
                                    ? call.ParameterTypes[argIndex]
                                    : !metadataParams.IsDefaultOrEmpty && argIndex < metadataParams.Length
                                        ? metadataParams[argIndex]
                                        : null;
                                if (paramConstraint is not null)
                                {
                                    expected = paramConstraint switch
                                    {
                                        TypeConstraint.ManagedValue mv => mv.Type,
                                        TypeConstraint.ManagedReference mr => mr.Type,
                                        TypeConstraint.ManagedByRef mbr => mbr.Type,
                                        _ => null
                                    };
                                }
                                else if (operatorType is { Name.Length: > 0 } operand
                                    && argIndex == 0
                                    && argument.Type is TypeConstraint.Unknown
                                    && call.DisplayName is "op_Addition" or "op_Subtraction")
                                {
                                    expected = operand;
                                }

                                if (expected is { Name.Length: > 0 } resolvedArgOwner
                                    && SharedGenericUseFolding.ConcreteWitness(resolvedArgOwner) is { } concreteArgOwner)
                                {
                                    LoadOwnerAnalysis.RecordUse(fromCalls, argLocal.Id, concreteArgOwner);
                                }
                            }
                            else
                            {
                                RememberInlineLoadIfObject(argument, definitions, lookup, instanceLoadsAtKlassOffsets);
                            }
                        }

                        break;

                    case SemanticExpression.Field { IsStatic: false, Receiver: { } fieldReceiver } field:
                        if (fieldReceiver is SemanticExpression.Local fieldLocal)
                        {
                            objectUses.Add(fieldLocal.Id);
                            if (SharedGenericUseFolding.ConcreteWitness(field.Key.DeclaringType) is { } fieldOwner)
                            {
                                LoadOwnerAnalysis.RecordUse(fromFields, fieldLocal.Id, fieldOwner);
                            }
                        }
                        else
                        {
                            RememberInlineLoadIfObject(fieldReceiver, definitions, lookup, instanceLoadsAtKlassOffsets);
                        }

                        if (SharedGenericUseFolding.ConcreteWitness(field.Key.DeclaringType) is { } slotOwner
                            && (LoadOwnerAnalysis.TryEquivalentLoadSlot(fieldReceiver, definitions, out var token, out var slotOffset)
                                || fieldReceiver is SemanticExpression.Local receiverLocal
                                    && definitions.TryGetValue(receiverLocal.Id, out var receiverDef)
                                    && LoadOwnerAnalysis.TryEquivalentLoadSlot(receiverDef, definitions, out token, out slotOffset)))
                        {
                            RecordSlotUse(slotTypes, (token, slotOffset), slotOwner);
                        }

                        break;

                    case SemanticExpression.Unary { Operator: "as" or "cast", Operand: var operand }:
                        if (operand is SemanticExpression.Local castLocal)
                        {
                            objectUses.Add(castLocal.Id);
                        }
                        else
                        {
                            RememberInlineLoadIfObject(operand, definitions, lookup, instanceLoadsAtKlassOffsets);
                        }

                        break;

                    case SemanticExpression.Binary { Operator: "==" or "!=" or "eq" or "ne" } comparison:
                        if (comparison.Left is SemanticExpression.Local leftLocal && IsKlassTypeInfo(comparison.Right, layout))
                        {
                            klassComparedLocals.Add(leftLocal.Id);
                        }
                        else if (comparison.Right is SemanticExpression.Local rightLocal && IsKlassTypeInfo(comparison.Left, layout))
                        {
                            klassComparedLocals.Add(rightLocal.Id);
                        }

                        break;

                    case SemanticExpression.Binary { Operator: "+" } sum:
                        RecordAddressBase(sum.Left, sum.Right, addressBases);
                        RecordAddressBase(sum.Right, sum.Left, addressBases);
                        break;

                    case SemanticExpression.RuntimeIntrinsic intrinsic:
                        if (intrinsic.Name is "load.unknown" or "load.compound")
                        {
                            if (intrinsic.Arguments.Length >= 1 && intrinsic.Arguments[0] is SemanticExpression.Local loadBase)
                            {
                                dataLoadBases.Add(loadBase.Id);
                                if (intrinsic.Name == "load.unknown" && intrinsic.Arguments.Length == 1)
                                {
                                    objectUses.Add(loadBase.Id);
                                }

                                if (intrinsic.Arguments.Length == 2)
                                {
                                    RecordAddressBase(loadBase, intrinsic.Arguments[1], addressBases);
                                    if (intrinsic.Name == "load.unknown"
                                        && RuntimeStructureQueries.TryConstant(intrinsic.Arguments[1], out var klassDisp)
                                        && IsCandidateKlassOffset(lookup, layout, klassDisp))
                                    {
                                        klassOffsetLoads.Add((loadBase.Id, klassDisp));
                                    }
                                }
                            }
                        }
                        else if (intrinsic.Name == "load.compound_part"
                            && intrinsic.Arguments is [SemanticExpression.Local wide, var lane]
                            && RuntimeStructureQueries.TryConstant(lane, out var laneIndex)
                            && laneIndex >= 1)
                        {
                            laneExtracted.Add(wide.Id);
                        }
                        else if (intrinsic.Name == "ptr.add"
                            && intrinsic.Arguments is [var first, var second])
                        {
                            if (first is SemanticExpression.Constant && second is SemanticExpression.Local)
                            {
                                RecordAddressBase(second, first, addressBases);
                            }
                            else
                            {
                                RecordAddressBase(first, second, addressBases);
                            }
                        }
                        else if (intrinsic.Name is WritebackFolding.AddressWriteback or WritebackFolding.StoreWriteback
                            && intrinsic.Arguments is [var wbBase, var wbStep])
                        {
                            RecordAddressBase(wbBase, wbStep, addressBases);
                        }

                        break;
                }
            }
        }

        if (reaching is not null)
        {
            foreach (var (id, value) in reaching)
            {
                if (referenceLocals.Contains(id) && LoadOwnerAnalysis.IsNullLiteral(value, definitions))
                {
                    continue;
                }

                if (LoadOwnerAnalysis.IsCountLike(value, definitions)
                    || LoadOwnerAnalysis.IsCountLike(SemanticDefinitions.Deref(value, definitions), definitions))
                {
                    unreliable.Add(id);
                }
            }
        }

        // 1. 传播 storeBases / mergedLoadBases / objectUses 的局部拷贝链。
        PropagateCopySources(storeBases, copySources);
        var mergedLoadBases = new HashSet<int>(dataLoadBases.Where(id => assignCounts.GetValueOrDefault(id) > 1));
        PropagateCopySources(mergedLoadBases, copySources);
        var mergedReceivers = new HashSet<int>(callReceivers.Where(id => assignCounts.GetValueOrDefault(id) > 1 && !definitions.ContainsKey(id)));

        // 单步反向传播 copy = source（保持与原实现严格一致的传递范围）。
        foreach (var (copy, sources) in copySources)
        {
            if (objectUses.Contains(copy))
            {
                foreach (var src in sources)
                {
                    objectUses.Add(src);
                }
            }
        }

        // 2. klass 位移上的实例字段例外 + klass 指针加载目标。
        foreach (var (loadedId, load) in loadAssigns)
        {
            if (objectUses.Contains(loadedId)
                && load.Arguments is [var receiver, var displacement]
                && RuntimeStructureQueries.TryConstant(displacement, out var offset)
                && RuntimeStructureQueries.IsKlassPointerDisplacement(lookup, offset)
                && LoadOwnerAnalysis.ReceiverKey(receiver) != int.MinValue
                && !RuntimeStructureQueries.IsKlassPointer(receiver, definitions))
            {
                instanceLoadsAtKlassOffsets.Add((LoadOwnerAnalysis.ReceiverKey(receiver), offset));
            }
        }

        var klassUsed = new HashSet<int>(klassComparedLocals);
        foreach (var (basisId, offset) in klassOffsetLoads)
        {
            if (!instanceLoadsAtKlassOffsets.Contains((basisId, offset)))
            {
                klassUsed.Add(basisId);
            }
        }

        var klassLoads = new HashSet<int>();
        if (klassUsed.Count > 0)
        {
            foreach (var (targetId, load) in loadAssigns)
            {
                if (load.Name == "load.unknown"
                    && load.Arguments is [var klassBase]
                    && klassUsed.Contains(targetId)
                    && !(layout is not null && RuntimeStructureQueries.TryStaticStorageOwner(klassBase, definitions, layout, context) is not null))
                {
                    klassLoads.Add(targetId);
                }
            }
        }

        // 3. 合成 receiverUses、剔除不可靠宿主、合并集合元素类型并共享同址 load 宿主。
        var receiverUses = MergeReceiverUses(fromLocals, fromFields, fromCalls, definitions);
        foreach (var id in unreliable)
        {
            receiverUses.Remove(id);
        }

        foreach (var (id, maybeElement) in collectionOwners)
        {
            if (maybeElement is { } element
                && (!receiverUses.TryGetValue(id, out var existing)
                    || SharedGenericUseFolding.ConcreteWitness(existing) is null))
            {
                receiverUses[id] = element;
            }
        }

        LoadOwnerAnalysis.ShareIdentityCopies(definitions, receiverUses);
        var equivalentLoadOwners = BuildEquivalentLoadOwners(definitions, slotTypes, receiverUses);

        return new LoadMethodAnalysis(
            method,
            definitions,
            receiverUses,
            unreliable,
            equivalentLoadOwners,
            dataLoadBases,
            storeBases,
            addressBases,
            mergedLoadBases,
            mergedReceivers,
            instanceLoadsAtKlassOffsets,
            klassLoads,
            laneExtracted,
            callReceivers);
    }

    private static void RecordAddressBase(SemanticExpression basis, SemanticExpression step, HashSet<int> addressBases)
    {
        if (basis is SemanticExpression.Local local
            && SemanticConstants.TryInt64(step, out var offset)
            && offset != 0)
        {
            addressBases.Add(local.Id);
        }
    }

    private static bool IsCandidateKlassOffset(IInstanceFieldLookup lookup, IStaticFieldLookup? layout, long offset) =>
        RuntimeStructureQueries.IsKlassPointerDisplacement(lookup, offset)
        || layout?.TypeHierarchyDepthDisplacement is { } depth && offset == depth
        || layout?.InterfaceOffsetsCountDisplacement is { } itfCount && offset == itfCount
        || layout?.InterfaceOffsetsDisplacement is { } itfOffsets && offset == itfOffsets
        || layout?.VtableDisplacement is { } vtable && offset >= vtable;

    private static bool IsKlassTypeInfo(SemanticExpression expression, IStaticFieldLookup? layout)
    {
        if (expression is SemanticExpression.RuntimeIntrinsic intrinsic
            && (intrinsic.Name.StartsWith("metadata.type:", StringComparison.Ordinal)
                || intrinsic.Name.StartsWith("typeof:", StringComparison.Ordinal)))
        {
            return true;
        }

        return expression is SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown",
                Arguments: [_, var displacement]
            }
            && RuntimeStructureQueries.TryConstant(displacement, out var offset)
            && layout?.DefaultsClassAt(offset) is not null;
    }

    private static void RememberInlineLoadIfObject(
        SemanticExpression? expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup lookup,
        HashSet<(int ReceiverKey, long Offset)> allowed)
    {
        if (expression is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown" or "load.compound",
                Arguments: [var receiver, var displacement]
            }
            || !RuntimeStructureQueries.TryConstant(displacement, out var offset)
            || !RuntimeStructureQueries.IsKlassPointerDisplacement(lookup, offset)
            || LoadOwnerAnalysis.ReceiverKey(receiver) == int.MinValue
            || RuntimeStructureQueries.IsKlassPointer(receiver, definitions))
        {
            return;
        }

        allowed.Add((LoadOwnerAnalysis.ReceiverKey(receiver), offset));
    }

    private static void PropagateCopySources(HashSet<int> set, Dictionary<int, List<int>> copySources)
    {
        if (set.Count == 0 || copySources.Count == 0)
        {
            return;
        }

        var work = new Queue<int>(set);
        while (work.Count > 0)
        {
            var id = work.Dequeue();
            if (!copySources.TryGetValue(id, out var sources))
            {
                continue;
            }

            foreach (var src in sources)
            {
                if (set.Add(src))
                {
                    work.Enqueue(src);
                }
            }
        }
    }

    private static Dictionary<int, TypeKey> MergeReceiverUses(
        Dictionary<int, TypeKey?> fromLocals,
        Dictionary<int, TypeKey?> fromFields,
        Dictionary<int, TypeKey?> fromCalls,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var merged = new Dictionary<int, TypeKey>();
        foreach (var id in fromLocals.Keys
            .Concat(fromFields.Keys)
            .Concat(fromCalls.Keys)
            .Distinct())
        {
            if (fromLocals.GetValueOrDefault(id) is { } localType
                && SharedGenericUseFolding.ConcreteWitness(localType) is { })
            {
                merged[id] = localType;
            }
            else if (fromFields.GetValueOrDefault(id) is { } fieldType)
            {
                merged[id] = fieldType;
            }
            else if (fromCalls.GetValueOrDefault(id) is { } callType)
            {
                merged[id] = callType;
            }
        }

        LoadOwnerAnalysis.ShareIdentityCopies(definitions, merged);
        return merged;
    }

    private static Dictionary<(string Token, long Offset), TypeKey>? BuildEquivalentLoadOwners(
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        Dictionary<(string Token, long Offset), TypeKey?> slotTypes,
        Dictionary<int, TypeKey> uses)
    {
        var groups = new Dictionary<(string Token, long Offset), List<int>>();
        foreach (var (id, value) in definitions)
        {
            if (!LoadOwnerAnalysis.TryEquivalentLoadSlot(value, definitions, out var token, out var offset))
            {
                continue;
            }

            var key = (token, offset);
            if (!groups.TryGetValue(key, out var ids))
            {
                groups[key] = ids = [];
            }

            ids.Add(id);
        }

        foreach (var (key, ids) in groups)
        {
            SharedGenericUseFolding.ShareJoinedUses(ids, uses);
            if (!slotTypes.TryGetValue(key, out var typed) || typed is not { } owner)
            {
                continue;
            }

            foreach (var id in ids)
            {
                if (!uses.TryGetValue(id, out var existing)
                    || SharedGenericUseFolding.ConcreteWitness(existing) is null)
                {
                    uses[id] = owner;
                }
            }
        }

        var owners = new Dictionary<(string Token, long Offset), TypeKey>();
        foreach (var (key, ids) in groups)
        {
            TypeKey? joined = slotTypes.GetValueOrDefault(key);
            foreach (var id in ids)
            {
                if (!uses.TryGetValue(id, out var type))
                {
                    continue;
                }

                if (joined is null)
                {
                    joined = type;
                }
                else if (!TypeKey.SameDefinition(joined.Value, type))
                {
                    joined = null;
                    break;
                }
            }

            if (joined is { } unique)
            {
                owners[key] = unique;
            }
        }

        foreach (var (key, typed) in slotTypes)
        {
            if (typed is { } owner)
            {
                owners.TryAdd(key, owner);
            }
        }

        return owners.Count == 0 ? null : owners;
    }

    private static void RecordSlotUse(
        Dictionary<(string Token, long Offset), TypeKey?> found,
        (string Token, long Offset) key,
        TypeKey type)
    {
        if (!found.TryGetValue(key, out var existing))
        {
            found[key] = type;
            return;
        }

        if (existing is { } current && !TypeKey.SameDefinition(current, type))
        {
            found[key] = null;
        }
    }
}

/// <summary>
/// 负载宿主类型推断、计数型假宿主剔除与同址/拷贝等价传播辅助。
/// </summary>
internal static class LoadOwnerAnalysis
{
    /// <summary>比这大的整数常量不当计数：那是页地址或只读表基址。</summary>
    private const long MaxCountLikeConstant = 1L << 20;

    internal static HashSet<int> CollectDataLoadBases(IEnumerable<SemanticStatement> statements)
    {
        var bases = new HashSet<int>();
        foreach (var statement in statements)
        {
            foreach (var expression in SemanticExpressionWalk.All(statement))
            {
                if (expression is SemanticExpression.RuntimeIntrinsic
                    {
                        Name: "load.unknown" or "load.compound",
                        Arguments: [SemanticExpression.Local local, ..]
                    })
                {
                    bases.Add(local.Id);
                }
            }
        }

        return bases;
    }

    internal static int ReceiverKey(SemanticExpression receiver) =>
        receiver switch
        {
            SemanticExpression.Local local => local.Id,
            SemanticExpression.Parameter parameter => unchecked((int)0x40000000 + parameter.Index),
            _ => int.MinValue
        };

    internal static bool IsNullLiteral(SemanticExpression value, IReadOnlyDictionary<int, SemanticExpression> definitions) =>
        IsZeroConstant(value) || IsZeroConstant(SemanticDefinitions.Deref(value, definitions));

    internal static bool IsZeroConstant(SemanticExpression expression) =>
        RuntimeStructureQueries.TryConstant(expression, out var value) && value == 0;

    internal static bool IsUnreliableOwnerAssignment(
        SemanticExpression.Local local,
        SemanticExpression value,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup lookup,
        TypeKey context)
    {
        var bound = SemanticDefinitions.Deref(value, definitions);
        if (local.Type is TypeConstraint.ManagedReference && IsNullLiteral(value, definitions))
        {
            return false;
        }

        if (IsCountLike(value, definitions) || IsCountLike(bound, definitions))
        {
            return true;
        }

        return ConcreteManaged(local.Type) is { } declared
            && ConcreteManaged(bound.Type) is { } assigned
            && !TypeKey.SameDefinition(declared, assigned)
            && lookup.IsAssignableTo(assigned, declared, context) != true
            && lookup.IsAssignableTo(declared, assigned, context) != true;
    }

    internal static TypeKey? CollectionElementType(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var current = SemanticDefinitions.Deref(expression, definitions);
        if (current is SemanticExpression.Call call
            && SharedGenericUseFolding.RecoverCollectionElement(call, definitions) is { } fromCall)
        {
            return fromCall;
        }

        if (current is SemanticExpression.ArrayElement element
            && SharedGenericUseFolding.CollectionElement(ConcreteManaged(element.Array.Type)) is { } fromArray)
        {
            return fromArray;
        }

        if (current is SemanticExpression.Call or SemanticExpression.ArrayElement)
        {
            return null;
        }

        return SharedGenericUseFolding.CollectionElement(ConcreteManaged(current.Type));
    }

    internal static TypeKey? ConcreteManaged(TypeConstraint type) =>
        type switch
        {
            TypeConstraint.ManagedReference { Type: { } key } =>
                SharedGenericUseFolding.ConcreteWitness(key),
            TypeConstraint.ManagedValue { Type: { } key } =>
                SharedGenericUseFolding.ConcreteWitness(key),
            _ => null
        };

    internal static void ShareIdentityCopies(
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        Dictionary<int, TypeKey> uses)
    {
        var parent = new Dictionary<int, int>();
        foreach (var (id, value) in definitions)
        {
            if (value is SemanticExpression.Local source)
            {
                Union(parent, id, source.Id);
            }
        }

        var members = new Dictionary<int, List<int>>();
        foreach (var id in parent.Keys)
        {
            var root = Find(parent, id);
            if (!members.TryGetValue(root, out var ids))
            {
                members[root] = ids = [];
            }

            ids.Add(id);
        }

        foreach (var ids in members.Values)
        {
            SharedGenericUseFolding.ShareJoinedUses(ids, uses);
        }
    }

    internal static bool TryEquivalentLoadSlot(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out string token,
        out long offset)
    {
        token = "";
        offset = 0;
        var current = SemanticDefinitions.Deref(expression, definitions);
        if (current is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown" or "load.compound",
                Arguments: [var address, var displacement]
            }
            || !RuntimeStructureQueries.TryConstant(displacement, out offset)
            || offset < 0)
        {
            return false;
        }

        var basis = address;
        if (address is SemanticExpression.Local or SemanticExpression.Parameter)
        {
            var peeled = SemanticDefinitions.Deref(address, definitions);
            if (peeled is SemanticExpression.Local or SemanticExpression.Parameter)
            {
                basis = peeled;
            }
        }
        else
        {
            basis = SemanticDefinitions.Deref(address, definitions);
        }

        token = LoadSlotToken(basis);
        return token.Length > 0;
    }

    private static string LoadSlotToken(SemanticExpression basis) =>
        basis switch
        {
            SemanticExpression.Local local => $"l{local.Id}",
            SemanticExpression.Parameter parameter => $"p{parameter.Index}",
            SemanticExpression.Field field =>
                $"f:{field.Key.DeclaringType.Assembly}:{field.Key.DeclaringType.Namespace}:{field.Key.DeclaringType.Name}:{field.Key.Name}",
            _ => ""
        };

    private static int Find(Dictionary<int, int> parent, int id)
    {
        if (!parent.TryGetValue(id, out var current))
        {
            parent[id] = id;
            return id;
        }

        if (current != id)
        {
            current = Find(parent, current);
            parent[id] = current;
        }

        return current;
    }

    private static void Union(Dictionary<int, int> parent, int left, int right)
    {
        left = Find(parent, left);
        right = Find(parent, right);
        if (left != right)
        {
            parent[left] = right;
        }
    }

    internal static TypeKey? AssignedUseType(
        SemanticExpression target,
        IReadOnlyDictionary<int, TypeKey> receiverUses)
    {
        if (target is SemanticExpression.Local local)
        {
            if (target.Type is TypeConstraint.ManagedValue { Type: { Name.Length: > 0 } declared })
            {
                return declared;
            }

            return receiverUses.TryGetValue(local.Id, out var usedAs) ? usedAs : null;
        }

        return target is SemanticExpression.Field
            {
                Type: TypeConstraint.ManagedValue { Type: { Name.Length: > 0 } fieldType }
            }
            ? fieldType
            : null;
    }

    internal static TypeKey? OperatorUseType(SemanticExpression.Call call) =>
        call.DisplayName is "op_Multiply" or "op_Addition" or "op_Subtraction" or "op_Division"
            ? call.Method?.DeclaringType
            : null;

    internal static void RecordUse(Dictionary<int, TypeKey?> found, int id, TypeKey type)
    {
        if (!found.TryGetValue(id, out var existing))
        {
            found[id] = type;
            return;
        }

        if (existing is { } key && !TypeKey.SameDefinition(key, type))
        {
            found[id] = null;
        }
    }

    internal static TypeKey? ClosedOwnerType(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        TypeKey? context,
        IInstanceFieldLookup lookup,
        IReadOnlyDictionary<int, TypeKey>? receiverUses = null,
        IReadOnlySet<int>? unreliableOwners = null,
        IReadOnlyDictionary<(string Token, long Offset), TypeKey>? equivalentLoadOwners = null)
    {
        if (OwnerType(expression, definitions, context, receiverUses, unreliableOwners, lookup, equivalentLoadOwners)
                is { } owner
            && !RuntimeStructureQueries.IsUnboundTypeParameter(owner))
        {
            return owner;
        }

        return ClosedFieldOwner(
            expression,
            definitions,
            context,
            lookup,
            receiverUses,
            unreliableOwners,
            equivalentLoadOwners);
    }

    private static TypeKey? ClosedFieldOwner(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        TypeKey? context,
        IInstanceFieldLookup lookup,
        IReadOnlyDictionary<int, TypeKey>? receiverUses,
        IReadOnlySet<int>? unreliableOwners,
        IReadOnlyDictionary<(string Token, long Offset), TypeKey>? equivalentLoadOwners = null)
    {
        var current = SemanticDefinitions.Deref(expression, definitions);
        if (current is SemanticExpression.Field { Receiver: { } fieldReceiver } field
            && OwnerType(fieldReceiver, definitions, context, receiverUses, unreliableOwners, equivalentLoadOwners: equivalentLoadOwners)
                is { } fieldOwner
            && !RuntimeStructureQueries.IsUnboundTypeParameter(fieldOwner)
            && lookup.FindInstanceFieldByName(fieldOwner, field.Key.Name, context) is { } named
            && FieldOwnerKey(named.Type) is { } fromField
            && !RuntimeStructureQueries.IsUnboundTypeParameter(fromField))
        {
            return fromField;
        }

        if (current is SemanticExpression.Call { Receiver: { } callReceiver } call
            && PropertyStem(call.Method?.Name ?? call.DisplayName) is { } stem
            && OwnerType(callReceiver, definitions, context, receiverUses, unreliableOwners, equivalentLoadOwners: equivalentLoadOwners)
                is { } callOwner
            && !RuntimeStructureQueries.IsUnboundTypeParameter(callOwner)
            && lookup.FindInstanceFieldByName(callOwner, stem, context) is { } property
            && FieldOwnerKey(property.Type) is { } fromProperty
            && !RuntimeStructureQueries.IsUnboundTypeParameter(fromProperty))
        {
            return fromProperty;
        }

        return null;
    }

    private static string? PropertyStem(string name)
    {
        if (name.StartsWith("get_", StringComparison.Ordinal) && name.Length > 4)
        {
            return name[4..];
        }

        return string.IsNullOrEmpty(name) ? null : name;
    }

    private static TypeKey? FieldOwnerKey(TypeConstraint type) =>
        type switch
        {
            TypeConstraint.ManagedReference { Type: { } key } => key,
            TypeConstraint.ManagedValue { Type: { } key } => key,
            TypeConstraint.ManagedByRef { Type: { } key } => key,
            _ => null
        };

    internal static TypeKey? OwnerType(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        TypeKey? context,
        IReadOnlyDictionary<int, TypeKey>? receiverUses = null,
        IReadOnlySet<int>? unreliableOwners = null,
        IInstanceFieldLookup? lookup = null,
        IReadOnlyDictionary<(string Token, long Offset), TypeKey>? equivalentLoadOwners = null)
    {
        var current = SemanticDefinitions.Deref(expression, definitions);
        if (IsCountLike(current, definitions))
        {
            return null;
        }

        if (RuntimeStructureQueries.TypeInfoOwner(current, definitions) is { } typeInfoOwner)
        {
            return typeInfoOwner;
        }

        if (RuntimeStructureQueries.IsRegisterPassedValue(current, lookup, context))
        {
            return null;
        }

        var unreliable = false;
        if (expression is SemanticExpression.Local localExpr)
        {
            var localId = localExpr.Id;
            unreliable = unreliableOwners is not null && unreliableOwners.Contains(localId);
            if (!unreliable
                && lookup is not null
                && context is { } structContext
                && localExpr.Type is TypeConstraint.ManagedValue
                && RuntimeStructureQueries.StructHeadOwner(localExpr, definitions, lookup, structContext) is { } headOwner)
            {
                return headOwner;
            }

            if (localExpr.Type is TypeConstraint.ManagedReference
                && current is SemanticExpression.Field { Type: TypeConstraint.ManagedValue { Type: { } held } }
                && !ReferenceEquals(current, localExpr)
                && !RuntimeStructureQueries.IsUnboundTypeParameter(held))
            {
                return held;
            }

            if (!unreliable
                && receiverUses is not null
                && receiverUses.TryGetValue(localId, out var fromUse)
                && SharedGenericUseFolding.ConcreteWitness(fromUse) is { } usedOwner)
            {
                return usedOwner;
            }

            if (!unreliable
                && ConcreteManaged(localExpr.Type) is { } localOwner
                && !RuntimeStructureQueries.IsUnboundTypeParameter(localOwner))
            {
                return localOwner;
            }
        }

        TypeKey? typed = current switch
        {
            SemanticExpression.NewObject created => created.ObjectType,
            SemanticExpression.Field { Type: TypeConstraint.ManagedValue { Type: { } value } }
                when !RuntimeStructureQueries.IsUnboundTypeParameter(value) =>
                value,
            SemanticExpression.Field { Type: TypeConstraint.ManagedReference { Type: { } reference } }
                when !RuntimeStructureQueries.IsUnboundTypeParameter(reference) =>
                reference,
            SemanticExpression.Call call
                when IsCurrentGetter(call)
                    && EnumeratorCurrentElement(call.Receiver, definitions) is { } currentElement =>
                currentElement,
            { Type: TypeConstraint.ManagedReference { Type: { } type } }
                when !unreliable
                    && SharedGenericUseFolding.ConcreteWitness(type) is { }
                    && !RuntimeStructureQueries.IsUnboundTypeParameter(type) =>
                type,
            { Type: TypeConstraint.ManagedValue { Type: { } valueType } }
                when !unreliable
                    && SharedGenericUseFolding.ConcreteWitness(valueType) is { }
                    && !RuntimeStructureQueries.IsUnboundTypeParameter(valueType) =>
                valueType,
            _ => null
        };
        if (typed is not null)
        {
            return typed;
        }

        if (CollectionElementType(current, definitions) is { } elementOwner
            && !RuntimeStructureQueries.IsUnboundTypeParameter(elementOwner)
            && current is SemanticExpression.Call or SemanticExpression.ArrayElement)
        {
            return elementOwner;
        }

        if (EquivalentLoadOwner(current, definitions, equivalentLoadOwners) is { } loadOwner)
        {
            return loadOwner;
        }

        // 值类型实例方法的 this 经常还是 NativePointer；宿主类型就是声明类型。
        return current is SemanticExpression.Parameter { Index: -1 }
            && context is { Name.Length: > 0 }
            ? context
            : null;
    }

    private static TypeKey? EquivalentLoadOwner(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<(string Token, long Offset), TypeKey>? equivalentLoadOwners) =>
        equivalentLoadOwners is { Count: > 0 }
        && TryEquivalentLoadSlot(expression, definitions, out var token, out var offset)
        && equivalentLoadOwners.TryGetValue((token, offset), out var owner)
        && SharedGenericUseFolding.ConcreteWitness(owner) is { }
            ? owner
            : null;

    private static bool IsCurrentGetter(SemanticExpression.Call call) =>
        call.DisplayName is "get_Current" or "Current"
        || call.Method?.Name is "get_Current" or "Current";

    private static TypeKey? EnumeratorCurrentElement(
        SemanticExpression? enumerator,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        TypeKey? key = enumerator?.Type switch
        {
            TypeConstraint.ManagedReference { Type: { } named } => named,
            TypeConstraint.ManagedValue { Type: var value } => value,
            _ => null
        };
        if (key is { Arguments.Length: 1 } typed
            && typed.Name.Contains("Enumerator", StringComparison.Ordinal))
        {
            return SharedGenericUseFolding.ConcreteWitness(typed.Arguments[0]) is null ? null : typed.Arguments[0];
        }

        var source = enumerator is null
            ? null
            : SemanticDefinitions.Deref(enumerator, definitions);
        if (source is SemanticExpression.Call getter
            && (getter.DisplayName is "GetEnumerator"
                || getter.Method?.Name is "GetEnumerator")
            && getter.Receiver?.Type is TypeConstraint.ManagedReference
            {
                Type: { Arguments.Length: 1 } collection
            })
        {
            return collection.Arguments[0];
        }

        return null;
    }

    internal static bool IsCountLike(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        int pointerSize = 8)
    {
        if (expression is SemanticExpression.Field field)
        {
            return IsCountField(field);
        }

        // 仅托管数组元素读（`int[]`/`float[]`）可按计数类标量看待；非托管裸指针解引用（`*(long*)ptr`）
        // 承载的完全可能是指针（如 IL2CPP MethodInfo*/Il2CppClass* 链路），绝不能当成无指针计数剥离后续偏移。
        if (expression is SemanticExpression.ArrayElement { Array.Type: not TypeConstraint.NativePointer }
            && expression.Type is TypeConstraint.Integer or TypeConstraint.Float)
        {
            return true;
        }

        if (expression is SemanticExpression.Constant constant
            && expression.Type is TypeConstraint.Integer or TypeConstraint.Float)
        {
            return !SemanticConstants.TryInt64(constant, out var magnitude)
                || (magnitude > -MaxCountLikeConstant && magnitude < MaxCountLikeConstant);
        }

        if (expression is SemanticExpression.Call
            && expression.Type is TypeConstraint.Integer or TypeConstraint.Float)
        {
            return true;
        }

        if (expression is SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown" or "load.compound",
                Arguments: [var bas, var offset]
            }
            && RuntimeStructureQueries.TryConstant(offset, out var displacement))
        {
            var arrayLengthOffset = ManagedArrayType.LayoutFor(pointerSize).LengthOffset;
            var stringLengthOffset = RuntimeStructureQueries.StringLengthOffsetFor(pointerSize);
            if (displacement == arrayLengthOffset
                && ArrayAddressing.IsArrayTyped(bas, definitions))
            {
                return true;
            }

            if (displacement == stringLengthOffset
                && RuntimeStructureQueries.StringTypeOf(bas, definitions) is not null)
            {
                return true;
            }
        }

        return false;
    }

    private static bool IsCountField(SemanticExpression.Field field) =>
        field.Key.Name == "Length"
            && ManagedArrayType.RankOf(field.Key.DeclaringType.Name) >= 1
        || field.Key.Name == "_stringLength"
            && field.Key.DeclaringType.Namespace == "System"
            && field.Key.DeclaringType.Name == "String"
        || WellKnownBclMembers.PropertyName(field.Key) == "Count"
            && field.Type is TypeConstraint.Integer;

    internal static SemanticExpression PeelIntegerCompare(
        SemanticExpression.Binary binary,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        LoadMethodAnalysis analysis,
        ref int folded)
    {
        if (binary.Operator is not ("==" or "!=" or "eq" or "ne"))
        {
            return binary;
        }

        if (IsZeroConstant(binary.Right)
            && TryCountLikeBound(binary.Left, definitions, analysis) is { } left)
        {
            folded++;
            return binary with { Left = left };
        }

        if (IsZeroConstant(binary.Left)
            && TryCountLikeBound(binary.Right, definitions, analysis) is { } right)
        {
            folded++;
            return binary with { Right = right };
        }

        return binary;
    }

    private static SemanticExpression? TryCountLikeBound(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        LoadMethodAnalysis analysis)
    {
        var bound = SemanticDefinitions.Deref(expression, definitions);
        return !ReferenceEquals(bound, expression)
            && bound is not SemanticExpression.Constant
            && ReadCount(expression, bound, definitions, analysis) is { } read
            && !ReferenceEquals(read, expression)
            ? read
            : null;
    }

    private static bool IsLaterMember(SemanticExpression.Field field, IInstanceFieldLookup lookup) =>
        lookup.ValueTypeInstanceFields(field.Key.DeclaringType, field.Key.DeclaringType) is { Length: > 0 } layout
        && layout.FirstOrDefault(member => member.Key.Name == field.Key.Name) is { Offset: > 0 };

    internal static SemanticExpression? TryPeelCountHost(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlySet<int>? unreliableOwners,
        IInstanceFieldLookup lookup,
        LoadMethodAnalysis analysis)
    {
        if (expression is SemanticExpression.Field { IsStatic: false, Receiver: { } receiver } field)
        {
            if (IsCountField(field))
            {
                return null;
            }

            if (receiver is SemanticExpression.Local { Type: TypeConstraint.ManagedValue } valueLocal)
            {
                return unreliableOwners?.Contains(valueLocal.Id) == true
                    && field.Type is not TypeConstraint.ManagedValue
                    && !IsLaterMember(field, lookup)
                        ? analysis.ReachingScalar(valueLocal, definitions)
                        : null;
            }

            var bound = SemanticDefinitions.Deref(receiver, definitions);
            if (IsCountLike(bound, definitions))
            {
                return ReferenceEquals(receiver, bound)
                    ? receiver
                    : ReadCount(receiver, bound, definitions, analysis);
            }

            // 不可靠标记只需一条入边就能成立。缺少可达的标量定义时，不能用整颗值替换其字段投影。
            return receiver is SemanticExpression.Local local
                && unreliableOwners is not null
                && unreliableOwners.Contains(local.Id)
                && receiver.Type is not (TypeConstraint.ManagedReference or TypeConstraint.ManagedValue)
                && field.Type is not TypeConstraint.ManagedValue
                && !IsLaterMember(field, lookup)
                    ? receiver
                    : null;
        }

        if (expression is SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown" or "load.compound",
                Arguments: [var bas, ..]
            })
        {
            var bound = SemanticDefinitions.Deref(bas, definitions);
            return ReadCount(bas, bound, definitions, analysis);
        }

        return null;
    }

    internal static SemanticExpression? ReadCount(
        SemanticExpression basis,
        SemanticExpression bound,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        LoadMethodAnalysis analysis)
    {
        if ((bound is SemanticExpression.Call && basis.Type is not TypeConstraint.ManagedValue)
            || !IsCountLike(bound, definitions))
        {
            return null;
        }

        // 读取已求值的转换或带副作用的下标时，不能把原赋值中的调用再复制到字段、负载或比较。
        if (basis is SemanticExpression.Local local
            && (bound is SemanticExpression.Call || SemanticValueStability.HasEffects(bound)))
        {
            return TypeConstraintShape.Same(local.Type, bound.Type)
                ? local
                : analysis.ReachingScalar(local, definitions);
        }

        return bound;
    }

    internal static bool IsResolvedObjectCopy(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        HashSet<int>? visiting = null)
    {
        if (expression is SemanticExpression.Local local)
        {
            visiting ??= [];
            if (!visiting.Add(local.Id))
            {
                return false;
            }
        }

        var current = SemanticDefinitions.Deref(expression, definitions);
        if (current is SemanticExpression.Constant { Value: string })
        {
            return true;
        }

        return current is SemanticExpression.RuntimeIntrinsic
            {
                Name: "ssa.select",
                Arguments: [_, var whenTrue, var whenFalse]
            }
            && IsResolvedObjectCopy(whenTrue, definitions, visiting)
            && IsResolvedObjectCopy(whenFalse, definitions, visiting);
    }

    internal static bool HoldsReferencedObject(SemanticExpression loadReceiver) =>
        loadReceiver is SemanticExpression.Local { Type: TypeConstraint.ManagedReference };
}
