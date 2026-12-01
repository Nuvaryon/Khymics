using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public sealed record UnknownLoadFoldingResult(SemanticMethod Method, int Folded);

/// <summary>
/// 把 <c>load.unknown(obj, offset)</c> / <c>load.compound(obj, offset)</c> 收成字段读或数组元素读。
///
/// 职责边界：
/// <list type="bullet">
/// <item>运行时结构、ABI 布局与 usage 查询：<see cref="RuntimeStructureQueries"/></item>
/// <item>静态存储基址与字串字面量槽：<see cref="StaticStorageFolding"/></item>
/// <item>单趟局部角色与宿主类型分析：<see cref="LoadMethodAnalysis"/> / <see cref="LoadOwnerAnalysis"/></item>
/// <item>本类仅负责核心的 load → field / array element 改写与宽读字节守恒约束。</item>
/// </list>
/// </summary>
public static class UnknownLoadFolding
{
    private const int MaxFieldFoldDepth = 24;

    private static readonly Dictionary<int, TypeKey> EmptyUseTypes = [];
    private static readonly HashSet<int> EmptyUnreliableOwners = [];

    public static UnknownLoadFoldingResult Apply(
        SemanticMethod method,
        IInstanceFieldLookup? lookup,
        IReadOnlyDictionary<int, SemanticExpression>? reaching = null)
    {
        var result = Apply(method, lookup, reaching, null, addressLocals: []);
        // 地址局部的定义在这一趟里从地址运算收成了「那个字段」：它是字段的别名，使用点直接写成字段。
        var aliases = StorageAliasFolding.ApplyInteriorAliases(result.Method);
        return aliases.Folded == 0 ? result : new UnknownLoadFoldingResult(aliases.Method, result.Folded + aliases.Folded);
    }

    /// <param name="outerCursors">
    /// 片段（结构化之后按一段语句再折一次）看不见游标在别处的初值和步进：整方法收集的游标表由调用方带进来，
    /// 片段自己认得出的优先。
    /// </param>
    /// <param name="outerRead">片段之外整个方法里被读过的局部：片段里没人读，不等于死赋值。</param>
    internal static UnknownLoadFoldingResult Apply(
        SemanticMethod method,
        IInstanceFieldLookup? lookup,
        IReadOnlyDictionary<int, SemanticExpression>? reaching,
        IReadOnlyDictionary<int, ArrayByteCursor>? outerCursors,
        IReadOnlySet<int>? outerRead = null,
        HashSet<int>? addressLocals = null)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (lookup is null)
        {
            return new UnknownLoadFoldingResult(method, 0);
        }

        var folded = 0;
        method = StaticStorageFolding.FoldStringSlotDerefs(method, ref folded);
        method = RegisterLanes.KeepLanePrefixReads(method, lookup, ref folded);

        var definitions = SemanticDefinitions.Collect(method);
        WritebackFolding.RememberFieldAddresses(method, definitions);
        SemanticDefinitions.AddMissing(definitions, reaching);
        ArrayAddressing.AddUniformAddresses(method, definitions);

        var analysis = LoadMethodAnalysis.Analyze(method, definitions, reaching, lookup);
        var scalarUseTypes = CollectScalarUseTypes(method, lookup);
        // 地址指向结构体字段时，`+ k` 是它里面的字段：局部照旧收成那颗结构体，再按布局解。
        analysis.AddressBases.RemoveWhere(id => !definitions.TryGetValue(id, out var defined)
            || TryAddressField(defined, method.Method.DeclaringType, definitions, lookup, analysis.EquivalentLoadOwners) is not { Type: not TypeConstraint.ManagedValue });

        var cursors = ArrayAddressing.CollectByteCursors(method);
        ArrayAddressing.AddOuterCursors(cursors, outerCursors);
        var boxedLocals = InstanceOffsetFields.BoxedStackLocals(
            method,
            lookup,
            method.Method.DeclaringType);
        var stability = new SemanticValueStability(method);
        var rewritten = new Dictionary<int, SemanticBlock>();
        var preFolded = folded;

        foreach (var block in method.Blocks)
        {
            var statements = block.Statements.ToBuilder();
            var changed = false;
            var skipOverlay = BareLoadedMultiAssignLocals(block);
            var reachable = definitions.ToDictionary(entry => entry.Key, entry => entry.Value);

            for (var index = 0; index < statements.Count; index++)
            {
                var stableReachable = stability.RegisterStableDefinitionsAt(reachable, block.Id, index);
                var memoryStableReachable = stability.DefinitionsAt(reachable, block.Id, index);
                if (analysis.AddressBases.Count > 0)
                {
                    var chained = SemanticExpressionRewrite.Statement(
                        statements[index],
                        expression => expression is SemanticExpression.Call { Receiver: SemanticExpression.Local } call
                            && AddressChainReceiver(call.Receiver, analysis.AddressBases, definitions) is { } address
                            && TryAddressField(address, method.Method.DeclaringType, definitions, lookup, analysis.EquivalentLoadOwners) is { } field
                                ? call with { Receiver = field }
                                : expression);
                    if (!ReferenceEquals(chained, statements[index]))
                    {
                        statements[index] = chained;
                        changed = true;
                        folded++;
                    }
                }

                var next = IsPreservedAddressOrKlassAssign(statements[index], analysis)
                    ? statements[index]
                    : Rewrite(
                        statements[index],
                        method.Method.DeclaringType,
                        stableReachable,
                        memoryStableReachable,
                        lookup,
                        lookup as IStaticFieldLookup,
                        analysis.ReceiverUses,
                        cursors,
                        boxedLocals,
                        analysis.DataLoadBases,
                        analysis.UnreliableOwners,
                        analysis,
                        ref folded,
                        scalarUseTypes);

                next = EnforceWideReadInvariants(
                    method,
                    statements[index],
                    next,
                    definitions,
                    analysis.LaneExtracted,
                    lookup);

                if (addressLocals is not null
                    && statements[index] is SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var addressLocal }, Value: var addressValue }
                    && (IsPureFieldAddress(addressValue) || IsWritebackFieldAddress(addressValue))
                    && next is SemanticStatement.Assign { Value: SemanticExpression.Field or SemanticExpression.ArrayElement })
                {
                    addressLocals.Add(addressLocal);
                }

                if (!ReferenceEquals(next, statements[index]))
                {
                    statements[index] = next;
                    changed = true;
                }

                if (statements[index] is SemanticStatement.Assign { Target: SemanticExpression.Local local } assign
                    && !definitions.ContainsKey(local.Id)
                    && !skipOverlay.Contains(local.Id))
                {
                    reachable[local.Id] = assign.Value;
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

        var current = folded == preFolded
            ? method
            : SemanticReachability.KeepReachable(method, rewritten);
        var cleaned = DeadLocalElimination.DropUnusedPureLoads(current, outerRead);
        cleaned = StaticStorageFolding.FoldBareStaticStorageValues(cleaned, lookup, ref folded);
        cleaned = ProjectLeadingFieldOnValueMismatch(cleaned, lookup, method.Method.DeclaringType, ref folded);
        if (addressLocals is { Count: > 0 })
        {
            cleaned = StorageAliasFolding.Apply(cleaned, addressLocals);
        }

        return ReferenceEquals(cleaned, method) && folded == 0
            ? new UnknownLoadFoldingResult(method, 0)
            : new UnknownLoadFoldingResult(cleaned, folded);
    }

    private static bool IsPreservedAddressOrKlassAssign(SemanticStatement statement, LoadMethodAnalysis analysis) =>
        statement is SemanticStatement.Assign
        {
            Target: SemanticExpression.Local klassTarget,
            Value: SemanticExpression.RuntimeIntrinsic { Name: "load.unknown", Arguments.Length: 1 }
        }
        && analysis.KlassLoads.Contains(klassTarget.Id)
        || statement is SemanticStatement.Assign { Target: SemanticExpression.Local storeTarget, Value: var address }
        && (analysis.StoreBases.Contains(storeTarget.Id)
            || analysis.AddressBases.Contains(storeTarget.Id)
            || analysis.MergedLoadBases.Contains(storeTarget.Id)
            || analysis.MergedReceivers.Contains(storeTarget.Id))
        && (IsPureFieldAddress(address) || IsWritebackFieldAddress(address));

    /// <summary>
    /// 宽读字节守恒约束：防止 8B/16B 宽读被过早收窄而丢失高 lane、丢失同型/跨型值重解释、或破坏帧整体拷贝。
    /// </summary>
    private static SemanticStatement EnforceWideReadInvariants(
        SemanticMethod method,
        SemanticStatement original,
        SemanticStatement next,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        HashSet<int> laneExtracted,
        IInstanceFieldLookup lookup)
    {
        var context = method.Method.DeclaringType;
        if (original is not SemanticStatement.Assign
            {
                Value: SemanticExpression.RuntimeIntrinsic { Name: "load.compound" or "load.unknown" } originalLoad
            })
        {
            return next;
        }

        if (next is SemanticStatement.Assign
            {
                Target: SemanticExpression.Local selectTarget,
                Value: SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect" }
            }
            && originalLoad.Name == "load.compound"
            && laneExtracted.Contains(selectTarget.Id))
        {
            return original;
        }

        if (next is SemanticStatement.Assign
            {
                Target: SemanticExpression.Local wideTarget,
                Value: SemanticExpression.Field or SemanticExpression.ArrayElement
            } wideAssign
            && wideAssign.Value.Type is TypeConstraint.Float { Width: <= 32 } or TypeConstraint.Integer { Width: <= 32 }
            && (originalLoad.Name == "load.compound" || originalLoad.AccessWidth >= 8)
            && laneExtracted.Contains(wideTarget.Id))
        {
            return original;
        }

        // 宽读目标已按整颗值类型定型、读的是同一类型值开头的字节、且后续只访问落在该宽读内的字段 → 整值拷贝。
        if (originalLoad.AccessWidth > 0
            && next is SemanticStatement.Assign
            {
                Target: SemanticExpression.Local { Type: TypeConstraint.ManagedValue { Type: { } prefixType } } prefixTarget,
                Value: SemanticExpression.Field { IsStatic: false, Receiver: { Type: TypeConstraint.ManagedValue { Type: { } sourceType } } prefixSource } prefixField
            } prefixAssign
            && TypeKey.SameDefinition(prefixType, sourceType)
            && FieldOffsetInDeclaringType(prefixField, lookup, context) == 0
            && RuntimeStructureQueries.ValueByteSize(prefixField.Type, lookup, context) is { } firstBytes
            && firstBytes < originalLoad.AccessWidth
            && lookup.UnboxedInstanceSize(prefixType, context) is { } prefixSize
            && originalLoad.AccessWidth <= prefixSize
            && OnlyFieldsWithin(method, prefixTarget.Id, originalLoad.AccessWidth, lookup))
        {
            next = prefixAssign with { Value = prefixSource };
        }

        // 搬运切出来的一段按整颗值类型定了型：退回外层同类型字段。
        if (originalLoad.AccessWidth > 8
            && original is SemanticStatement.Assign { Target: SemanticExpression.Local { Type: TypeConstraint.ManagedValue { Type: var wholeType } } }
            && next is SemanticStatement.Assign { Value: SemanticExpression.Field wholeRead } wholeAssign)
        {
            SemanticExpression level = wholeRead;
            while (level is SemanticExpression.Field { Receiver: SemanticExpression.Field outer } inner
                   && !(inner.Type is TypeConstraint.ManagedValue { Type: var innerType } && TypeKey.SameDefinition(innerType, wholeType)))
            {
                level = outer;
            }

            if (!ReferenceEquals(level, wholeRead)
                && level.Type is TypeConstraint.ManagedValue { Type: var levelType }
                && TypeKey.SameDefinition(levelType, wholeType))
            {
                next = wholeAssign with { Value = level };
            }
        }

        // 目标是另一种同尺寸值类型且载体里从起点连续对上每个字段 → 构造该值类型。
        if (originalLoad.AccessWidth > 4
            && original is SemanticStatement.Assign { Target: SemanticExpression.Local { Type: TypeConstraint.ManagedValue { Type: var reinterpreted } reinterpretType } }
            && next is SemanticStatement.Assign { Value: SemanticExpression.Field { IsStatic: false, Receiver: { } carrier } leading } reinterpretAssign
            && (carrier.Type is TypeConstraint.ManagedValue { Type: var carriedValue } ? carriedValue : leading.Key.DeclaringType) is var carried
            && !TypeKey.SameDefinition(reinterpreted, carried)
            && !FactDbSemanticAdapters.IsPrimitiveValueType(reinterpreted)
            && lookup.UnboxedInstanceSize(reinterpreted, context) == originalLoad.AccessWidth
            && FieldOffsetInDeclaringType(leading, lookup, context) is { } reinterpretStart
            && lookup.ValueTypeInstanceFields(reinterpreted, context) is { IsDefaultOrEmpty: false } wantedFields
            && !ValueImageDecoding.IsEnumLayout(wantedFields)
            && CarriedFields(carried, reinterpretStart, wantedFields, lookup, context) is { } carriedFields)
        {
            next = reinterpretAssign with
            {
                Value = new SemanticExpression.NewObject(
                    reinterpreted,
                    [.. carriedFields.Select(field => (SemanticExpression)new SemanticExpression.Field(field.Key, carrier, false, field.Type, leading.Evidence))],
                    reinterpretType,
                    leading.Evidence)
            };
        }

        // 整宽写进帧的宽读不能收窄成标量字段，否则帧其余字节失去来源。
        if (originalLoad.AccessWidth > 4
            && original is SemanticStatement.Assign { Target: SemanticExpression.Local wideLocal }
            && next is SemanticStatement.Assign { Value: SemanticExpression.Field narrowRead }
            && ScalarByteWidth(narrowRead.Type) is { } narrowBytes
            && narrowBytes < originalLoad.AccessWidth
            && StoredWholeIntoFrame(method, wideLocal.Id, originalLoad.AccessWidth, definitions))
        {
            return original;
        }

        return next;
    }

    private static int? ScalarByteWidth(TypeConstraint type) => type switch
    {
        TypeConstraint.Integer { Width: > 0 } integer => Math.Max(1, integer.Width / 8),
        TypeConstraint.Enum { Underlying.Width: > 0 } enumeration => Math.Max(1, enumeration.Underlying.Width / 8),
        TypeConstraint.Float { Width: > 0 } real => real.Width / 8,
        TypeConstraint.ManagedReference or TypeConstraint.ManagedByRef or TypeConstraint.NativePointer => 8,
        _ => null
    };

    /// <summary>
    /// 值类型局部 T 被赋了另一种值类型 S 的值时，沿 S 偏移 0 的值类型字段链投影出 T；
    /// 或单字段结构体的值局部被赋了同型唯一字段时还原为整值拷贝。
    /// </summary>
    private static SemanticMethod ProjectLeadingFieldOnValueMismatch(
        SemanticMethod method,
        IInstanceFieldLookup lookup,
        TypeKey context,
        ref int folded)
    {
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            ImmutableArray<SemanticStatement>.Builder? statements = null;
            for (var index = 0; index < block.Statements.Length; index++)
            {
                if (block.Statements[index] is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local { Type: TypeConstraint.ManagedValue { Type: { } singleOwner } } singleTarget,
                        Value: SemanticExpression.Field
                        {
                            IsStatic: false,
                            Receiver: var fieldReceiver,
                            Key: var singleFieldKey,
                            Type: var singleFieldType
                        } singleField
                    } singleFieldAssign
                    && (fieldReceiver.Type switch
                    {
                        TypeConstraint.ManagedValue { Type: var valueOwner } => valueOwner,
                        TypeConstraint.ManagedReference { Type: var refOwner } => refOwner,
                        _ => (TypeKey?)null
                    }) is { } sourceOwner
                    && TypeKey.SameDefinition(singleOwner, sourceOwner)
                    && lookup.UnboxedInstanceSize(singleOwner, context) is { } singleSize
                    && FrameSlotPromotion.Width(singleFieldType) == singleSize
                    && lookup.FindInstanceField(singleOwner, 0, context) is { Key.Name: var headFieldName }
                    && string.Equals(headFieldName, singleFieldKey.Name, StringComparison.Ordinal))
                {
                    statements ??= block.Statements.ToBuilder();
                    statements[index] = singleFieldAssign with
                    {
                        Value = fieldReceiver.Type is TypeConstraint.ManagedReference
                            ? new SemanticExpression.Unary("cast", fieldReceiver, singleTarget.Type, singleField.Evidence)
                            : fieldReceiver
                    };
                    folded++;
                    continue;
                }

                if (block.Statements[index] is not SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local { Type: TypeConstraint.ManagedValue { Type: { } wanted } },
                        Value: { Type: TypeConstraint.ManagedValue { Type: { } given } } value
                    } assign
                    || TypeKey.SameDefinition(wanted, given)
                    || LeadingFieldOfType(value, given, wanted, lookup, context) is not { } projected)
                {
                    continue;
                }

                statements ??= block.Statements.ToBuilder();
                statements[index] = assign with { Value = projected };
                folded++;
            }

            if (statements is not null)
            {
                rewritten[block.Id] = new SemanticBlock(block.Id, statements.ToImmutable(), block.ExceptionSuccessors);
            }
        }

        return rewritten.Count == 0 ? method : SemanticReachability.KeepReachable(method, rewritten);
    }

    private static SemanticExpression? LeadingFieldOfType(
        SemanticExpression value,
        TypeKey owner,
        TypeKey wanted,
        IInstanceFieldLookup lookup,
        TypeKey context)
    {
        var current = value;
        for (var depth = 0; depth < 4; depth++)
        {
            if (lookup.FindInstanceField(owner, 0, context) is not { Type: TypeConstraint.ManagedValue { Type: { } inner } } leading)
            {
                return null;
            }

            current = new SemanticExpression.Field(leading.Key, current, false, leading.Type, value.Evidence);
            if (TypeKey.SameDefinition(inner, wanted))
            {
                return current;
            }

            owner = inner;
        }

        return null;
    }

    private static HashSet<int> BareLoadedMultiAssignLocals(SemanticBlock block)
    {
        var counts = new Dictionary<int, int>();
        var bare = new HashSet<int>();
        foreach (var statement in block.Statements)
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local local })
            {
                counts[local.Id] = counts.GetValueOrDefault(local.Id) + 1;
            }

            foreach (var expression in SemanticExpressionWalk.All(statement))
            {
                if (expression is SemanticExpression.RuntimeIntrinsic
                    {
                        Name: "load.unknown" or "load.compound",
                        Arguments: [SemanticExpression.Local address]
                    })
                {
                    bare.Add(address.Id);
                }
            }
        }

        return counts
            .Where(entry => entry.Value > 1 && bare.Contains(entry.Key))
            .Select(entry => entry.Key)
            .ToHashSet();
    }

    internal static int? StoreBaseIndex(SemanticStatement.StoreIntrinsic store) =>
        store.Arguments.Length < 2
            ? null
            : store.KnownAddressStart
                ?? store.Arguments.Length - (store.Arguments.Length >= 3 && SemanticConstants.TryInt64(store.Arguments[^1], out _) ? 2 : 1);

    private static SemanticExpression? AddressChainReceiver(
        SemanticExpression receiver,
        IReadOnlySet<int> addressBases,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var current = receiver;
        var offset = 0L;
        var guarded = false;
        for (var depth = 0;
             depth < 6
             && current is SemanticExpression.Local local
             && definitions.TryGetValue(local.Id, out var defined)
             && TryAddress(defined, out var owner, out var step, out _);
             depth++)
        {
            guarded |= addressBases.Contains(local.Id);
            offset += step;
            current = owner;
        }

        return guarded && offset > 0
            ? new SemanticExpression.RuntimeIntrinsic(
                "ptr.add",
                [current, new SemanticExpression.Constant(offset, new TypeConstraint.Integer(64, Signedness.Signed, receiver.Evidence), receiver.Evidence)],
                receiver.Type,
                receiver.Evidence)
            : null;
    }

    private static bool IsWritebackFieldAddress(SemanticExpression expression) =>
        expression is SemanticExpression.RuntimeIntrinsic
        {
            Name: WritebackFolding.AddressWriteback or WritebackFolding.StoreWriteback,
            Arguments: [var left, var right]
        }
        && IsBaseAndOffset(left, right);

    private static bool IsPureFieldAddress(SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.RuntimeIntrinsic { Name: "ptr.add", Arguments: [var left, var right] } => IsBaseAndOffset(left, right),
            SemanticExpression.Binary { Operator: "+", Left: var left, Right: var right } => IsBaseAndOffset(left, right),
            _ => false
        };

    private static bool IsBaseAndOffset(SemanticExpression left, SemanticExpression right) =>
        left is SemanticExpression.Constant && right is SemanticExpression.Local or SemanticExpression.Parameter && right.Type is TypeConstraint.ManagedReference
        || right is SemanticExpression.Constant && left is SemanticExpression.Local or SemanticExpression.Parameter && left.Type is TypeConstraint.ManagedReference;

    private static SemanticStatement Rewrite(
        SemanticStatement statement,
        TypeKey context,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, SemanticExpression>? memoryStableDefinitions,
        IInstanceFieldLookup lookup,
        IStaticFieldLookup? staticLookup,
        IReadOnlyDictionary<int, TypeKey> receiverUses,
        IReadOnlyDictionary<int, ArrayByteCursor>? cursors,
        HashSet<int> boxedLocals,
        IReadOnlySet<int> dataLoadBases,
        IReadOnlySet<int> unreliableOwners,
        LoadMethodAnalysis analysis,
        ref int folded,
        IReadOnlyDictionary<int, TypeConstraint>? scalarUseTypes = null) =>
        statement switch
        {
            SemanticStatement.Assign assign => assign with
            {
                Value = Rewrite(
                    assign.Value,
                    context,
                    definitions,
                    memoryStableDefinitions,
                    lookup,
                    staticLookup,
                    cursors,
                    boxedLocals,
                    analysis,
                    ref folded,
                    LoadOwnerAnalysis.AssignedUseType(assign.Target, receiverUses),
                    receiverUses,
                    assign.Target is SemanticExpression.Local local && dataLoadBases.Contains(local.Id),
                    unreliableOwners,
                    assign.Target.Type is not TypeConstraint.Unknown
                        ? assign.Target.Type
                        : assign.Target is SemanticExpression.Local targetLocal && scalarUseTypes is not null
                            ? scalarUseTypes.GetValueOrDefault(targetLocal.Id)
                            : null)
            },
            SemanticStatement.Expression expression => expression with
            {
                Value = Rewrite(
                    expression.Value,
                    context,
                    definitions,
                    memoryStableDefinitions,
                    lookup,
                    staticLookup,
                    cursors,
                    boxedLocals,
                    analysis,
                    ref folded,
                    receiverUses: receiverUses,
                    unreliableOwners: unreliableOwners)
            },
            SemanticStatement.Return { Value: { } value } returned => returned with
            {
                Value = Rewrite(
                    value,
                    context,
                    definitions,
                    memoryStableDefinitions,
                    lookup,
                    staticLookup,
                    cursors,
                    boxedLocals,
                    analysis,
                    ref folded,
                    receiverUses: receiverUses,
                    unreliableOwners: unreliableOwners)
            },
            SemanticStatement.Throw thrown => thrown with
            {
                Value = Rewrite(
                    thrown.Value,
                    context,
                    definitions,
                    memoryStableDefinitions,
                    lookup,
                    staticLookup,
                    cursors,
                    boxedLocals,
                    analysis,
                    ref folded,
                    receiverUses: receiverUses,
                    unreliableOwners: unreliableOwners)
            },
            SemanticStatement.ConditionalBranch branch => branch with
            {
                Condition = Rewrite(
                    branch.Condition,
                    context,
                    definitions,
                    memoryStableDefinitions,
                    lookup,
                    staticLookup,
                    cursors,
                    boxedLocals,
                    analysis,
                    ref folded,
                    receiverUses: receiverUses,
                    unreliableOwners: unreliableOwners)
            },
            SemanticStatement.StoreIntrinsic store when StoreBaseIndex(store) is { } basis && IsPureFieldAddress(store.Arguments[basis]) => store with
            {
                Arguments = Rewrite(
                    store.Arguments.RemoveAt(basis),
                    context,
                    definitions,
                    memoryStableDefinitions,
                    lookup,
                    staticLookup,
                    cursors,
                    boxedLocals,
                    analysis,
                    ref folded,
                    receiverUses: receiverUses,
                    unreliableOwners: unreliableOwners).Insert(basis, store.Arguments[basis])
            },
            SemanticStatement.StoreIntrinsic store => store with
            {
                Arguments = Rewrite(
                    store.Arguments,
                    context,
                    definitions,
                    memoryStableDefinitions,
                    lookup,
                    staticLookup,
                    cursors,
                    boxedLocals,
                    analysis,
                    ref folded,
                    receiverUses: receiverUses,
                    unreliableOwners: unreliableOwners)
            },
            _ => statement
        };

    private static ImmutableArray<SemanticExpression> Rewrite(
        ImmutableArray<SemanticExpression> expressions,
        TypeKey context,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, SemanticExpression>? memoryStableDefinitions,
        IInstanceFieldLookup lookup,
        IStaticFieldLookup? staticLookup,
        IReadOnlyDictionary<int, ArrayByteCursor>? cursors,
        HashSet<int> boxedLocals,
        LoadMethodAnalysis analysis,
        ref int folded,
        TypeKey? usedAs = null,
        IReadOnlyDictionary<int, TypeKey>? receiverUses = null,
        IReadOnlySet<int>? unreliableOwners = null,
        ImmutableArray<TypeConstraint> expectedParameterTypes = default)
    {
        if (expressions.IsDefaultOrEmpty)
        {
            return expressions;
        }

        var builder = expressions.ToBuilder();
        for (var index = 0; index < builder.Count; index++)
        {
            var expectedArgType = !expectedParameterTypes.IsDefaultOrEmpty && index < expectedParameterTypes.Length
                ? expectedParameterTypes[index]
                : null;
            builder[index] = Rewrite(
                builder[index],
                context,
                definitions,
                memoryStableDefinitions,
                lookup,
                staticLookup,
                cursors,
                boxedLocals,
                analysis,
                ref folded,
                usedAs,
                receiverUses,
                unreliableOwners: unreliableOwners,
                expectedScalarType: expectedArgType);
        }

        return builder.ToImmutable();
    }

    private static ImmutableArray<SemanticExpression> RewriteLoadArguments(
        SemanticExpression.RuntimeIntrinsic intrinsic,
        TypeKey context,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, SemanticExpression>? memoryStableDefinitions,
        IInstanceFieldLookup lookup,
        IStaticFieldLookup? staticLookup,
        IReadOnlyDictionary<int, ArrayByteCursor>? cursors,
        HashSet<int> boxedLocals,
        LoadMethodAnalysis analysis,
        ref int folded,
        IReadOnlyDictionary<int, TypeKey>? receiverUses,
        IReadOnlySet<int>? unreliableOwners)
    {
        if (intrinsic.Arguments.IsDefaultOrEmpty)
        {
            return intrinsic.Arguments;
        }

        var asData = RuntimeStructureQueries.IsLoad(intrinsic.Name);
        var builder = intrinsic.Arguments.ToBuilder();
        for (var index = 0; index < builder.Count; index++)
        {
            builder[index] = Rewrite(
                builder[index],
                context,
                definitions,
                memoryStableDefinitions,
                lookup,
                staticLookup,
                cursors,
                boxedLocals,
                analysis,
                ref folded,
                receiverUses: receiverUses,
                usedAsDataPointer: asData && index == 0,
                unreliableOwners: unreliableOwners);
        }

        return builder.ToImmutable();
    }

    private static SemanticExpression Rewrite(
        SemanticExpression expression,
        TypeKey context,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, SemanticExpression>? memoryStableDefinitions,
        IInstanceFieldLookup lookup,
        IStaticFieldLookup? staticLookup,
        IReadOnlyDictionary<int, ArrayByteCursor>? cursors,
        HashSet<int> boxedLocals,
        LoadMethodAnalysis analysis,
        ref int folded,
        TypeKey? usedAs = null,
        IReadOnlyDictionary<int, TypeKey>? receiverUses = null,
        bool usedAsDataPointer = false,
        IReadOnlySet<int>? unreliableOwners = null,
        TypeConstraint? expectedScalarType = null)
    {
        // ARM64 dup / lane_splat 代数恒等式：广播向量的任意分量仍是原标量。
        if (TrySplatComponent(expression, definitions) is { } splat)
        {
            folded++;
            return Rewrite(
                splat,
                context,
                definitions,
                memoryStableDefinitions,
                lookup,
                staticLookup,
                cursors,
                boxedLocals,
                analysis,
                ref folded,
                usedAs,
                receiverUses,
                usedAsDataPointer,
                unreliableOwners,
                expectedScalarType);
        }

        if (RuntimeStructureQueries.TrySealedKlassTest(expression, definitions, staticLookup, lookup) is { } typeTest)
        {
            folded++;
            return typeTest;
        }

        if (RuntimeStructureQueries.TryDefaultsClassToken(expression, definitions, staticLookup) is { } defaultsType)
        {
            folded++;
            return defaultsType;
        }

        if (LoadOwnerAnalysis.TryPeelCountHost(expression, definitions, unreliableOwners, lookup) is { } peeled)
        {
            folded++;
            return peeled;
        }

        if (RuntimeStructureQueries.TryUsageSlot(expression, definitions, lookup, usedAsDataPointer) is { } usage)
        {
            folded++;
            return usage;
        }

        if (TryField(
                expression,
                context,
                definitions,
                memoryStableDefinitions,
                lookup,
                staticLookup,
                analysis,
                usedAs,
                cursors,
                boxedLocals,
                receiverUses,
                unreliableOwners,
                usedAsDataPointer: usedAsDataPointer,
                expectedScalarType: expectedScalarType) is { } field)
        {
            folded++;
            return TagWideRead(expression, field, lookup, context);
        }

        var rewritten = expression switch
        {
            SemanticExpression.Call call => call with
            {
                Receiver = call.Receiver is { } nested
                    ? Rewrite(
                        nested,
                        context,
                        definitions,
                        memoryStableDefinitions,
                        lookup,
                        staticLookup,
                        cursors,
                        boxedLocals,
                        analysis,
                        ref folded,
                        call.Method?.DeclaringType,
                        receiverUses,
                        unreliableOwners: unreliableOwners)
                    : null,
                Arguments = Rewrite(
                    call.Arguments,
                    context,
                    definitions,
                    memoryStableDefinitions,
                    lookup,
                    staticLookup,
                    cursors,
                    boxedLocals,
                    analysis,
                    ref folded,
                    LoadOwnerAnalysis.OperatorUseType(call),
                    receiverUses,
                    unreliableOwners,
                    call.ParameterTypes)
            },
            SemanticExpression.Field nested => nested with
            {
                Receiver = nested.Receiver is { } receiver
                    ? Rewrite(
                        receiver,
                        context,
                        definitions,
                        memoryStableDefinitions,
                        lookup,
                        staticLookup,
                        cursors,
                        boxedLocals,
                        analysis,
                        ref folded,
                        receiverUses: receiverUses,
                        unreliableOwners: unreliableOwners)
                    : null
            },
            SemanticExpression.Binary binary => LoadOwnerAnalysis.PeelIntegerCompare(
                binary with
                {
                    Left = Rewrite(
                        binary.Left,
                        context,
                        definitions,
                        memoryStableDefinitions,
                        lookup,
                        staticLookup,
                        cursors,
                        boxedLocals,
                        analysis,
                        ref folded,
                        receiverUses: receiverUses,
                        unreliableOwners: unreliableOwners),
                    Right = Rewrite(
                        binary.Right,
                        context,
                        definitions,
                        memoryStableDefinitions,
                        lookup,
                        staticLookup,
                        cursors,
                        boxedLocals,
                        analysis,
                        ref folded,
                        receiverUses: receiverUses,
                        unreliableOwners: unreliableOwners)
                },
                definitions,
                ref folded),
            SemanticExpression.Unary unary => unary with
            {
                Operand = Rewrite(
                    unary.Operand,
                    context,
                    definitions,
                    memoryStableDefinitions,
                    lookup,
                    staticLookup,
                    cursors,
                    boxedLocals,
                    analysis,
                    ref folded,
                    receiverUses: receiverUses,
                    unreliableOwners: unreliableOwners)
            },
            SemanticExpression.NewObject created => created with
            {
                Arguments = Rewrite(
                    created.Arguments,
                    context,
                    definitions,
                    memoryStableDefinitions,
                    lookup,
                    staticLookup,
                    cursors,
                    boxedLocals,
                    analysis,
                    ref folded,
                    receiverUses: receiverUses,
                    unreliableOwners: unreliableOwners,
                    expectedParameterTypes: ExpectedNewObjectParameterTypes(created, lookup, context))
            },
            SemanticExpression.RuntimeIntrinsic intrinsic => intrinsic with
            {
                Arguments = RewriteLoadArguments(
                    intrinsic,
                    context,
                    definitions,
                    memoryStableDefinitions,
                    lookup,
                    staticLookup,
                    cursors,
                    boxedLocals,
                    analysis,
                    ref folded,
                    receiverUses,
                    unreliableOwners)
            },
            SemanticExpression.ArrayElement element => element with
            {
                Array = Rewrite(
                    element.Array,
                    context,
                    definitions,
                    memoryStableDefinitions,
                    lookup,
                    staticLookup,
                    cursors,
                    boxedLocals,
                    analysis,
                    ref folded,
                    receiverUses: receiverUses,
                    unreliableOwners: unreliableOwners),
                Index = Rewrite(
                    element.Index,
                    context,
                    definitions,
                    memoryStableDefinitions,
                    lookup,
                    staticLookup,
                    cursors,
                    boxedLocals,
                    analysis,
                    ref folded,
                    receiverUses: receiverUses,
                    unreliableOwners: unreliableOwners),
                Second = element.Second is { } trailing
                    ? Rewrite(
                        trailing,
                        context,
                        definitions,
                        memoryStableDefinitions,
                        lookup,
                        staticLookup,
                        cursors,
                        boxedLocals,
                        analysis,
                        ref folded,
                        receiverUses: receiverUses,
                        unreliableOwners: unreliableOwners)
                    : null
            },
            SemanticExpression.Lambda lambda => lambda with
            {
                Body = RewriteLambda(
                    lambda.Body,
                    context,
                    analysis.MethodDefinitions,
                    lookup,
                    staticLookup,
                    cursors,
                    boxedLocals,
                    analysis,
                    ref folded)
            },
            _ => expression
        };

        if (!ReferenceEquals(rewritten, expression)
            && TryField(
                rewritten,
                context,
                definitions,
                memoryStableDefinitions,
                lookup,
                staticLookup,
                analysis,
                usedAs,
                cursors,
                boxedLocals,
                receiverUses,
                unreliableOwners,
                usedAsDataPointer: usedAsDataPointer,
                expectedScalarType: expectedScalarType) is { } after)
        {
            folded++;
            return TagWideRead(rewritten, after, lookup, context);
        }

        if (LoadOwnerAnalysis.TryPeelCountHost(rewritten, definitions, unreliableOwners, lookup) is { } peeledAfter
            && !ReferenceEquals(peeledAfter, rewritten))
        {
            folded++;
            return peeledAfter;
        }

        return rewritten;
    }

    private static ImmutableArray<SemanticStatement> RewriteLambda(
        ImmutableArray<SemanticStatement> body,
        TypeKey context,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup lookup,
        IStaticFieldLookup? staticLookup,
        IReadOnlyDictionary<int, ArrayByteCursor>? cursors,
        HashSet<int> boxedLocals,
        LoadMethodAnalysis analysis,
        ref int folded)
    {
        if (body.IsDefaultOrEmpty)
        {
            return body;
        }

        var builder = body.ToBuilder();
        var dataLoadBases = LoadOwnerAnalysis.CollectDataLoadBases(body);
        for (var index = 0; index < builder.Count; index++)
        {
            builder[index] = Rewrite(
                builder[index],
                context,
                definitions,
                memoryStableDefinitions: null,
                lookup,
                staticLookup,
                EmptyUseTypes,
                cursors,
                boxedLocals,
                dataLoadBases,
                EmptyUnreliableOwners,
                analysis,
                ref folded);
        }

        return builder.ToImmutable();
    }

    private static SemanticExpression? TryField(
        SemanticExpression expression,
        TypeKey context,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, SemanticExpression>? memoryStableDefinitions,
        IInstanceFieldLookup lookup,
        IStaticFieldLookup? staticLookup,
        LoadMethodAnalysis analysis,
        TypeKey? usedAs = null,
        IReadOnlyDictionary<int, ArrayByteCursor>? cursors = null,
        HashSet<int>? boxedLocals = null,
        IReadOnlyDictionary<int, TypeKey>? receiverUses = null,
        IReadOnlySet<int>? unreliableOwners = null,
        int foldDepth = 0,
        bool usedAsDataPointer = false,
        TypeConstraint? expectedScalarType = null)
    {
        if (foldDepth >= MaxFieldFoldDepth)
        {
            return null;
        }

        if (TryAddressField(expression, context, definitions, lookup, analysis.EquivalentLoadOwners) is { } addressed)
        {
            return addressed;
        }

        // ARM64 ldp / 向量内存负载的纯 lane 分发：在内存未被改写的前提下，
        // load.compound_part(load.compound(base, off), k) 等价于 load.unknown(base, off + k * laneWidth)。
        if (expression is SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.compound_part",
                Arguments: [var compoundSource, var laneArg]
            } partIntrinsic
            && RuntimeStructureQueries.TryConstant(laneArg, out var laneIndex)
            && laneIndex >= 0
            && (partIntrinsic.AccessWidth > 0
                ? partIntrinsic.AccessWidth
                : RuntimeStructureQueries.TypeByteWidth(partIntrinsic.Type)) is > 0 and var laneWidth
            && (compoundSource is SemanticExpression.Local
                ? (memoryStableDefinitions is not null ? SemanticDefinitions.Deref(compoundSource, memoryStableDefinitions) : null)
                : compoundSource) is SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.compound" or "load.unknown",
                Arguments: [var compoundBase, ..] compoundArgs
            } compoundLoad
            && compoundArgs.Length <= 2
            && (compoundLoad.AccessWidth <= 0 || (laneIndex + 1) * laneWidth <= compoundLoad.AccessWidth))
        {
            var compoundOffset = 0L;
            if (compoundArgs.Length == 1 || RuntimeStructureQueries.TryConstant(compoundArgs[1], out compoundOffset))
            {
                var laneLoad = new SemanticExpression.RuntimeIntrinsic(
                    "load.unknown",
                    [
                        compoundBase,
                        new SemanticExpression.Constant(
                            compoundOffset + laneIndex * laneWidth,
                            new TypeConstraint.Integer(64, Signedness.Signed, partIntrinsic.Evidence),
                            partIntrinsic.Evidence)
                    ],
                    partIntrinsic.Type,
                    partIntrinsic.Evidence)
                {
                    AccessWidth = laneWidth
                };
                return TryField(
                    laneLoad,
                    context,
                    definitions,
                    memoryStableDefinitions,
                    lookup,
                    staticLookup,
                    analysis,
                    usedAs,
                    cursors,
                    boxedLocals,
                    receiverUses,
                    unreliableOwners,
                    foldDepth + 1,
                    usedAsDataPointer,
                    expectedScalarType);
            }
        }

        if (expression is not SemanticExpression.RuntimeIntrinsic intrinsic
            || !RuntimeStructureQueries.IsLoad(intrinsic.Name)
            || intrinsic.Arguments.Length < 1
            || RuntimeStructureQueries.IsMethodUsageValue(intrinsic.Arguments[0], definitions))
        {
            return null;
        }

        if (intrinsic.Arguments is [var hoistedAddress, SemanticExpression.Constant hoistedOffset]
            && SemanticDefinitions.Deref(hoistedAddress, definitions) is SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" }
            && ArrayAddressing.LastDimensionElement(hoistedAddress, hoistedOffset, definitions, lookup, context, intrinsic.Evidence) is { } hoistedElement)
        {
            return hoistedElement;
        }

        var offset = 0L;
        var loadReceiver = intrinsic.Arguments[0];
        if (intrinsic.Arguments.Length >= 2
            && !RuntimeStructureQueries.TryConstant(intrinsic.Arguments[1], out offset))
        {
            if (TryAddress(
                    SemanticDefinitions.Deref(loadReceiver, definitions),
                    out var indexedBase,
                    out var indexedBaked,
                    out _))
            {
                loadReceiver = new SemanticExpression.Binary(
                    "+",
                    indexedBase,
                    new SemanticExpression.Constant(
                        indexedBaked,
                        new TypeConstraint.Integer(32, Signedness.Signed, intrinsic.Evidence),
                        intrinsic.Evidence),
                    loadReceiver.Type,
                    intrinsic.Evidence);
            }

            if (ArrayAddressing.TryIndexedVector(
                    loadReceiver,
                    intrinsic.Arguments[1],
                    definitions,
                    lookup,
                    context,
                    out var indexedArray,
                    out var indexedIndex,
                    out var indexedElement,
                    cursors)
                && ScalarElementWidthAgrees(indexedElement, intrinsic.AccessWidth)
                && (indexedArray.Type is not TypeConstraint.NativePointer
                    || PointerScalarCategoryAgrees(indexedElement, EffectiveLoadType(intrinsic.Type, expectedScalarType))))
            {
                var elementExpr = new SemanticExpression.ArrayElement(
                    indexedArray,
                    indexedIndex,
                    indexedElement,
                    intrinsic.Evidence);
                return NarrowScalarElementIfTruncated(elementExpr, indexedElement, intrinsic);
            }

            if (ArrayAddressing.LastDimensionElement(loadReceiver, intrinsic.Arguments[1], definitions, lookup, context, intrinsic.Evidence) is { } lastDimension)
            {
                return lastDimension;
            }

            if (ArrayAddressing.IsCollectedCursor(intrinsic.Arguments[1], cursors)
                && TryArrayElementAccess(
                    ArrayAddressing.AddOffset(loadReceiver, intrinsic.Arguments[1]),
                    0,
                    intrinsic.Evidence,
                    context,
                    definitions,
                    lookup,
                    cursors,
                    intrinsic.AccessWidth,
                    EffectiveLoadType(intrinsic.Type, expectedScalarType)) is { } cursorElement)
            {
                return cursorElement;
            }

            return null;
        }

        if (intrinsic.Arguments.Length >= 2
            && RuntimeStructureQueries.TryScalarCursorElement(loadReceiver, intrinsic.Evidence, cursors, offset) is { } offsetElement)
        {
            return offsetElement;
        }

        var boundHost = SemanticDefinitions.Deref(loadReceiver, definitions);
        if (LoadOwnerAnalysis.IsLoadFromCount(loadReceiver, boundHost, definitions))
        {
            return boundHost;
        }

        // AAPCS64 不超过 16 字节的寄存器返回结构体当基址：经首引用字段读其成员。
        if (intrinsic.Arguments.Length >= 2
            && boundHost is SemanticExpression.Call { Type: TypeConstraint.ManagedValue { Type: var returnedValue } }
            && lookup.UnboxedInstanceSize(returnedValue) is { } returnedSize and <= 16
            && offset >= returnedSize
            && RuntimeStructureQueries.StructHeadBinding(loadReceiver, lookup, context) is { Type: TypeConstraint.ManagedReference { Type: { } headType } } registerHead
            && lookup.FindInstanceField(headType, offset, context) is { } inHead)
        {
            return new SemanticExpression.Field(
                inHead.Key,
                new SemanticExpression.Field(registerHead.Key, loadReceiver, false, registerHead.Type, intrinsic.Evidence),
                false,
                inHead.Type,
                intrinsic.Evidence);
        }

        // 静态存储基址上的 1 参读 = 0 号静态字段。
        if (intrinsic.Arguments.Length == 1
            && staticLookup is not null
            && RuntimeStructureQueries.TryStaticStorageOwner(loadReceiver, definitions, staticLookup, context) is { } zeroOwner
            && InstanceOffsetFields.ResolveStatic(staticLookup, lookup, zeroOwner, 0, context, intrinsic.Evidence, usedAs) is { } zeroField)
        {
            return TagWideStaticField(zeroField, intrinsic.AccessWidth, 0, lookup, context);
        }

        if (intrinsic.Arguments.Length == 1)
        {
            if (loadReceiver is SemanticExpression.Local scalar
                && scalar.Type is TypeConstraint.Float
                && !definitions.ContainsKey(scalar.Id))
            {
                return scalar;
            }

            if (RuntimeStructureQueries.TryScalarCursorElement(loadReceiver, intrinsic.Evidence, cursors) is { } scalarElement)
            {
                return scalarElement;
            }

            if (!Analysis.Origins.OriginScope.IsRegisterHeldValue(loadReceiver)
                && IsWholeValueRead(intrinsic, loadReceiver, lookup, context))
            {
                return loadReceiver;
            }

            var bound = SemanticDefinitions.Deref(loadReceiver, definitions);
            if (RuntimeStructureQueries.IsScalarByRefSlot(bound) && !LoadOwnerAnalysis.HoldsReferencedObject(loadReceiver))
            {
                return bound;
            }

            if (RuntimeStructureQueries.TryStructHeadReference(bound is SemanticExpression.Call ? loadReceiver : bound, lookup, context, intrinsic.Evidence) is { } head)
            {
                return head;
            }

            // 非托管指针字段（T*）的 load.unknown(this.Ptr) 是指针解引用 *this.Ptr，绝不能把解引用擦成指针值本身！
            if (bound is SemanticExpression.Field { Type: not TypeConstraint.ManagedReference and not TypeConstraint.NativePointer } boundField)
            {
                return (intrinsic.AccessWidth > 0 ? TryNarrowFieldLoad(intrinsic, boundField, lookup, context) : null) ?? bound;
            }

            if (RuntimeStructureQueries.IsTypeInfoOperand(bound, definitions))
            {
                return RuntimeStructureQueries.PeelTypeInfoSlot(bound, definitions);
            }

            if (LoadOwnerAnalysis.IsResolvedObjectCopy(bound, definitions))
            {
                return bound;
            }
        }

        var addressBase = SemanticDefinitions.Deref(loadReceiver, definitions);
        if (TryAddress(addressBase, out var peeled, out var baked, out _))
        {
            loadReceiver = peeled;
            offset += baked;
            if (WritebackFolding.IsWriteback(addressBase)
                && peeled is SemanticExpression.Field { Receiver: { } writebackOwner, IsStatic: false } writebackField
                && WritebackFolding.TryKnownInstanceOffset(writebackField.Key, out var fieldOffset))
            {
                loadReceiver = writebackOwner;
                offset += fieldOffset;
            }
        }

        if (offset == 0
            && !Analysis.Origins.OriginScope.IsRegisterHeldValue(loadReceiver)
            && IsWholeValueRead(intrinsic, loadReceiver, lookup, context))
        {
            return loadReceiver;
        }

        if (offset == 0
            && RuntimeStructureQueries.IsScalarByRefSlot(SemanticDefinitions.Deref(loadReceiver, definitions))
            && !LoadOwnerAnalysis.HoldsReferencedObject(loadReceiver))
        {
            return SemanticDefinitions.Deref(loadReceiver, definitions);
        }

        if (TryArrayElementAccess(
                loadReceiver,
                offset,
                intrinsic.Evidence,
                context,
                definitions,
                lookup,
                cursors,
                intrinsic.AccessWidth,
                EffectiveLoadType(intrinsic.Type, expectedScalarType)) is { } element)
        {
            return ProjectLeadingFloatComponent(intrinsic, element, lookup, context)
                ?? NarrowScalarElementIfTruncated(element, element.Type, intrinsic);
        }

        offset = InstanceOffsetFields.UnboxStackOffset(
            loadReceiver,
            offset,
            boxedLocals ?? []);

        if (RuntimeStructureQueries.IsKlassPointerDisplacement(lookup, offset)
            && !analysis.InstanceLoadsAtKlassOffsets.Contains((LoadOwnerAnalysis.ReceiverKey(loadReceiver), offset))
            && RuntimeStructureQueries.IsKlassPointer(loadReceiver, definitions))
        {
            return null;
        }

        if (!RuntimeStructureQueries.IsKlassPointer(loadReceiver, definitions)
            && !LoadOwnerAnalysis.IsCountLike(SemanticDefinitions.Deref(loadReceiver, definitions), definitions)
            && LoadOwnerAnalysis.ClosedOwnerType(
                loadReceiver,
                definitions,
                context,
                lookup,
                receiverUses,
                unreliableOwners,
                analysis.EquivalentLoadOwners) is { } owner
            && InstanceOffsetFields.Resolve(
                owner,
                offset,
                loadReceiver,
                lookup,
                context,
                intrinsic.Evidence,
                usedAs) is { } instance
            && (loadReceiver.Type is not TypeConstraint.NativePointer
                || PointerScalarCategoryAgrees(instance.Type, EffectiveLoadType(intrinsic.Type, expectedScalarType))))
        {
            instance = instance with
            {
                Evidence = UnknownMemoryProof.ForField(
                    instance.Evidence,
                    loadReceiver,
                    instance.Key.DeclaringType,
                    offset,
                    instance.Type,
                    lookup,
                    context,
                    intrinsic.AccessWidth,
                    instance.Key.Name)
            };
            if (TryNarrowFieldLoad(intrinsic, instance, lookup, context) is { } component)
            {
                return component;
            }

            if (IsPartialAggregateLoad(intrinsic, instance, lookup)
                || SpillsSubWordScalarLoad(intrinsic, instance, owner, offset, lookup, context))
            {
                return null;
            }

            return instance;
        }

        if (staticLookup is not null
            && RuntimeStructureQueries.TryStaticStorageOwner(loadReceiver, definitions, staticLookup, context) is { } staticOwner
            && InstanceOffsetFields.ResolveStatic(
                staticLookup,
                lookup,
                staticOwner,
                offset,
                context,
                intrinsic.Evidence,
                usedAs) is { } staticField)
        {
            return TagWideStaticField(staticField, intrinsic.AccessWidth, offset, lookup, context);
        }

        return null;
    }

    private static bool ScalarElementWidthAgrees(TypeConstraint elementType, int accessWidth) =>
        accessWidth <= 0
        || elementType switch
        {
            // 小端 ARM64 上对更宽整型/枚举元素的偏移 0 窄读（如 `ldr w` 读 ulong[] 的低 32 位）就是截断强转 `(int)arr[i]`；
            // 宽读（accessWidth > size，如 `ldr w` 读 char[] 两个字符）仍必须拒绝。浮点元素不允许按窄整数/浮点截断。
            TypeConstraint.Enum { Underlying.Width: var bits } => accessWidth <= bits / 8,
            TypeConstraint.Integer { Width: > 1 and var bits } => accessWidth <= bits / 8,
            TypeConstraint.Float { Width: var bits } => accessWidth == bits / 8,
            _ => true
        };

    private static SemanticExpression NarrowScalarElementIfTruncated(
        SemanticExpression element,
        TypeConstraint elementType,
        SemanticExpression.RuntimeIntrinsic intrinsic)
    {
        if (intrinsic.AccessWidth is <= 0 or >= 8
            || element is not SemanticExpression.ArrayElement)
        {
            return element;
        }

        var elemBytes = elementType switch
        {
            TypeConstraint.Enum { Underlying.Width: var bits } => bits / 8,
            TypeConstraint.Integer { Width: > 1 and var bits } => bits / 8,
            _ => 0
        };
        if (elemBytes <= intrinsic.AccessWidth)
        {
            return element;
        }

        var targetType = intrinsic.Type is TypeConstraint.Integer { Width: var targetBits } && targetBits == intrinsic.AccessWidth * 8
            ? intrinsic.Type
            : new TypeConstraint.Integer(intrinsic.AccessWidth * 8, Signedness.Signed, intrinsic.Evidence);
        return new SemanticExpression.Unary("truncate", element, targetType, intrinsic.Evidence);
    }

    private static SemanticExpression TagWideRead(
        SemanticExpression original,
        SemanticExpression folded,
        IInstanceFieldLookup lookup,
        TypeKey context) =>
        original is SemanticExpression.RuntimeIntrinsic { Name: "load.compound" or "load.unknown", AccessWidth: >= 8 } wide
        && folded is SemanticExpression.Field { IsStatic: false } read
        && WideAccessEvidence.Read(read.Evidence) is null
        && FieldOffsetInDeclaringType(read, lookup, context) is { } start
        && RuntimeStructureQueries.ValueByteSize(read.Type, lookup, context) is { } bytes
        && bytes < wide.AccessWidth
            ? read with { Evidence = WideAccessEvidence.Tag(read.Evidence, wide.AccessWidth, start) }
            : folded;

    private static SemanticExpression.Field TagWideStaticField(
        SemanticExpression.Field field,
        int accessWidth,
        long offset,
        IInstanceFieldLookup lookup,
        TypeKey context) =>
        accessWidth >= 8
        && field.IsStatic
        && WideAccessEvidence.Read(field.Evidence) is null
        && RuntimeStructureQueries.ValueByteSize(field.Type, lookup, context) is { } fieldBytes
        && fieldBytes < accessWidth
            ? field with { Evidence = WideAccessEvidence.Tag(field.Evidence, accessWidth, offset) }
            : field;

    private static SemanticExpression? TryNarrowFieldLoad(
        SemanticExpression.RuntimeIntrinsic intrinsic,
        SemanticExpression.Field field,
        IInstanceFieldLookup lookup,
        TypeKey context,
        int depth = 0)
    {
        if (depth > 6
            || field.Type is not TypeConstraint.ManagedValue { Type: { } valueType }
            || lookup is not IValueTypePartLookup parts
            || parts.FindInstanceFieldByLayoutIndex(valueType, 0, context) is not { } first)
        {
            return null;
        }

        if (first.Key.Name == "value__")
        {
            return depth > 0 ? field : null;
        }

        var loadWidth = RuntimeStructureQueries.TypeByteWidth(intrinsic.Type);
        var narrowed = new SemanticExpression.Field(
            first.Key,
            field,
            false,
            first.Type,
            intrinsic.Evidence);
        var outerSize = lookup.UnboxedInstanceSize(valueType, context)
            ?? (lookup is IAbiLayoutClassifier abi ? abi.Classify(field.Type).Size : 0);

        var readWidth = intrinsic.AccessWidth > 0 ? intrinsic.AccessWidth : loadWidth;
        if (readWidth > 0 && outerSize > 0 && readWidth >= outerSize)
        {
            return depth > 0 && !SpillsIntoNextMember(field, outerSize, readWidth, lookup, context) ? field : null;
        }

        if (intrinsic.AccessWidth > 0
            && outerSize > intrinsic.AccessWidth
            && RuntimeStructureQueries.ValueByteSize(first.Type, lookup, context) == intrinsic.AccessWidth)
        {
            return narrowed;
        }

        if (first.Type is TypeConstraint.Float)
        {
            if (loadWidth == InstanceOffsetFields.Float32Stride)
            {
                return outerSize > 0 && outerSize <= InstanceOffsetFields.Float32Stride ? null : narrowed;
            }

            if (intrinsic.Name == "load.unknown"
                && loadWidth == 0
                && intrinsic.Type is TypeConstraint.Unknown
                && outerSize > InstanceOffsetFields.Float32Stride)
            {
                return lookup is IAbiLayoutClassifier layout
                    && layout.Classify(field.Type).IsHomogeneousFloatingAggregate
                    ? null
                    : narrowed;
            }

            return null;
        }

        if (intrinsic.Name == "load.unknown"
            && (loadWidth is 0 or 8
                || intrinsic.Type is TypeConstraint.ManagedReference
                    or TypeConstraint.NativePointer
                    or TypeConstraint.Unknown)
            && first.Type is TypeConstraint.ManagedReference or TypeConstraint.NativePointer
            && outerSize > 8)
        {
            return narrowed;
        }

        if (first.Type is TypeConstraint.ManagedValue)
        {
            return TryNarrowFieldLoad(intrinsic, narrowed, lookup, context, depth + 1);
        }

        return null;
    }

    private static bool SpillsIntoNextMember(
        SemanticExpression.Field member,
        long size,
        long readWidth,
        IInstanceFieldLookup lookup,
        TypeKey context) =>
        readWidth > size
        && member.Receiver is { Type: TypeConstraint.ManagedValue { Type: { } enclosing } }
        && lookup.ValueTypeInstanceFields(enclosing, context) is { IsDefaultOrEmpty: false } siblings
        && siblings.Any(sibling => sibling.Offset >= size && sibling.Offset < readWidth);

    /// <summary>
    /// 2 / 4 字节指令读（<c>ldrh</c> / <c>ldr w</c>）落在一个更窄的标量字段（如 1 字节 bool / byte 或 2 字节 short）上，
    /// 且读取范围覆盖了同一值类型 / 宿主里紧邻的下一个字段（或越过值类型边界）时，不得坍缩成首个单字段——
    /// 否则后续字段被静默丢弃，下游按块搬运（<see cref="AccessPathFolding"/>）也再也见不到这批字节。
    /// </summary>
    private static bool SpillsSubWordScalarLoad(
        SemanticExpression.RuntimeIntrinsic intrinsic,
        SemanticExpression.Field instance,
        TypeKey outerOwner,
        long outerOffset,
        IInstanceFieldLookup lookup,
        TypeKey context)
    {
        if (intrinsic.Name != "load.unknown"
            || intrinsic.AccessWidth is <= 1 or > 8)
        {
            return false;
        }

        int? leafBytes;
        if (instance.Type is TypeConstraint.ManagedValue { Type: var valueKey })
        {
            leafBytes = lookup.UnboxedInstanceSize(valueKey, context);
        }
        else if (intrinsic.AccessWidth >= 8)
        {
            return false;
        }
        else
        {
            leafBytes = ScalarByteWidth(instance.Type);
        }

        if (leafBytes is not (> 0 and var bytes) || bytes >= intrinsic.AccessWidth)
        {
            return false;
        }

        if (instance.Receiver is { Type: TypeConstraint.ManagedValue { Type: var innerOwner } }
            && FieldOffsetInDeclaringType(instance, lookup, context) is { } innerOffset)
        {
            if (lookup.UnboxedInstanceSize(innerOwner, context) is { } innerSize
                && innerOffset + intrinsic.AccessWidth > innerSize)
            {
                return true;
            }

            if (lookup.ValueTypeInstanceFields(innerOwner, context) is { IsDefaultOrEmpty: false } siblings
                && siblings.Any(sibling => sibling.Offset >= innerOffset + bytes && sibling.Offset < innerOffset + intrinsic.AccessWidth))
            {
                return true;
            }
        }

        for (var probe = outerOffset + bytes; probe < outerOffset + intrinsic.AccessWidth; probe++)
        {
            if (lookup.FindInstanceField(outerOwner, probe, context) is not null)
            {
                return true;
            }
        }

        return false;
    }

    private static bool IsWholeValueRead(
        SemanticExpression.RuntimeIntrinsic intrinsic,
        SemanticExpression receiver,
        IInstanceFieldLookup? lookup,
        TypeKey context) =>
        intrinsic.Type is TypeConstraint.ManagedValue { Type: { } read }
        && receiver.Type is TypeConstraint.ManagedValue { Type: { } held }
        && TypeKey.SameDefinition(read, held)
        && (intrinsic.AccessWidth == 0
            || lookup?.UnboxedInstanceSize(held, context) is { } size && size == intrinsic.AccessWidth);

    private static bool IsPartialAggregateLoad(
        SemanticExpression.RuntimeIntrinsic intrinsic,
        SemanticExpression.Field field,
        IInstanceFieldLookup lookup)
    {
        if (field.Type is not TypeConstraint.ManagedValue
            || lookup is not IAbiLayoutClassifier abi)
        {
            return false;
        }

        var loadSize = intrinsic is { Name: "load.unknown", AccessWidth: > 0 }
            ? intrinsic.AccessWidth
            : RuntimeStructureQueries.TypeByteWidth(intrinsic.Type);
        var fieldSize = abi.Classify(field.Type).Size;
        if (intrinsic.Name == "load.unknown" && fieldSize > 8)
        {
            return loadSize != fieldSize;
        }

        return loadSize > InstanceOffsetFields.Float32Stride
            && fieldSize > loadSize;
    }

    private static SemanticExpression? ProjectLeadingFloatComponent(
        SemanticExpression.RuntimeIntrinsic load,
        SemanticExpression folded,
        IInstanceFieldLookup lookup,
        TypeKey context)
    {
        if (RuntimeStructureQueries.TypeByteWidth(load.Type) != InstanceOffsetFields.Float32Stride
            || folded is not (SemanticExpression.Field or SemanticExpression.ArrayElement)
            || folded.Type is not TypeConstraint.ManagedValue { Type: { } valueType }
            || lookup is not IValueTypePartLookup parts)
        {
            return null;
        }

        var receiver = folded;
        var owner = valueType;
        for (var depth = 0;
            depth < 4 && parts.FindInstanceFieldByLayoutIndex(owner, 0, context) is { Type: TypeConstraint.ManagedValue { Type: { } nested } } inner;
            depth++)
        {
            receiver = new SemanticExpression.Field(inner.Key, receiver, false, inner.Type, load.Evidence);
            owner = nested;
        }

        if (parts.FindInstanceFieldByLayoutIndex(owner, 0, context) is not { } first
            || first.Type is not TypeConstraint.Float
                && !(load.AccessWidth == InstanceOffsetFields.Float32Stride
                    && RuntimeStructureQueries.ValueByteSize(first.Type, lookup, context) == InstanceOffsetFields.Float32Stride))
        {
            return null;
        }

        var size = lookup.UnboxedInstanceSize(valueType, context)
            ?? (lookup is IAbiLayoutClassifier abi ? abi.Classify(folded.Type).Size : 0);
        if (size == 0)
        {
            if (parts.FindInstanceFieldByLayoutIndex(valueType, 1, context) is not { Type: TypeConstraint.Float })
            {
                return null;
            }
        }
        else if (size <= InstanceOffsetFields.Float32Stride)
        {
            return null;
        }

        if (first.Key.Name == "value__" && !ReferenceEquals(receiver, folded))
        {
            return receiver;
        }

        return new SemanticExpression.Field(
            first.Key,
            receiver,
            false,
            first.Type,
            load.Evidence);
    }

    private static TypeConstraint? EffectiveLoadType(TypeConstraint loadType, TypeConstraint? expectedScalarType) =>
        loadType is not TypeConstraint.Unknown ? loadType : expectedScalarType;

    private static ImmutableArray<TypeConstraint> ExpectedNewObjectParameterTypes(
        SemanticExpression.NewObject created,
        IInstanceFieldLookup lookup,
        TypeKey context)
    {
        if (!created.ParameterTypes.IsDefaultOrEmpty)
        {
            return created.ParameterTypes;
        }

        if (created.Arguments.IsDefaultOrEmpty)
        {
            return default;
        }

        if (!created.Members.IsDefaultOrEmpty)
        {
            var members = ImmutableArray.CreateBuilder<TypeConstraint>(created.Arguments.Length);
            for (var i = 0; i < created.Arguments.Length; i++)
            {
                if (i >= created.Members.Length
                    || lookup.FindInstanceFieldByName(created.ObjectType, created.Members[i].Name, context) is not { } memberField)
                {
                    return default;
                }

                members.Add(memberField.Type);
            }

            return members.MoveToImmutable();
        }

        if ((lookup as IConstructorSignatureLookup)?.ConstructorParameterTypes(created.ObjectType, created.Arguments.Length) is { IsDefaultOrEmpty: false } ctorParams)
        {
            return ctorParams;
        }

        if (lookup is not IValueTypePartLookup parts
            || parts.FindInstanceFieldByLayoutIndex(created.ObjectType, created.Arguments.Length, context) is not null)
        {
            return default;
        }

        var builder = ImmutableArray.CreateBuilder<TypeConstraint>(created.Arguments.Length);
        for (var i = 0; i < created.Arguments.Length; i++)
        {
            if (parts.FindInstanceFieldByLayoutIndex(created.ObjectType, i, context) is not { } field)
            {
                return default;
            }

            builder.Add(field.Type);
        }

        return builder.MoveToImmutable();
    }

    private static bool PointerScalarCategoryAgrees(TypeConstraint elementType, TypeConstraint? loadType) =>
        (elementType, loadType) switch
        {
            (TypeConstraint.Integer or TypeConstraint.Enum, TypeConstraint.Float) => false,
            (TypeConstraint.Float, TypeConstraint.Integer or TypeConstraint.Enum) => false,
            (TypeConstraint.Integer or TypeConstraint.Enum or TypeConstraint.Float, TypeConstraint.ManagedValue) => false,
            _ => true
        };

    private static Dictionary<int, TypeConstraint> CollectScalarUseTypes(SemanticMethod method, IInstanceFieldLookup lookup)
    {
        var context = method.Method.DeclaringType;
        var parts = lookup as IValueTypePartLookup;
        var candidates = new Dictionary<int, TypeConstraint?>();
        void Record(SemanticExpression expr, TypeConstraint expected)
        {
            if (expr is not SemanticExpression.Local { Type: TypeConstraint.Unknown } local
                || expected is not (TypeConstraint.Float or TypeConstraint.Integer or TypeConstraint.Enum))
            {
                return;
            }

            if (!candidates.TryGetValue(local.Id, out var existing))
            {
                candidates[local.Id] = expected;
            }
            else if (existing is not null && !TypeConstraintShape.Same(existing, expected))
            {
                candidates[local.Id] = null;
            }
        }

        foreach (var statement in method.Blocks.SelectMany(b => b.Statements))
        {
            if (statement is SemanticStatement.Return { Value: { } returned } && method.ReturnType is not TypeConstraint.Unknown)
            {
                Record(returned, method.ReturnType);
            }

            if (statement is SemanticStatement.Assign { Target: var target, Value: var value } && target.Type is not TypeConstraint.Unknown)
            {
                Record(value, target.Type);
            }

            foreach (var expr in SemanticExpressionWalk.All(statement))
            {
                switch (expr)
                {
                    case SemanticExpression.Call { Arguments: var args, ParameterTypes: var paramTypes }
                        when !paramTypes.IsDefaultOrEmpty:
                        for (var i = 0; i < args.Length && i < paramTypes.Length; i++)
                        {
                            Record(args[i], paramTypes[i]);
                        }
                        break;
                    case SemanticExpression.NewObject { Arguments.IsDefaultOrEmpty: false } created:
                        var newObjParams = ExpectedNewObjectParameterTypes(created, lookup, context);
                        if (!newObjParams.IsDefaultOrEmpty)
                        {
                            for (var i = 0; i < created.Arguments.Length && i < newObjParams.Length; i++)
                            {
                                Record(created.Arguments[i], newObjParams[i]);
                            }
                        }
                        break;
                }
            }
        }

        var result = new Dictionary<int, TypeConstraint>();
        foreach (var (id, type) in candidates)
        {
            if (type is not null)
            {
                result[id] = type;
            }
        }

        return result;
    }

    private static SemanticExpression? TryArrayElementAccess(
        SemanticExpression address,
        long offset,
        EvidenceSet evidence,
        TypeKey context,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup lookup,
        IReadOnlyDictionary<int, ArrayByteCursor>? cursors = null,
        int accessWidth = 0,
        TypeConstraint? loadType = null)
    {
        SemanticExpression array;
        SemanticExpression index;
        long fieldOffset;
        TypeConstraint elementType;
        SemanticExpression? second = null;
        if (ArrayAddressing.TryRectangularSlot(
                address,
                offset,
                definitions,
                lookup,
                context,
                out array,
                out index,
                out var column,
                out fieldOffset,
                out elementType))
        {
            second = column;
        }
        else if (!ArrayAddressing.TrySlot(
                address,
                offset,
                definitions,
                lookup,
                context,
                out array,
                out index,
                out fieldOffset,
                out elementType,
                cursors))
        {
            return null;
        }

        if (!ScalarElementWidthAgrees(elementType, accessWidth)
            || (array.Type is TypeConstraint.NativePointer && !PointerScalarCategoryAgrees(elementType, loadType)))
        {
            return null;
        }

        var elementKey = ArrayAddressing.ElementKey(elementType);
        var slot = new SemanticExpression.ArrayElement(
            array,
            index,
            elementType,
            evidence,
            second);

        var narrow = accessWidth > 0
            && elementType is TypeConstraint.ManagedValue
            && elementKey is { } narrowKey
            && lookup.UnboxedInstanceSize(narrowKey, context) is { } elementSize
            && accessWidth < elementSize
            && lookup.FindInstanceField(narrowKey, fieldOffset, context) is { Type: not TypeConstraint.Float } scalar
            && RuntimeStructureQueries.ValueByteSize(scalar.Type, lookup, context) == accessWidth;

        if (fieldOffset == 0
            && elementKey is { } wholeKey
            && elementType is TypeConstraint.ManagedValue
            && accessWidth > 0
            && lookup.UnboxedInstanceSize(wholeKey, context) is { } wholeSize
            && accessWidth >= wholeSize)
        {
            return slot;
        }

        if (fieldOffset == 0 && elementType is TypeConstraint.ManagedValue && !narrow)
        {
            return ArrayAddressing.TryLeadingReferenceField(elementKey, slot, lookup, context, evidence)
                is { } leading
                    ? leading
                    : slot;
        }

        if (elementKey is { } typed
            && (elementType is TypeConstraint.ManagedValue || lookup.IsValueType(typed, context) != false)
            && InstanceOffsetFields.Resolve(typed, fieldOffset, slot, lookup, context, evidence) is { } field)
        {
            if (array.Type is TypeConstraint.NativePointer && !PointerScalarCategoryAgrees(field.Type, loadType))
            {
                return null;
            }

            return field;
        }

        return fieldOffset == 0 && !narrow ? slot : null;
    }

    private static SemanticExpression.Field? TryAddressField(
        SemanticExpression expression,
        TypeKey context,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup lookup,
        IReadOnlyDictionary<(string Token, long Offset), TypeKey>? equivalentLoadOwners = null)
    {
        if (!TryAddress(expression, out var ownerExpression, out var offset, out var evidence))
        {
            return null;
        }

        if (RuntimeStructureQueries.IsKlassPointerDisplacement(lookup, offset)
            && AddressFieldOwners(ownerExpression, definitions).Any(candidate =>
                RuntimeStructureQueries.IsKlassPointer(candidate, definitions)
                || RuntimeStructureQueries.IsRuntimeMethodInfo(candidate, definitions)))
        {
            return null;
        }

        foreach (var candidate in AddressFieldOwners(ownerExpression, definitions))
        {
            if (ArrayAddressing.IsArrayTyped(candidate, definitions) && offset >= 32)
            {
                return null;
            }

            if (RuntimeStructureQueries.IsKlassPointer(candidate, definitions)
                || LoadOwnerAnalysis.OwnerType(candidate, definitions, context, equivalentLoadOwners: equivalentLoadOwners) is not { } owner
                || InstanceOffsetFields.Resolve(owner, offset, candidate, lookup, context, evidence) is not { } resolved
                || !IsAddressTakenField(resolved.Type))
            {
                continue;
            }

            return resolved;
        }

        return null;
    }

    private static bool IsAddressTakenField(TypeConstraint type) =>
        type is TypeConstraint.ManagedValue
            or TypeConstraint.Integer
            or TypeConstraint.Float
            or TypeConstraint.Enum;

    private static IEnumerable<SemanticExpression> AddressFieldOwners(
        SemanticExpression owner,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        yield return owner;
        if (owner is SemanticExpression.Field { IsStatic: false, Receiver: { } inner, Type: TypeConstraint.ManagedValue })
        {
            yield return inner;
        }

        var bound = SemanticDefinitions.Deref(owner, definitions);
        if (!ReferenceEquals(bound, owner))
        {
            yield return bound;
            if (bound is SemanticExpression.Field { IsStatic: false, Receiver: { } nested, Type: TypeConstraint.ManagedValue })
            {
                yield return nested;
            }
        }
    }

    private static bool TryAddress(
        SemanticExpression expression,
        out SemanticExpression owner,
        out long offset,
        out EvidenceSet evidence)
    {
        owner = expression;
        offset = 0;
        evidence = expression.Evidence;
        var peeled = false;
        while (true)
        {
            switch (owner)
            {
                case SemanticExpression.Binary { Operator: "+" or "add" } binary
                    when RuntimeStructureQueries.TryConstant(binary.Right, out var positive):
                    offset += positive;
                    owner = binary.Left;
                    evidence = binary.Evidence;
                    peeled = true;
                    continue;
                case SemanticExpression.Binary { Operator: "+" or "add" } binary
                    when RuntimeStructureQueries.TryConstant(binary.Left, out var reversed):
                    offset += reversed;
                    owner = binary.Right;
                    evidence = binary.Evidence;
                    peeled = true;
                    continue;
                case SemanticExpression.Binary { Operator: "-" or "sub" } binary
                    when RuntimeStructureQueries.TryConstant(binary.Right, out var negative):
                    offset -= negative;
                    owner = binary.Left;
                    evidence = binary.Evidence;
                    peeled = true;
                    continue;
                case SemanticExpression.RuntimeIntrinsic
                {
                    Name: "ptr.add"
                        or "arm64.add"
                        or WritebackFolding.StoreWriteback
                        or WritebackFolding.AddressWriteback,
                    Arguments.Length: >= 2
                } add
                    when RuntimeStructureQueries.TryConstant(add.Arguments[1], out var intrinsicOffset):
                    offset += intrinsicOffset;
                    owner = add.Arguments[0];
                    evidence = add.Evidence;
                    peeled = true;
                    continue;
                case SemanticExpression.RuntimeIntrinsic
                {
                    Name: "ptr.add" or "arm64.add",
                    Arguments.Length: >= 2
                } swapped
                    when RuntimeStructureQueries.TryConstant(swapped.Arguments[0], out var swappedOffset):
                    offset += swappedOffset;
                    owner = swapped.Arguments[1];
                    evidence = swapped.Evidence;
                    peeled = true;
                    continue;
                default:
                    return peeled;
            }
        }
    }

    private static bool StoredWholeIntoFrame(
        SemanticMethod method,
        int local,
        int width,
        IReadOnlyDictionary<int, SemanticExpression> definitions) =>
        method.Blocks.SelectMany(block => block.Statements).OfType<SemanticStatement.StoreIntrinsic>().Any(store =>
            store.Name is "store.compound" or "store.unknown"
            && store.AccessWidth >= width
            && store.Arguments.Length is 2 or 3
            && store.Arguments[0] is SemanticExpression.Local { Id: var stored }
            && stored == local
            && FrameAddresses.TryFlatten(store.Arguments[1], definitions, null, false, out var root, out _)
            && root is SemanticExpression.Local { Id: var rootId }
            && definitions.TryGetValue(rootId, out var rootDefinition)
            && FramePointerAddressFolding.IsLostStackAllocation(rootDefinition));

    private static SemanticExpression? TrySplatComponent(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (expression is not SemanticExpression.Field
            {
                IsStatic: false,
                Key.Name: "x" or "y" or "z" or "w" or "r" or "g" or "b" or "a",
                Receiver: { } receiver
            })
        {
            return null;
        }

        if (SemanticDefinitions.Deref(receiver, definitions) is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "arm64.lane_splat" or "arm64.dup",
                Arguments: [var broadcast]
            })
        {
            return null;
        }

        return broadcast.Type is TypeConstraint.Float { Width: <= 32 }
            ? broadcast
            : null;
    }

    private static bool OnlyFieldsWithin(SemanticMethod method, int id, long width, IInstanceFieldLookup lookup)
    {
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            var receivers = 0;
            foreach (var node in SemanticExpressionWalk.All(statement))
            {
                if (node is SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.Local { Id: var receiver } } field && receiver == id)
                {
                    if (FieldOffsetInDeclaringType(field, lookup, method.Method.DeclaringType) is not { } offset
                        || RuntimeStructureQueries.ValueByteSize(field.Type, lookup, method.Method.DeclaringType) is not { } bytes
                        || offset + bytes > width)
                    {
                        return false;
                    }

                    receivers++;
                }

                if (node is SemanticExpression.RuntimeIntrinsic { Name: "load.compound_part", Arguments: [SemanticExpression.Local { Id: var laneOwner }, var laneIndex], AccessWidth: > 0 and var laneWidth }
                    && laneOwner == id)
                {
                    if (!RuntimeStructureQueries.TryConstant(laneIndex, out var lane) || (lane + 1) * laneWidth > width)
                    {
                        return false;
                    }

                    receivers++;
                }
            }

            var mentions = SemanticExpressionWalk.All(statement).Count(node => node is SemanticExpression.Local { Id: var seen } && seen == id);
            var assigned = statement is SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var target } } && target == id ? 1 : 0;
            if (mentions - assigned != receivers)
            {
                return false;
            }
        }

        return true;
    }

    private static long? FieldOffsetInDeclaringType(SemanticExpression.Field field, IInstanceFieldLookup lookup, TypeKey context) =>
        lookup.ValueTypeInstanceFields(field.Key.DeclaringType, context) is { } fields
            ? fields.FirstOrDefault(candidate => candidate.Key.Name == field.Key.Name) is { } found ? found.Offset : null
            : lookup.InstanceFieldOffset(field.Key);

    private static ImmutableArray<InstanceFieldBinding>? CarriedFields(
        TypeKey carried,
        long start,
        ImmutableArray<ValueTypeField> wanted,
        IInstanceFieldLookup lookup,
        TypeKey context)
    {
        var valueFields = lookup.ValueTypeInstanceFields(carried, context);
        if (valueFields is null && lookup.IsValueType(carried, context) != false)
        {
            return null;
        }

        var found = ImmutableArray.CreateBuilder<InstanceFieldBinding>(wanted.Length);
        foreach (var field in wanted.OrderBy(candidate => candidate.Offset))
        {
            var offset = start + field.Offset;
            InstanceFieldBinding? match = valueFields is { } fields
                ? fields.FirstOrDefault(candidate => candidate.Offset == offset && TypeConstraintShape.Same(candidate.Type, field.Type)) is { } valueField
                    ? new InstanceFieldBinding(valueField.Key, valueField.Type)
                    : null
                : lookup.FindInstanceField(carried, offset, context) is { } instanceField && TypeConstraintShape.Same(instanceField.Type, field.Type)
                    ? instanceField
                    : null;
            if (match is null)
            {
                return null;
            }

            found.Add(match);
        }

        return found.MoveToImmutable();
    }
}
